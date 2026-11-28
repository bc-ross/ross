//! Deliberately restricted browser QA boundary, not a graduation audit.
use crate::{mip, *};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
mod geneds;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct InputCourse {
    code: String,
    credits: u32,
    #[serde(default)]
    completed: bool,
    #[serde(default)]
    exempt: bool,
    #[serde(default)]
    term: Option<usize>,
    #[serde(default)]
    prerequisites: Vec<String>,
    #[serde(default)]
    corequisites: Vec<String>,
    #[serde(default)]
    source: Option<String>,
}

pub fn request(input: Value) -> Result<Value, String> {
    if input["op"] == "catalog" {
        let source: Value = serde_json::from_str(include_str!(
            "../../../catalog/2026-27/source-extraction.json"
        ))
        .map_err(|e| e.to_string())?;
        let definitions: Value =
            serde_json::from_str(include_str!("../../../catalog/2026-27/program-slices.json"))
                .map_err(|e| e.to_string())?;
        let mut seen = BTreeSet::new();
        let courses: Vec<_> = source["courses"]
            .as_array()
            .ok_or("Missing source courses")?
            .iter()
            .filter_map(|row| {
                let code = catalog::canonical_course_code(row["code"].as_str()?);
                let number = code.split_once('-')?.1;
                if number.parse::<u32>().is_ok_and(|n| n >= 5000) {
                    return None;
                }
                let credits = catalog::source_credit_units(row["hours"].as_str()?, 1).ok()?;
                if !seen.insert(code.clone()) {
                    return None;
                }
                let gened = ["AE","F","HI","MR","PI","NW","PC","GP","OC","SM","VC","WP","WC"].iter().any(|category| crate::gened_pools::pool(category).is_some_and(|pool|pool.contains(&code.as_str())));
                let core = code.starts_with("EXSC-") || code.starts_with("MILS-") || ["ENGL-1000","ENGL-1010","THEO-1100","PHIL-2100","PHIL-2310"].contains(&code.as_str()) || geneds::language_codes().contains(&code.as_str());
                Some(json!({"code":code,"credits":credits,"title":row["title"],"genedCandidate":gened||core}))
            })
            .collect();
        return Ok(
            json!({"courses":courses,"programs":programs::REVIEWED,"definitions":definitions["programs"],"codeAliases":{"MKTG-3100":"MKTG-2100"}}),
        );
    }
    let inputs: Vec<InputCourse> =
        serde_json::from_value(input["courses"].clone()).map_err(|e| e.to_string())?;
    let maxima: Vec<u32> =
        serde_json::from_value(input["maxima"].clone()).map_err(|e| e.to_string())?;
    if inputs.len() > 2000 || maxima.is_empty() || maxima.len() > 20 {
        return Err("QA limit: 2000 candidates, 1–20 future terms".into());
    }
    let codes: Vec<_> = inputs
        .iter()
        .map(|c| catalog::canonical_course_code(&c.code))
        .collect();
    if codes.iter().collect::<BTreeSet<_>>().len() != codes.len() {
        return Err("This QA boundary requires unique equivalent course codes; repeated-topic instances are not supported yet".into());
    }
    let lookup = |refs: &[String]| -> Result<Vec<usize>, String> {
        refs.iter()
            .map(|r| {
                codes
                    .iter()
                    .position(|c| *c == catalog::canonical_course_code(r))
                    .ok_or_else(|| format!("Missing dependency candidate: {r}"))
            })
            .collect()
    };
    let mut p = Problem {
        courses: vec![],
        requirements: vec![],
        academic_maxima: maxima,
        policy: Default::default(),
    };
    p.policy.allow_assumed_permission = input["allowPermission"].as_bool().unwrap_or(true);
    for (i, c) in inputs.iter().enumerate() {
        if c.completed && c.term.is_some() {
            return Err("Accepted history cannot be locked to a future term".into());
        }
        p.courses.push(Course {
            id: codes[i].clone(),
            credits: c.credits,
            upper: codes[i]
                .split_once('-')
                .and_then(|(_, n)| n.parse::<u32>().ok())
                .is_some_and(|n| (3000..5000).contains(&n)),
            exempt: c.exempt,
            completed: c.completed,
            offered: c
                .term
                .map_or_else(|| (0..p.academic_maxima.len()).collect(), |t| vec![t]),
            prerequisites: lookup(&c.prerequisites)?,
            corequisites: lookup(&c.corequisites)?,
        });
    }
    let selected: Vec<String> =
        serde_json::from_value(input["programs"].clone()).map_err(|e| e.to_string())?;
    if selected.is_empty() {
        return Err("Select at least one program".into());
    }
    let nursing = selected.iter().any(|p| p == "nursing-bsn");
    for program in selected {
        programs::append(&mut p, &codes, &program, 1)?;
    }
    let gened_report = if input["includeGeneds"].as_bool().unwrap_or(true) {
        geneds::append(&mut p, &codes, &inputs, &input, nursing)?
    } else {
        json!({"pathway":"disabled","limitations":["Geneds explicitly disabled for this isolated QA case"]})
    };
    if input["op"] == "inspect" {
        return Ok(gened_report);
    }
    for (i, c) in inputs.iter().enumerate().filter(|(_, c)| c.term.is_some()) {
        let _ = c;
        p.requirements.push(Requirement {
            id: format!("qa-lock:{i}"),
            scope: format!("qa-lock:{i}"),
            eligible: vec![i],
            minimum_courses: 1,
            minimum_credits: 0,
            minimum_upper_credits: 0,
            maximum_courses: Some(1),
        });
    }
    let excluded: Vec<usize> =
        serde_json::from_value(input.get("excluded").cloned().unwrap_or(json!([])))
            .map_err(|e| e.to_string())?;
    if input["op"] == "audit" {
        let values: BTreeMap<String, f64> =
            serde_json::from_value(input["values"].clone()).map_err(|e| e.to_string())?;
        let plan = mip::decode(&p, &values)?;
        if excluded
            .iter()
            .any(|&i| plan.placements.get(i) != Some(&Placement::Omitted))
        {
            return Err("Excluded course selected".into());
        }
        let warnings = credit_warnings(&p, &plan, 128, 40, 12)?;
        let placements: Vec<_> = plan
            .placements
            .iter()
            .map(|v| match v {
                Placement::Omitted => json!(null),
                Placement::Completed => json!("completed"),
                Placement::Term(t) => json!(t),
            })
            .collect();
        let allocations: Vec<_> = p
            .requirements
            .iter()
            .zip(&plan.allocations)
            .map(|(r, a)| json!({"id":r.id,"courses":a}))
            .collect();
        return Ok(
            json!({"geneds":gened_report,"placements":placements,"allocations":allocations,"flags":conditions::audit(&p,&plan)?,"warnings":{"totalShortfall":warnings.total_shortfall,"upperShortfall":warnings.upper_shortfall,"belowFullTime":warnings.below_full_time_terms}}),
        );
    }
    let stage = match input["stage"].as_str().unwrap_or("credits") {
        "credits" => mip::Objective::Credits,
        "peak" => mip::Objective::Peak,
        "deviation" => mip::Objective::Deviation,
        _ => return Err("Unknown stage".into()),
    };
    Ok(
        json!({"lp":mip::compile(&p,&excluded,stage,input["credits"].as_u64(),input["peak"].as_u64())?}),
    )
}

// Owned byte buffers cross the WASM boundary; callers free both input and output.
#[cfg(target_arch = "wasm32")]
mod wasm {
    #[unsafe(no_mangle)]
    pub extern "C" fn qa_alloc(len: usize) -> *mut u8 {
        Box::into_raw(vec![0u8; len].into_boxed_slice()) as *mut u8
    }
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn qa_free(ptr: *mut u8, len: usize) {
        unsafe {
            drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(ptr, len)));
        }
    }
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn qa_request(ptr: *const u8, len: usize) -> u64 {
        let bytes = unsafe { std::slice::from_raw_parts(ptr, len) };
        let result = serde_json::from_slice(bytes)
            .map_err(|e| e.to_string())
            .and_then(super::request);
        let value = match result {
            Ok(v) => serde_json::json!({"ok":v}),
            Err(e) => serde_json::json!({"error":e}),
        };
        let output = value.to_string().into_bytes().into_boxed_slice();
        let size = output.len() as u64;
        let pointer = Box::into_raw(output) as *mut u8 as u64;
        (size << 32) | pointer
    }
}
