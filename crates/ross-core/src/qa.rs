//! Deliberately restricted browser QA boundary, not a graduation audit.
use crate::{mip, *};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
mod geneds;
mod rules;

#[derive(Clone, Deserialize, Serialize)]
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
    let start_season = match input.get("startSeason") {
        None => "fall",
        Some(value) => value
            .as_str()
            .filter(|v| ["fall", "spring"].contains(v))
            .ok_or("startSeason must be fall or spring")?,
    };
    if input
        .get("varsitySport")
        .is_some_and(|value| !value.is_boolean())
    {
        return Err("varsitySport must be a boolean".into());
    }
    if input
        .get("internationalStudent")
        .is_some_and(|v| !v.is_boolean())
    {
        return Err("internationalStudent must be a boolean".into());
    }
    if input["op"] == "catalog" {
        let source: Value =
            serde_json::from_str(include_str!("../../../catalog/2026-27/courses.json"))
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
                let credits: u32 = row["credits"].as_u64()?.try_into().ok()?;
                if !seen.insert(code.clone()) {
                    return None;
                }
                let gened = ["AE","F","HI","MR","PI","NW","PC","GP","OC","SM","VC","WP","WC"].iter().any(|category| crate::gened_pools::pool(category).is_some_and(|pool|pool.contains(&code.as_str())));
                let core = code.starts_with("EXSC-") || code.starts_with("MILS-") || ["ENGL-1000","ENGL-1010","THEO-1100","PHIL-2100","PHIL-2310"].contains(&code.as_str()) || geneds::language_codes().contains(&code.as_str());
                Some(json!({"code":code,"credits":credits,"title":row["title"],"genedCandidate":gened||core,"incomingOnly":row["incoming_only"].as_bool().unwrap_or(false),"incomingSource":row["incoming_source"].as_str().unwrap_or("placement")}))
            })
            .collect();
        return Ok(
            json!({"courses":courses,"programs":programs::REVIEWED,"definitions":definitions["programs"],"codeAliases":{"MKTG-3100":"MKTG-2100"}}),
        );
    }
    let mut inputs: Vec<InputCourse> =
        serde_json::from_value(input["courses"].clone()).map_err(|e| e.to_string())?;
    for course in &mut inputs {
        if rules::record(&course.code).is_some_and(|r| r["incoming_only"] == true) {
            let source = rules::record(&course.code)
                .and_then(|r| r["incoming_source"].as_str())
                .unwrap_or("placement");
            if !course.completed || course.credits != 0 || course.term.is_some() {
                return Err(format!(
                    "{} is accepted zero-credit award only, not future enrollment",
                    course.code
                ));
            }
            if course
                .source
                .as_deref()
                .is_some_and(|s| s != source && s != "unknown")
            {
                return Err(format!("Incoming award must use the {source} source"));
            }
            course.source = Some(source.into());
        }
    }
    let excluded_codes: BTreeSet<String> = serde_json::from_value::<Vec<String>>(
        input.get("excludedCodes").cloned().unwrap_or(json!([])),
    )
    .map_err(|e| e.to_string())?
    .into_iter()
    .map(|c| catalog::canonical_course_code(&c))
    .collect();
    let added = if input["includeCourseRules"].as_bool().unwrap_or(true) {
        rules::expand(&mut inputs, &excluded_codes)?
    } else {
        vec![]
    };
    let maxima: Vec<u32> =
        serde_json::from_value(input["maxima"].clone()).map_err(|e| e.to_string())?;
    if inputs.len() > 2000 || maxima.is_empty() || maxima.len() > 20 {
        return Err("QA limit: 2000 candidates, 1–20 future terms".into());
    }
    for course in &mut inputs {
        if let Some(exempt) =
            rules::record(&course.code).and_then(|record| record["overload_exempt"].as_bool())
        {
            course.exempt = exempt;
        }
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
                    .position(|c| rules::prerequisite_equivalent(c) == Some(r.as_str()))
                    .or_else(|| {
                        codes
                            .iter()
                            .position(|c| *c == catalog::canonical_course_code(r))
                    })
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
    p.policy.facts.insert(
        "calendar:spring".into(),
        (0..p.academic_maxima.len())
            .map(|t| (t % 2 == 0) == (start_season == "spring"))
            .collect(),
    );
    p.policy.facts.insert(
        "calendar:final-term".into(),
        (0..p.academic_maxima.len())
            .map(|t| t + 1 == p.academic_maxima.len())
            .collect(),
    );
    let season_offset = usize::from(start_season == "spring");
    let final_year = (p.academic_maxima.len() - 1 + season_offset) / 2;
    p.policy.facts.insert(
        "calendar:final-academic-year".into(),
        (0..p.academic_maxima.len())
            .map(|t| (t + season_offset) / 2 == final_year)
            .collect(),
    );
    p.policy.facts.insert(
        "student:varsity-sport".into(),
        vec![input["varsitySport"].as_bool().unwrap_or(false); p.academic_maxima.len()],
    );
    for (i, c) in inputs.iter().enumerate() {
        if c.completed && excluded_codes.contains(&codes[i]) {
            return Err("Cannot exclude accepted history".into());
        }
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
        if excluded_codes.contains(&codes[i]) {
            p.courses[i].offered.clear();
        }
        if !c.completed
            && rules::record(&codes[i])
                .is_some_and(|record| record["future_enrollment_deferred"].is_string())
        {
            p.courses[i].offered.clear();
        }
    }
    rules::append_identity_exclusions(&mut p, &codes);
    let selected: Vec<String> =
        serde_json::from_value(input["programs"].clone()).map_err(|e| e.to_string())?;
    if selected.is_empty() {
        return Err("Select at least one program".into());
    }
    let nursing = selected.iter().any(|p| p == "nursing-bsn");
    for program in selected {
        programs::append(&mut p, &codes, &program, 1)?;
    }
    // Optional topic/internship/co-op offerings require a future student substitution flow.
    // Only an individually required program course can bypass automatic-selection policy.
    for (i, code) in codes.iter().enumerate() {
        let required = p.requirements.iter().any(|r| {
            r.scope.starts_with("program:")
                && r.id == format!("{}:{code}", r.scope)
                && r.minimum_courses > 0
                && r.eligible.as_slice() == [i]
        });
        if !p.courses[i].completed
            && !required
            && rules::record(code).is_some_and(|r| r["automatic_selection"] == "required-only")
        {
            p.courses[i].offered.clear();
        }
    }
    let rule_report = if input["includeCourseRules"].as_bool().unwrap_or(true) {
        rules::apply(&mut p, &codes, &input, &excluded_codes)?
    } else {
        BTreeMap::new()
    };
    let gened_report = if input["includeGeneds"].as_bool().unwrap_or(true) {
        geneds::append(&mut p, &codes, &inputs, &input, nursing)?
    } else {
        json!({"pathway":"disabled","limitations":["Geneds explicitly disabled for this isolated QA case"]})
    };
    if input["op"] == "inspect" {
        let mut report = gened_report;
        report["courses"] = json!(inputs);
        report["addedPrerequisites"] = json!(added);
        report["ruleGaps"] = json!(rule_report);
        return Ok(report);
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
        let mut flags = conditions::audit(&p, &plan)?;
        flags.extend(rules::verification_flags(&codes, &plan));
        return Ok(
            json!({"courses":inputs,"addedPrerequisites":added,"ruleGaps":rule_report.into_iter().filter(|(i,_)|plan.placements[*i]!=Placement::Omitted).map(|(i,reason)|format!("{}: {}",codes[i],reason)).collect::<Vec<_>>(),"geneds":gened_report,"placements":placements,"allocations":allocations,"flags":flags,"warnings":{"totalShortfall":warnings.total_shortfall,"upperShortfall":warnings.upper_shortfall,"belowFullTime":warnings.below_full_time_terms}}),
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
