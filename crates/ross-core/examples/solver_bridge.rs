//! Test-only JSON bridge between the Rust compiler/auditor and HiGHS WASM.
use ross_rebuild_core::{
    mip::{self, Objective},
    oracle, *,
};
use serde_json::{Value, json};
use std::{collections::BTreeMap, io::Read};

fn course(id: &str, credits: u32) -> Course {
    Course {
        id: id.into(),
        credits,
        upper: false,
        exempt: false,
        completed: false,
        offered: vec![0, 1],
        prerequisites: vec![],
        corequisites: vec![],
    }
}
fn req(id: &str, scope: &str, pool: &[usize], credits: u32) -> Requirement {
    Requirement {
        id: id.into(),
        scope: scope.into(),
        eligible: pool.into(),
        minimum_courses: 1,
        minimum_credits: credits,
        minimum_upper_credits: 0,
        maximum_courses: None,
    }
}
fn fixtures() -> Vec<(String, Problem)> {
    let mut cases = vec![];
    let mut add = |name: &str, courses, requirements| {
        cases.push((
            name.into(),
            Problem {
                courses,
                requirements,
                academic_maxima: vec![3, 3],
            },
        ));
    };
    add(
        "cross-program",
        vec![course("shared", 3)],
        vec![req("a", "a", &[0], 3), req("b", "b", &[0], 3)],
    );
    add(
        "same-program-infeasible",
        vec![course("shared", 3)],
        vec![req("a", "a", &[0], 3), req("b", "a", &[0], 3)],
    );
    let mut dependent = course("next", 3);
    dependent.offered = vec![0];
    dependent.prerequisites = vec![0];
    add(
        "prior-only-infeasible",
        vec![course("first", 3), dependent.clone()],
        vec![req("r", "a", &[1], 3)],
    );
    dependent.prerequisites.clear();
    dependent.corequisites = vec![0];
    let mut first = course("first", 0);
    add(
        "same-term-coreq",
        vec![first.clone(), dependent.clone()],
        vec![req("r", "a", &[1], 3)],
    );
    first.completed = true;
    dependent.corequisites.clear();
    dependent.prerequisites = vec![0];
    add(
        "completed-history",
        vec![first, dependent],
        vec![req("r", "a", &[1], 3)],
    );
    let mut exempt = course("exempt", 2);
    exempt.exempt = true;
    exempt.offered = vec![0];
    add(
        "exempt-balancing",
        vec![course("a", 3), course("b", 3), exempt],
        vec![
            req("a", "p", &[0], 3),
            req("b", "p", &[1], 3),
            req("c", "p", &[2], 2),
        ],
    );
    add(
        "zero-credit",
        vec![course("COMP", 0)],
        vec![req("r", "p", &[0], 0)],
    );
    add("empty-pool-infeasible", vec![], vec![req("r", "p", &[], 0)]);
    add("empty-plan", vec![], vec![]);
    let mut choice = req("choice", "math", &[0, 1], 3);
    choice.maximum_courses = Some(1);
    let mut additional = req("additional", "math", &[0, 1, 2], 6);
    additional.minimum_upper_credits = 3;
    let mut upper = course("upper", 3);
    upper.upper = true;
    add(
        "unused-math-option",
        vec![course("2500", 3), course("2550", 3), upper],
        vec![choice, additional],
    );
    add(
        "replacement",
        vec![course("a", 2), course("b", 2), course("c", 3)],
        vec![req("r", "p", &[0, 1, 2], 2)],
    );
    // Deterministic synthetic fixtures exercise combinations, not new catalog rules.
    cases
        .iter_mut()
        .find(|c| c.0 == "unused-math-option")
        .unwrap()
        .1
        .academic_maxima = vec![6, 6];
    for seed in 0..40 {
        let mut courses: Vec<_> = (0..3)
            .map(|i| course(&format!("i{i}"), 1 + ((seed + i) % 4) as u32))
            .collect();
        courses[0].upper = seed % 2 == 0;
        courses[1].upper = true;
        courses[2].exempt = seed % 3 == 0;
        if seed % 4 == 0 {
            courses[2].prerequisites = vec![0];
        }
        if seed % 5 == 0 {
            courses[1].corequisites = vec![0];
        }
        if seed % 6 == 0 {
            courses[0].completed = true;
        }
        if seed % 7 == 0 {
            courses[2].offered = vec![0];
        }
        let mut r = req("elective", "p", &[0, 1, 2], 3 + (seed % 4) as u32);
        r.minimum_upper_credits = if seed % 2 == 0 { 2 } else { 0 };
        r.minimum_courses = if seed % 3 == 0 { 2 } else { 1 };
        let mut requirements = vec![r];
        if seed % 4 == 0 {
            requirements.push(req(
                "other",
                if seed % 8 == 0 { "p" } else { "q" },
                &[0, 2],
                1,
            ));
        }
        cases.push((
            format!("generated-{seed}"),
            Problem {
                courses,
                requirements,
                academic_maxima: vec![3 + (seed % 3) as u32, 4],
            },
        ));
    }
    cases
}

fn run(input: Value) -> Result<Value, String> {
    let cases = fixtures();
    if input["op"] == "list" {
        return Ok(json!(cases.iter().map(|c| &c.0).collect::<Vec<_>>()));
    }
    let name = input["case"].as_str().ok_or("Missing fixture name")?;
    let p = &cases
        .iter()
        .find(|c| c.0 == name)
        .ok_or("Unknown fixture")?
        .1;
    let excluded: Vec<usize> =
        serde_json::from_value(input.get("excluded").cloned().unwrap_or(json!([])))
            .map_err(|e| e.to_string())?;
    if input["op"] == "audit" {
        let values: BTreeMap<String, f64> =
            serde_json::from_value(input["values"].clone()).map_err(|e| e.to_string())?;
        let plan = mip::decode(p, &values)?;
        if excluded
            .iter()
            .any(|&i| i >= plan.placements.len() || plan.placements[i] != Placement::Omitted)
        {
            return Err("Excluded instance was selected".into());
        }
        let warnings = credit_warnings(p, &plan, 128, 40, 12)?;
        return Ok(json!({"valid": true, "totalShortfall": warnings.total_shortfall}));
    }
    let stage = match input["stage"].as_str().unwrap_or("credits") {
        "credits" => Objective::Credits,
        "peak" => Objective::Peak,
        "deviation" => Objective::Deviation,
        _ => return Err("Invalid objective".into()),
    };
    let lp = mip::compile(
        p,
        &excluded,
        stage,
        input["credits"].as_u64(),
        input["peak"].as_u64(),
    )?;
    let expected = if matches!(stage, Objective::Credits) {
        oracle::solve(p, &excluded)?
            .map(|s| vec![s.additional_credits, s.academic_peak, s.academic_deviation])
    } else {
        None
    };
    Ok(json!({"lp": lp, "expected": expected}))
}

fn main() {
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input).unwrap();
    let output = serde_json::from_str(&input)
        .map_err(|e| e.to_string())
        .and_then(run);
    match output {
        Ok(value) => println!("{value}"),
        Err(error) => {
            eprintln!("{error}");
            std::process::exit(1);
        }
    }
}
