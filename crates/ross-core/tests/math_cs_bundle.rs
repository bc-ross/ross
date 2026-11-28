use ross_rebuild_core::audit;
use ross_rebuild_core::{
    catalog::{DepartmentCatalog, Season},
    *,
};
use std::collections::BTreeMap;

fn problem(codes: &[&str], completed: &[usize]) -> Problem {
    Problem {
        courses: codes
            .iter()
            .enumerate()
            .map(|(i, code)| Course {
                id: format!("{code}:{i}"),
                credits: 0,
                upper: false,
                exempt: false,
                completed: completed.contains(&i),
                offered: vec![0, 1],
                prerequisites: vec![],
                corequisites: vec![],
            })
            .collect(),
        requirements: vec![],
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    }
}
fn apply(p: &mut Problem, codes: &[&str], uncertain: bool) {
    // Fixtures explicitly restrict the candidate universe; no prerequisite closure.
    DepartmentCatalog::math_cs()
        .unwrap()
        .apply_to_existing_candidates(
            p,
            &codes.iter().map(|s| s.to_string()).collect::<Vec<_>>(),
            &[Season::Fall, Season::Spring],
            1,
            uncertain,
        )
        .unwrap();
}
fn required(p: &mut Problem, i: usize) {
    p.requirements.push(Requirement {
        id: format!("r{i}"),
        scope: format!("s{i}"),
        eligible: vec![i],
        minimum_courses: 1,
        minimum_credits: 0,
        minimum_upper_credits: 0,
        maximum_courses: Some(1),
    });
}

#[test]
fn two_reviewed_minors_share_math_without_reusing_it_inside_either_program() {
    // Accepted history isolates program allocation from enrollment/standing rules.
    let codes = [
        "MATH-1300",
        "MATH-1350",
        "MATH-2500",
        "MATH-2550",
        "MATH-3200",
        "CSCI-1140",
        "CSCI-2150",
        "CSCI-3100",
        "CSCI-3500",
    ];
    let mut p = problem(&codes, &(0..codes.len()).collect::<Vec<_>>());
    let catalog = DepartmentCatalog::math_cs().unwrap();
    for (course, code) in p.courses.iter_mut().zip(codes) {
        let definition = catalog.courses.iter().find(|c| c.code == code).unwrap();
        course.credits = definition.credits;
        course.upper = code.starts_with("MATH-3") || code.starts_with("CSCI-3");
    }
    let metadata = codes.map(String::from);
    for program in ["mathematics-minor", "computer-science-minor"] {
        programs::append(&mut p, &metadata, program, 1).unwrap();
    }
    let allocations = p
        .requirements
        .iter()
        .map(|r| {
            if r.id.ends_with(":required-choice") {
                vec![2]
            } else if r.id.ends_with(":additional") {
                vec![3, 4]
            } else if r.id.ends_with(":electives") {
                vec![7, 8]
            } else {
                vec![r.eligible[0]]
            }
        })
        .collect();
    let plan = Plan {
        placements: vec![Placement::Completed; codes.len()],
        allocations,
    };
    audit(&p, &plan).unwrap();
    // MATH-2550 is additional math and required CS, but credits accrue only once.
    assert_eq!(
        plan.allocations.iter().filter(|a| a.contains(&3)).count(),
        2
    );
    let earned: u32 = p.courses.iter().map(|c| c.credits).sum();
    assert_eq!(
        credit_warnings(&p, &plan, 128, 40, 12)
            .unwrap()
            .total_shortfall,
        128 - u64::from(earned)
    );
    let mut invalid = plan.clone();
    let additional = p
        .requirements
        .iter()
        .position(|r| r.id.ends_with(":additional"))
        .unwrap();
    invalid.allocations[additional].push(2);
    assert!(audit(&p, &invalid).is_err());
    let before = p.requirements.len();
    assert!(programs::append(&mut p, &metadata, "mathematics-ba", 1).is_err());
    assert_eq!(p.requirements.len(), before);
}

#[test]
fn all_math_cs_records_have_source_backed_credits_and_named_rules() {
    let catalog = DepartmentCatalog::math_cs().unwrap();
    assert_eq!(catalog.courses.len(), 46);
    let raw: serde_json::Value = serde_json::from_str(include_str!(
        "../../../catalog/2026-27/source-extraction.json"
    ))
    .unwrap();
    let extracted = raw["courses"].as_array().unwrap();
    for c in &catalog.courses {
        let source = extracted.iter().find(|r| r["code"] == c.code).unwrap();
        assert_eq!(source["text"], c.source_text);
        if c.code.ends_with("COMP") {
            assert_eq!(c.credits, 0);
            assert_ne!(c.credit_source, "course-description");
        } else {
            let hours = source["hours"].as_str().unwrap();
            assert!(hours.starts_with(&format!("({} credit", c.credits)));
        }
    }
}

#[test]
fn math_1020_is_order_dependent_not_a_global_exclusion() {
    let codes = ["MATH-1020", "MATH-1300"];
    let mut p = problem(&codes, &[]);
    apply(&mut p, &codes, true);
    // Calculus placement is explicit evidence, not an invented MATH prerequisite.
    p.policy
        .facts
        .insert("equivalent:precalculus".into(), vec![false, false]);
    p.policy
        .facts
        .insert("placement:calculus-i-approved".into(), vec![true, true]);
    required(&mut p, 0);
    required(&mut p, 1);
    let plan = Plan {
        placements: vec![Placement::Term(0), Placement::Term(1)],
        allocations: vec![vec![0], vec![1]],
    };
    audit(&p, &plan).unwrap();
    let reversed = Plan {
        placements: vec![Placement::Term(1), Placement::Term(0)],
        allocations: plan.allocations.clone(),
    };
    assert!(audit(&p, &reversed).is_err());
    p.courses[1].completed = true;
    assert!(oracle::solve(&p, &[]).unwrap().is_none());
}

#[test]
fn statistics_and_business_statistics_cannot_both_receive_credit() {
    let codes = ["MATH-1220", "BUSI-2650"];
    let mut p = problem(&codes, &[1]);
    p.courses[1].credits = 3;
    apply(&mut p, &codes, true);
    required(&mut p, 0);
    assert_eq!(p.policy.credit_exclusions, vec![(0, 1)]);
    assert!(oracle::solve(&p, &[]).unwrap().is_none());
}

#[test]
fn instructor_permission_is_flagged_and_toggle_excludes_unconfirmed_entry() {
    let codes = ["MATH-2550"];
    let mut p = problem(&codes, &[]);
    apply(&mut p, &codes, true);
    required(&mut p, 0);
    let s = oracle::solve(&p, &[]).unwrap().unwrap();
    assert_eq!(conditions::audit(&p, &s.plan).unwrap().len(), 1);
    p.policy.allow_assumed_permission = false;
    assert!(oracle::solve(&p, &[]).unwrap().is_none());
}

#[test]
fn prior_cs_2150_requires_permission_for_scientific_programming() {
    let codes = ["CSCI-2300", "CSCI-2150", "MATH-1300"];
    let mut p = problem(&codes, &[1, 2]);
    apply(&mut p, &codes, true);
    required(&mut p, 0);
    p.policy.allow_assumed_permission = false;
    assert!(oracle::solve(&p, &[]).unwrap().is_none());
    p.policy.allow_assumed_permission = true;
    let s = oracle::solve(&p, &[]).unwrap().unwrap();
    assert!(
        conditions::audit(&p, &s.plan)
            .unwrap()
            .iter()
            .any(|f| f.contains("2150"))
    );
    let codes_without = ["CSCI-2300", "MATH-1300"];
    let mut q = problem(&codes_without, &[1]);
    apply(&mut q, &codes_without, true);
    required(&mut q, 0);
    q.policy.allow_assumed_permission = false;
    assert!(oracle::solve(&q, &[]).unwrap().is_some());
}

#[test]
fn capstone_requires_two_distinct_prior_upper_courses_and_senior_major_context() {
    let codes = ["CSCI-4920", "CSCI-3800", "CSCI-3100"];
    let mut p = problem(&codes, &[1, 2]);
    apply(&mut p, &codes, true);
    required(&mut p, 0);
    p.policy.facts = BTreeMap::from([
        ("standing:senior".into(), vec![true, true]),
        ("program:computer-science-major".into(), vec![true, true]),
    ]);
    assert!(oracle::solve(&p, &[]).unwrap().is_some());
    p.policy
        .facts
        .insert("standing:senior".into(), vec![false, false]);
    assert!(oracle::solve(&p, &[]).unwrap().is_none());
    let codes = ["CSCI-4920", "CSCI-3800", "CSCI-3800"];
    let mut repeated = problem(&codes, &[1, 2]);
    apply(&mut repeated, &codes, true);
    required(&mut repeated, 0);
    repeated.policy.facts = BTreeMap::from([
        ("standing:senior".into(), vec![true, true]),
        ("program:computer-science-major".into(), vec![true, true]),
    ]);
    assert!(oracle::solve(&repeated, &[]).unwrap().is_none());
}

#[test]
fn discretionary_offer_toggle_and_research_exemption_come_from_catalog() {
    let codes = ["CSCI-1050", "MATH-4930"];
    let mut p = problem(&codes, &[]);
    apply(&mut p, &codes, false);
    assert!(p.courses[0].offered.is_empty());
    assert!(p.courses[1].exempt);
    assert_eq!(p.courses[1].offered, vec![0]);
}

#[test]
fn unresolved_external_reference_is_not_a_free_prerequisite() {
    let codes = ["MATH-3300", "MATH-1350"];
    let mut p = problem(&codes, &[1]);
    apply(&mut p, &codes, true);
    required(&mut p, 0);
    assert!(
        mip::compile(&p, &[], mip::Objective::Credits, None, None)
            .unwrap_err()
            .contains("ENGR-2000")
    );
}

#[test]
fn math_ba_uses_actual_programming_credits_and_unused_advanced_options() {
    let catalog = DepartmentCatalog::math_cs().unwrap();
    let codes: Vec<String> = catalog.courses.iter().map(|c| c.code.clone()).collect();
    let ref_codes: Vec<_> = codes.iter().map(String::as_str).collect();
    let mut p = problem(&ref_codes, &[]);
    programs::append(&mut p, &codes, "mathematics-ba", 1).unwrap();
    let choice = p
        .requirements
        .iter()
        .find(|r| r.id.ends_with("programming-choice"))
        .unwrap();
    assert_eq!(choice.minimum_credits, 0);
    assert!(
        choice
            .eligible
            .contains(&codes.iter().position(|c| c == "CSCI-2300").unwrap())
    );
    let additional = p
        .requirements
        .iter()
        .find(|r| r.id.ends_with("additional-upper-math"))
        .unwrap();
    for option in ["MATH-3610", "MATH-4700", "MATH-4800"] {
        assert!(
            additional
                .eligible
                .contains(&codes.iter().position(|c| c == option).unwrap())
        );
    }
    assert_eq!(additional.minimum_credits, 6);
    let mut cs = problem(&ref_codes, &[]);
    programs::append(&mut cs, &codes, "computer-science-ba", 1).unwrap();
    assert!(
        cs.policy.facts["program:computer-science-major"]
            .iter()
            .all(|v| *v)
    );
}

#[test]
fn math_ba_course_slice_has_valid_38_credit_allocation_without_filler() {
    let codes = [
        "MATH-1300",
        "MATH-1350",
        "MATH-2300",
        "MATH-2500",
        "MATH-2550",
        "MATH-3200",
        "MATH-3600",
        "MATH-4930",
        "MATH-COMP",
        "MATH-3610",
        "MATH-4700",
        "MATH-4800",
        "CSCI-2300",
    ];
    let catalog = DepartmentCatalog::math_cs().unwrap();
    let mut p = problem(&codes, &(0..codes.len()).collect::<Vec<_>>());
    for (c, code) in p.courses.iter_mut().zip(&codes) {
        c.credits = catalog
            .courses
            .iter()
            .find(|d| d.code == *code)
            .unwrap()
            .credits;
    }
    apply(&mut p, &codes, true);
    programs::append(
        &mut p,
        &codes.iter().map(|s| s.to_string()).collect::<Vec<_>>(),
        "mathematics-ba",
        1,
    )
    .unwrap();
    let allocations = p
        .requirements
        .iter()
        .map(|r| {
            if r.id.ends_with("advanced-choice") {
                vec![9]
            } else if r.id.ends_with("additional-upper-math") {
                vec![10, 11]
            } else if r.id.ends_with("programming-choice") {
                vec![12]
            } else {
                vec![r.eligible[0]]
            }
        })
        .collect();
    let plan = Plan {
        placements: vec![Placement::Completed; codes.len()],
        allocations,
    };
    audit(&p, &plan).unwrap();
    assert_eq!(
        credit_warnings(&p, &plan, 128, 40, 12)
            .unwrap()
            .total_shortfall,
        90
    );
}
