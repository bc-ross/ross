use ross_rebuild_core::*;

fn fixture(program: &str, target: &str) -> (Problem, Vec<String>) {
    let codes = vec!["ENGR-3901".to_owned(), "ENGR-3902".to_owned()];
    let courses = codes
        .iter()
        .enumerate()
        .map(|(i, id)| Course {
            id: id.clone(),
            credits: if i == 0 { 2 } else { 1 },
            upper: true,
            exempt: false,
            completed: false,
            offered: vec![0, 1],
            prerequisites: vec![],
            corequisites: vec![],
        })
        .collect();
    let index = usize::from(target == "ENGR-3902");
    let scope = format!("program:{program}");
    let mut p = Problem {
        courses,
        requirements: vec![Requirement {
            id: format!("{scope}:elective"),
            scope,
            eligible: vec![index],
            minimum_courses: 1,
            minimum_credits: 0,
            minimum_upper_credits: 0,
            maximum_courses: Some(1),
        }],
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    };
    catalog::append_elective_companions(&mut p, &codes, program).unwrap();
    (p, codes)
}

#[test]
fn either_engineering_allocation_requires_both_completed_courses_without_same_bucket_or_timing_rule()
 {
    for program in [
        "mechanical-engineering-bs",
        "electrical-engineering-bs",
        "civil-engineering-bs",
        "chemical-engineering-bs",
    ] {
        for target in ["ENGR-3901", "ENGR-3902"] {
            let (mut p, _) = fixture(program, target);
            assert_eq!(p.policy.allocation_presence.len(), 1);
            let target = usize::from(target == "ENGR-3902");
            let partner = 1 - target;
            p.courses[partner].offered.clear();
            assert!(oracle::solve(&p, &[]).unwrap().is_none());
            p.courses[partner].completed = true;
            let result = oracle::solve(&p, &[]).unwrap().unwrap();
            assert_eq!(result.plan.allocations[0], vec![target]);
            assert_eq!(
                result.additional_credits,
                u64::from(p.courses[target].credits)
            );
            let mut corrupt = result.plan.clone();
            corrupt.placements[partner] = Placement::Omitted;
            assert!(audit(&p, &corrupt).is_err());
            p.courses[partner].completed = false;
            p.courses[partner].offered = vec![1];
            p.courses[target].offered = vec![0];
            let result = oracle::solve(&p, &[]).unwrap().unwrap();
            assert_eq!(result.additional_credits, 3);
            assert_eq!(result.plan.placements[partner], Placement::Term(1));
            let mut corrupt = result.plan.clone();
            corrupt.placements[partner] = Placement::Omitted;
            assert!(
                audit(&p, &corrupt)
                    .unwrap_err()
                    .contains("completion companion")
            );
        }
    }
}

#[test]
fn completion_condition_is_not_a_global_enrollment_rule_or_an_unrelated_program_restriction() {
    let (mut p, _) = fixture("writing-minor", "ENGR-3901");
    assert!(p.policy.allocation_presence.is_empty());
    p.courses[1].offered.clear();
    assert!(oracle::solve(&p, &[]).unwrap().is_some());
    let (mut p, _) = fixture("mechanical-engineering-bs", "ENGR-3901");
    p.requirements.clear();
    p.policy.allocation_presence.clear();
    p.requirements.push(Requirement {
        id: "qa-lock:one-course".into(),
        scope: "qa-lock".into(),
        eligible: vec![0],
        minimum_courses: 1,
        minimum_credits: 0,
        minimum_upper_credits: 0,
        maximum_courses: Some(1),
    });
    p.courses[1].offered.clear();
    assert!(oracle::solve(&p, &[]).unwrap().is_some());
}

#[test]
fn actual_mechanical_program_attaches_completion_rules_and_no_longer_requires_coallocation() {
    let data: serde_json::Value =
        serde_json::from_str(include_str!("../../../catalog/2026-27/courses.json")).unwrap();
    let codes: Vec<String> = data["courses"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|c| c["scope"] == "undergraduate")
        .map(|c| c["code"].as_str().unwrap().into())
        .collect();
    let courses = codes
        .iter()
        .map(|id| Course {
            id: id.clone(),
            credits: 3,
            upper: true,
            completed: true,
            exempt: false,
            offered: vec![],
            prerequisites: vec![],
            corequisites: vec![],
        })
        .collect();
    let mut p = Problem {
        courses,
        requirements: vec![],
        academic_maxima: vec![18],
        policy: Default::default(),
    };
    programs::append(&mut p, &codes, "mechanical-engineering-bs", 1).unwrap();
    assert_eq!(p.policy.allocation_presence.len(), 2);
    for rule in &p.policy.allocation_presence {
        assert!(p.requirements[rule.requirement].id.ends_with(":electives"));
    }
    assert!(p.policy.allocation_companions.is_empty());
}
