use ross_rebuild_core::audit;
use ross_rebuild_core::{conditions::*, gened::*, policy::*, *};
use std::collections::{BTreeMap, BTreeSet};

fn c(id: &str, credits: u32) -> Course {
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
fn requirement(id: &str, pool: &[usize]) -> Requirement {
    Requirement {
        id: id.into(),
        scope: id.into(),
        eligible: pool.into(),
        minimum_courses: 1,
        minimum_credits: 0,
        minimum_upper_credits: 0,
        maximum_courses: None,
    }
}
fn problem(courses: Vec<Course>, requirements: Vec<Requirement>) -> Problem {
    Problem {
        courses,
        requirements,
        academic_maxima: vec![18, 18],
        policy: Policy::default(),
    }
}
fn completed_course() -> Condition {
    Condition::Course {
        index: 0,
        timing: Timing::Prior,
        minimum_grade: None,
    }
}

#[test]
fn transfer_boundary_and_sources_are_exact() {
    let award = |credits, source| IncomingCredit {
        award_id: "award".into(),
        credits,
        source,
    };
    assert_eq!(
        transfer_pathway(true, &[award(59, Source::CollegeEarned)], 1).unwrap(),
        TransferPathway::Full
    );
    assert_eq!(
        transfer_pathway(true, &[award(60, Source::CollegeEarned)], 1).unwrap(),
        TransferPathway::Reduced
    );
    assert_eq!(
        transfer_pathway(false, &[award(80, Source::CollegeEarned)], 1).unwrap(),
        TransferPathway::Full
    );
    for source in [Source::Ap, Source::Ib, Source::Clep, Source::Placement] {
        assert_eq!(
            transfer_pathway(true, &[award(80, source)], 1).unwrap(),
            TransferPathway::Full
        );
    }
    assert_eq!(
        transfer_pathway(true, &[award(60, Source::Unresolved)], 1).unwrap(),
        TransferPathway::Unresolved
    );
    assert!(
        transfer_pathway(
            true,
            &[
                award(30, Source::CollegeEarned),
                award(30, Source::CollegeEarned)
            ],
            1
        )
        .is_err()
    );
}

#[test]
fn category_inventory_is_complete_and_counts_eligibility_only() {
    let count: usize = [
        "AE", "F", "HI", "MR", "PI", "NW", "PC", "GP", "OC", "SM", "VC", "WP", "WC",
    ]
    .iter()
    .map(|cat| gened_pools::pool(cat).unwrap().len())
    .sum();
    // Owner corrections collapse a duplicate Marketing OC membership and add BIOL-1050 NW.
    assert_eq!(count, 532);
    for cat in ["AE", "HI", "GP", "WP", "WC"] {
        assert!(gened_pools::pool(cat).unwrap().contains(&"ENGL-1550"));
    }
}

#[test]
fn unconfirmed_same_code_wc_reuse_is_not_silently_allowed() {
    let mut p = problem(vec![c("ENGL-1550-a", 3), c("ENGL-1550-b", 3)], vec![]);
    let metadata: Vec<_> = (0..2)
        .map(|_| CourseMetadata {
            code: "ENGL-1550".into(),
            prefix: "ENGL".into(),
            has_lab: Some(false),
        })
        .collect();
    assert!(
        append_foundations_and_skills(&mut p, &metadata, Pathway::Full, 1, false)
            .unwrap_err()
            .contains("unresolved")
    );
    assert!(p.requirements.is_empty());
}

#[test]
fn full_and_reduced_requirements_are_different_and_not_degree_filler() {
    let mut p = problem(vec![c("BIOL-1121", 4)], vec![]);
    let metadata = vec![CourseMetadata {
        code: "BIOL-1121".into(),
        prefix: "BIOL".into(),
        has_lab: Some(true),
    }];
    append_foundations_and_skills(&mut p, &metadata, Pathway::Full, 1, false).unwrap();
    assert_eq!(p.requirements.len(), 13);
    assert_eq!(
        p.requirements
            .iter()
            .find(|r| r.id == "gened:WC")
            .unwrap()
            .minimum_courses,
        2
    );
    assert_eq!(p.policy.distributions[0].minimum_prefixes, 2);
    assert_eq!(p.policy.distributions[0].minimum_labs, 1);
    let mut reduced = problem(vec![c("BIOL-1121", 4)], vec![]);
    append_foundations_and_skills(
        &mut reduced,
        &metadata,
        Pathway::Reduced {
            faith_or_inquiry: FaithOrInquiry::Faith,
            perspective_or_language: PerspectiveOrLanguage::ApprovedFirstSemesterLanguage,
        },
        1,
        true,
    )
    .unwrap();
    let nw = reduced
        .requirements
        .iter()
        .find(|r| r.id == "gened:NW")
        .unwrap();
    assert_eq!((nw.minimum_credits, nw.maximum_courses), (3, Some(1)));
    assert!(reduced.policy.distributions.is_empty());
    assert_eq!(reduced.requirements.len(), 6);
}

#[test]
fn missing_lab_metadata_and_unapproved_language_do_not_silently_pass() {
    let mut p = problem(vec![c("BIOL-1121", 4)], vec![]);
    let metadata = vec![CourseMetadata {
        code: "BIOL-1121".into(),
        prefix: "BIOL".into(),
        has_lab: None,
    }];
    assert!(append_foundations_and_skills(&mut p, &metadata, Pathway::Full, 1, false).is_err());
    assert!(p.requirements.is_empty());
    assert!(
        append_foundations_and_skills(
            &mut p,
            &metadata,
            Pathway::Reduced {
                faith_or_inquiry: FaithOrInquiry::Faith,
                perspective_or_language: PerspectiveOrLanguage::ApprovedFirstSemesterLanguage
            },
            1,
            false
        )
        .is_err()
    );
}

#[test]
fn one_foundation_and_three_skills_are_simultaneous_not_three_total() {
    let mut p = problem(
        vec![c("eligible-fixture", 3)],
        (0..4)
            .map(|i| requirement(&format!("r{i}"), &[0]))
            .collect(),
    );
    p.policy.allocation_limits = vec![
        AllocationLimit {
            id: "foundations".into(),
            requirements: vec![0],
            maximum_per_instance: 1,
        },
        AllocationLimit {
            id: "skills".into(),
            requirements: vec![1, 2, 3],
            maximum_per_instance: 3,
        },
    ];
    let plan = Plan {
        placements: vec![Placement::Term(0)],
        allocations: vec![vec![0]; 4],
    };
    audit(&p, &plan).unwrap();
    p.policy.allocation_limits[0].requirements.push(1);
    assert!(audit(&p, &plan).is_err());
    p.policy.allocation_limits[0].requirements.pop();
    p.policy.allocation_limits[1].maximum_per_instance = 2;
    assert!(audit(&p, &plan).is_err());
}

#[test]
fn natural_world_checks_actual_allocations_prefixes_and_labs() {
    let mut p = problem(vec![c("a", 4), c("b", 3)], vec![requirement("NW", &[0, 1])]);
    p.policy.distributions.push(Distribution {
        requirement: 0,
        prefixes: BTreeMap::from([(0, "BIOL".into()), (1, "CHEM".into())]),
        minimum_prefixes: 2,
        labs: BTreeSet::from([0]),
        minimum_labs: 1,
    });
    let mut plan = Plan {
        placements: vec![Placement::Term(0); 2],
        allocations: vec![vec![0, 1]],
    };
    audit(&p, &plan).unwrap();
    p.policy.distributions[0].prefixes.insert(1, "BIOL".into());
    assert!(audit(&p, &plan).is_err());
    p.policy.distributions[0].prefixes.insert(1, "CHEM".into());
    plan.allocations[0] = vec![1];
    assert!(audit(&p, &plan).is_err());
}

#[test]
fn nested_or_and_preserve_timing_without_forcing_all_alternatives() {
    let mut p = problem(
        vec![c("first", 3), c("second", 3), c("third", 3)],
        vec![requirement("need", &[2])],
    );
    p.policy.enrollment_rules.push(EnrollmentRule {
        course: 2,
        condition: Condition::Any(vec![
            completed_course(),
            Condition::All(vec![
                Condition::Course {
                    index: 1,
                    timing: Timing::Prior,
                    minimum_grade: None,
                },
                Condition::Fact("ready".into()),
            ]),
        ]),
    });
    p.policy.facts.insert("ready".into(), vec![false, false]);
    let s = oracle::solve(&p, &[]).unwrap().unwrap();
    assert_eq!(s.additional_credits, 6);
    assert_eq!(s.plan.placements[1], Placement::Omitted);
}

#[test]
fn standing_branch_suppresses_unnecessary_permission_flag() {
    let mut p = problem(vec![c("target", 3)], vec![requirement("need", &[0])]);
    p.policy
        .facts
        .insert("junior-at-term".into(), vec![true, true]);
    let condition = Condition::Any(vec![
        Condition::Permission {
            id: "course-approval".into(),
            authority: "Chair".into(),
            reason: "standing exception".into(),
        },
        Condition::Fact("junior-at-term".into()),
    ]);
    let plan = Plan {
        placements: vec![Placement::Term(0)],
        allocations: vec![vec![0]],
    };
    assert!(evaluate(&p, &plan, &condition, 0).flags.is_empty());
    p.policy
        .facts
        .insert("junior-at-term".into(), vec![false, false]);
    assert_eq!(evaluate(&p, &plan, &condition, 0).flags.len(), 1);
    p.policy.allow_assumed_permission = false;
    assert_eq!(evaluate(&p, &plan, &condition, 0).status, Status::Unmet);
}

#[test]
fn immediately_previous_term_and_grade_notes_are_not_grade_verification() {
    let mut p = problem(vec![c("research1", 1), c("research2", 1)], vec![]);
    p.courses[0].completed = true;
    let condition = Condition::Course {
        index: 0,
        timing: Timing::ImmediatelyPrevious,
        minimum_grade: Some("C".into()),
    };
    let plan = Plan {
        placements: vec![Placement::Completed, Placement::Term(0)],
        allocations: vec![],
    };
    assert_eq!(
        evaluate(&p, &plan, &condition, 0).status,
        Status::Unresolved
    );
    p.policy.completed_terms.insert(0, -1);
    let result = evaluate(&p, &plan, &condition, 0);
    assert_eq!(result.status, Status::Satisfied);
    assert!(result.flags[0].contains("not verified"));
    assert_eq!(evaluate(&p, &plan, &condition, 1).status, Status::Unmet);
}

#[test]
fn unresolved_rule_is_error_not_proved_infeasibility() {
    let mut p = problem(vec![c("target", 3)], vec![requirement("need", &[0])]);
    p.policy.enrollment_rules.push(EnrollmentRule {
        course: 0,
        condition: Condition::Unresolved("Ask owner".into()),
    });
    assert!(oracle::solve(&p, &[]).is_err());
    assert!(mip::compile(&p, &[], mip::Objective::Credits, None, None).is_err());
    p.policy.enrollment_rules[0].condition = Condition::Any(vec![
        Condition::Unresolved("unused branch".into()),
        Condition::Fact("approved".into()),
    ]);
    p.policy.facts.insert("approved".into(), vec![true, true]);
    assert!(oracle::solve(&p, &[]).unwrap().is_some());
}

#[test]
fn reviewed_program_pools_preserve_owner_corrections_and_subset_rules() {
    let codes: Vec<String> = [
        "CHEM-4980",
        "CHEM-3980",
        "MATH-2500",
        "MATH-2550",
        "MATH-4930",
        "CSCI-3800",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    let courses = codes.iter().map(|code| c(code, 3)).collect::<Vec<_>>();
    let mut chemistry = problem(courses.clone(), vec![]);
    programs::append(&mut chemistry, &codes, "chemistry-bs", 1).unwrap();
    let electives = chemistry
        .requirements
        .iter()
        .find(|r| r.id.ends_with(":advanced"))
        .unwrap();
    assert!(electives.eligible.contains(&0));
    assert_eq!(
        (electives.minimum_courses, electives.minimum_credits),
        (2, 6)
    );
    assert!(
        programs::append(&mut chemistry, &codes, "biochemistry-bs", 1)
            .unwrap_err()
            .contains("Unresolved")
    );
    assert!(programs::append(&mut chemistry, &codes, "chemistry-ba", 1).is_err());
    let mut math = problem(courses, vec![]);
    programs::append(&mut math, &codes, "mathematics-minor", 1).unwrap();
    let additional = math
        .requirements
        .iter()
        .find(|r| r.id.ends_with(":additional"))
        .unwrap();
    assert_eq!(
        (additional.minimum_credits, additional.minimum_upper_credits),
        (6, 3)
    );
    assert!(additional.eligible.contains(&2) && additional.eligible.contains(&3));
    assert!(programs::append(&mut math, &codes, "unreviewed-program", 1).is_err());
}

#[test]
fn saved_source_inventory_is_evidence_not_silently_normalized_policy() {
    let snapshot: serde_json::Value = serde_json::from_str(include_str!(
        "../../../catalog/2026-27/source-extraction.json"
    ))
    .unwrap();
    assert_eq!(snapshot["courses"].as_array().unwrap().len(), 1646);
    assert_eq!(snapshot["categories"].as_array().unwrap().len(), 13);
    assert_eq!(snapshot["status"], "source-extraction-not-reviewed-rules");
    let names = [
        ("Aesthetic Experience", "AE"),
        ("Faith", "F"),
        ("Historical Inquiry", "HI"),
        ("Mathematical Reasoning", "MR"),
        ("Philosophical Inquiry", "PI"),
        ("Understanding the Natural World", "NW"),
        ("Person and Community in the Contemporary World", "PC"),
        ("Global Perspective", "GP"),
        ("Oral Communication", "OC"),
        ("Scientific Method", "SM"),
        ("Visual Communication", "VC"),
        ("Western Perspective", "WP"),
        ("Written Communication", "WC"),
    ];
    for (name, id) in names {
        let source = snapshot["categories"]
            .as_array()
            .unwrap()
            .iter()
            .find(|c| c["name"] == name)
            .unwrap();
        let mut recorded: BTreeSet<_> = source["codes"]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| catalog::canonical_course_code(v.as_str().unwrap()))
            .collect();
        // Owner confirms Microbial World supplies NW despite the category-list omission.
        // Keep the original extraction as evidence of that discrepancy.
        if id == "NW" {
            recorded.insert("BIOL-1050".into());
        }
        // Owner confirms Design for Social Good supplies PC despite the list omission.
        if id == "PC" {
            recorded.insert("GRDN-4400".into());
        }
        assert_eq!(
            recorded,
            gened_pools::pool(id)
                .unwrap()
                .iter()
                .map(|c| c.to_string())
                .collect()
        );
    }
    let programs: serde_json::Value = serde_json::from_str(include_str!(
        "../../../catalog/2026-27/program-sources.json"
    ))
    .unwrap();
    let pages = programs["pages"].as_array().unwrap();
    assert_eq!(pages.len(), 126);
    assert!(
        pages
            .iter()
            .all(|p| p["reviewStatus"] == "unreviewed-source" && p.get("error").is_none())
    );
}
