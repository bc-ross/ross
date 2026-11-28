use ross_rebuild_core::qa;
use ross_rebuild_core::*;
use serde_json::json;

#[test]
fn qa_boundary_rejects_alias_duplicates_and_missing_dependencies() {
    let base = json!({"programs":["marketing-minor"],"maxima":[18],"courses":[{"code":"MKTG-2100","credits":3},{"code":"MKTG-3100","credits":3}]});
    assert!(qa::request(base).unwrap_err().contains("unique equivalent"));
    let missing = json!({"programs":["marketing-minor"],"maxima":[18],"courses":[{"code":"MKTG-2100","credits":3,"prerequisites":["MATH-1300"]}]});
    assert!(
        qa::request(missing)
            .unwrap_err()
            .contains("Missing dependency")
    );
}

#[test]
fn qa_catalog_and_lock_boundary_are_explicit() {
    let catalog = qa::request(json!({"op":"catalog"})).unwrap();
    assert!(catalog["programs"].as_array().unwrap().len() >= 79);
    assert!(
        !catalog["programs"]
            .as_array()
            .unwrap()
            .contains(&json!("secondary-education-ba"))
    );
    assert!(
        catalog["courses"]
            .as_array()
            .unwrap()
            .iter()
            .any(|c| c["code"] == "MCOM-1200" && c["credits"] == 1)
    );
    let locked_history = json!({"programs":["accounting-minor"],"maxima":[18],"courses":[{"code":"ACCT-2090","credits":3,"completed":true,"term":0}]});
    assert!(
        qa::request(locked_history)
            .unwrap_err()
            .contains("Accepted history")
    );
}

#[test]
fn accepted_lecture_gened_allocation_requires_credited_companion() {
    let mut p = Problem {
        courses: vec![
            Course {
                id: "lecture".into(),
                credits: 3,
                upper: false,
                exempt: false,
                completed: true,
                offered: vec![],
                prerequisites: vec![],
                corequisites: vec![],
            },
            Course {
                id: "lab".into(),
                credits: 1,
                upper: false,
                exempt: false,
                completed: false,
                offered: vec![0],
                prerequisites: vec![],
                corequisites: vec![],
            },
        ],
        requirements: vec![Requirement {
            id: "gened:NW".into(),
            scope: "gened:NW".into(),
            eligible: vec![0],
            minimum_courses: 1,
            minimum_credits: 3,
            minimum_upper_credits: 0,
            maximum_courses: Some(1),
        }],
        academic_maxima: vec![18],
        policy: Default::default(),
    };
    p.policy
        .allocation_presence
        .push(policy::AllocationPresence {
            requirement: 0,
            course: 0,
            any_of: vec![1],
        });
    let mut plan = Plan {
        placements: vec![Placement::Completed, Placement::Omitted],
        allocations: vec![vec![0]],
    };
    assert!(audit(&p, &plan).is_err());
    plan.placements[1] = Placement::Term(0);
    audit(&p, &plan).unwrap();
    assert_eq!(
        oracle::solve(&p, &[]).unwrap().unwrap().additional_credits,
        1
    );
    assert!(
        mip::compile(&p, &[], mip::Objective::Credits, None, None)
            .unwrap()
            .contains("a_0_0")
    );
}
