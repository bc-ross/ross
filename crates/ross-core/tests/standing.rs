use ross_rebuild_core::{conditions::*, *};

fn fixture(minimum: u32) -> Problem {
    let mut p = Problem {
        courses: vec![
            Course {
                id: "history".into(),
                credits: 59,
                upper: false,
                exempt: false,
                completed: true,
                offered: vec![],
                prerequisites: vec![],
                corequisites: vec![],
            },
            Course {
                id: "exempt-before".into(),
                credits: 2,
                upper: false,
                exempt: true,
                completed: false,
                offered: vec![0],
                prerequisites: vec![],
                corequisites: vec![],
            },
            Course {
                id: "standing-required".into(),
                credits: 0,
                upper: true,
                exempt: false,
                completed: false,
                offered: vec![1],
                prerequisites: vec![],
                corequisites: vec![],
            },
        ],
        requirements: vec![Requirement {
            id: "target".into(),
            scope: "program".into(),
            eligible: vec![2],
            minimum_courses: 1,
            minimum_credits: 0,
            minimum_upper_credits: 0,
            maximum_courses: Some(1),
        }],
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    };
    p.policy.enrollment_rules.push(EnrollmentRule {
        course: 2,
        condition: Condition::CreditsAtLeast(minimum),
    });
    p
}
#[test]
fn standing_uses_prior_earned_total_including_exempts_and_transfer_threshold() {
    let p = fixture(60);
    let solution = oracle::solve(&p, &[]).unwrap().unwrap();
    assert_eq!(solution.additional_credits, 2);
    assert!(oracle::solve(&fixture(62), &[]).unwrap().is_none());
    let mut same_term = fixture(60);
    same_term.courses[1].offered = vec![1];
    assert!(oracle::solve(&same_term, &[]).unwrap().is_none());
}
#[test]
fn earned_standing_suppresses_permission_action() {
    let mut p = fixture(94);
    p.courses[0].credits = 94;
    p.policy.enrollment_rules[0].condition = Condition::Any(vec![
        Condition::CreditsAtLeast(94),
        Condition::Permission {
            id: "chair".into(),
            authority: "chair".into(),
            reason: "waive standing".into(),
        },
    ]);
    let plan = Plan {
        placements: vec![Placement::Completed, Placement::Omitted, Placement::Term(1)],
        allocations: vec![vec![2]],
    };
    ross_rebuild_core::audit(&p, &plan).unwrap();
    assert!(conditions::audit(&p, &plan).unwrap().is_empty());
}
