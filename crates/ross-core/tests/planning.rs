use ross_rebuild_core::{oracle::solve, *};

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
fn req(id: &str, scope: &str, eligible: &[usize], credits: u32) -> Requirement {
    Requirement {
        id: id.into(),
        scope: scope.into(),
        eligible: eligible.into(),
        minimum_courses: 1,
        minimum_credits: credits,
        minimum_upper_credits: 0,
        maximum_courses: None,
    }
}
fn problem(courses: Vec<Course>, requirements: Vec<Requirement>) -> Problem {
    Problem {
        courses,
        requirements,
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    }
}

#[test]
fn unused_math_option_counts_but_cannot_be_used_twice() {
    // Isolated requirement slice; Calculus history and full catalog rules are omitted.
    let mut upper = course("reviewed-upper-math-fixture", 3);
    upper.upper = true;
    let mut choice = req("required-choice", "math-minor", &[0, 1], 3);
    choice.maximum_courses = Some(1);
    let mut electives = req("additional", "math-minor", &[0, 1, 2], 6);
    electives.minimum_upper_credits = 3;
    let p = problem(
        vec![course("MATH-2500", 3), course("MATH-2550", 3), upper],
        vec![choice, electives],
    );
    let s = solve(&p, &[]).unwrap().unwrap();
    assert_eq!(s.additional_credits, 9);
    audit(&p, &s.plan).unwrap();
    let mut bad = s.plan.clone();
    let reused = bad.allocations[0][0];
    bad.allocations[1].push(reused);
    assert!(audit(&p, &bad).is_err());
}

#[test]
fn cross_program_sharing_counts_earned_credits_once() {
    let p = problem(
        vec![course("shared", 3)],
        vec![req("major-a", "a", &[0], 3), req("major-b", "b", &[0], 3)],
    );
    let s = solve(&p, &[]).unwrap().unwrap();
    assert_eq!(s.additional_credits, 3);
    let warnings = credit_warnings(&p, &s.plan, 128, 40, 12).unwrap();
    assert_eq!(warnings.total_shortfall, 125);
    assert_eq!(warnings.upper_shortfall, 40);
    assert_eq!(warnings.below_full_time_terms.len(), 2);
}

#[test]
fn required_course_cannot_fill_same_program_elective() {
    let p = problem(
        vec![course("only", 3)],
        vec![req("required", "a", &[0], 3), req("elective", "a", &[0], 3)],
    );
    assert!(solve(&p, &[]).unwrap().is_none());
}

#[test]
fn prereq_is_prior_only_but_coreq_can_be_same_term() {
    let mut next = course("next", 3);
    next.prerequisites = vec![0];
    next.offered = vec![0];
    let mut p = problem(
        vec![course("first", 3), next],
        vec![req("need", "a", &[1], 3)],
    );
    assert!(solve(&p, &[]).unwrap().is_none());
    p.courses[1].prerequisites.clear();
    p.courses[1].corequisites = vec![0];
    let s = solve(&p, &[]).unwrap().unwrap();
    assert_eq!(
        s.plan.placements,
        vec![Placement::Term(0), Placement::Term(0)]
    );
}

#[test]
fn completed_history_satisfies_prereq_and_is_not_optimized_away() {
    let mut first = course("accepted-equivalent", 3);
    first.completed = true;
    let mut next = course("next", 3);
    next.prerequisites = vec![0];
    next.offered = vec![0];
    let p = problem(vec![first, next], vec![req("need", "a", &[1], 3)]);
    let s = solve(&p, &[]).unwrap().unwrap();
    assert_eq!(s.additional_credits, 3);
    assert_eq!(s.plan.placements[0], Placement::Completed);
    assert!(solve(&p, &[0]).is_err());
}

#[test]
fn exemptions_do_not_affect_balancing_or_academic_ceiling() {
    let mut exempt = course("applied-music-fixture", 2);
    exempt.exempt = true;
    exempt.offered = vec![0];
    let mut p = problem(
        vec![course("a", 3), course("b", 3), exempt],
        vec![
            req("a", "p", &[0], 3),
            req("b", "p", &[1], 3),
            req("music", "p", &[2], 2),
        ],
    );
    p.academic_maxima = vec![3, 3];
    let s = solve(&p, &[]).unwrap().unwrap();
    assert_eq!(s.additional_credits, 8);
    assert_eq!((s.academic_peak, s.academic_deviation), (3, 0));
    assert_ne!(s.plan.placements[0], s.plan.placements[1]);
    assert_eq!(s.plan.placements[2], Placement::Term(0));
}

#[test]
fn minimum_credits_precede_balancing_and_exclusion_finds_real_alternatives() {
    let p = problem(
        vec![course("a", 3), course("equal", 3), course("costlier", 4)],
        vec![req("choice", "p", &[0, 1, 2], 3)],
    );
    assert_eq!(solve(&p, &[]).unwrap().unwrap().additional_credits, 3);
    assert_eq!(solve(&p, &[0]).unwrap().unwrap().additional_credits, 3);
    assert_eq!(solve(&p, &[0, 1]).unwrap().unwrap().additional_credits, 4);
    assert!(solve(&p, &[0, 1, 2]).unwrap().is_none());
}

#[test]
fn excess_credits_are_allowed_but_count_minimum_still_applies() {
    let mut r = req("two-courses", "p", &[0, 1, 2], 6);
    r.minimum_courses = 2;
    let p = problem(
        vec![course("seven", 7), course("four", 4), course("three", 3)],
        vec![r],
    );
    let s = solve(&p, &[]).unwrap().unwrap();
    assert_eq!(s.additional_credits, 7);
    assert_eq!(s.plan.allocations[0].len(), 2);
}

#[test]
fn zero_credit_requirement_is_not_dropped() {
    let p = problem(vec![course("COMP", 0)], vec![req("exam", "p", &[0], 0)]);
    let s = solve(&p, &[]).unwrap().unwrap();
    assert_eq!(s.additional_credits, 0);
    assert_ne!(s.plan.placements[0], Placement::Omitted);
}

#[test]
fn invalid_data_and_invalid_witness_return_errors() {
    let mut p = problem(vec![course("a", 3)], vec![req("r", "p", &[0], 3)]);
    let bad = Plan {
        placements: vec![],
        allocations: vec![],
    };
    assert!(audit(&p, &bad).is_err());
    p.requirements[0].eligible = vec![99];
    assert!(solve(&p, &[]).is_err());
}
