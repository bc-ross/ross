use ross_rebuild_core::{core_requirements::*, gened::*, policy::AllocationLimit, *};

fn course(id: &str, credits: u32) -> Course {
    Course {
        id: id.into(),
        credits,
        completed: false,
        upper: false,
        exempt: false,
        offered: vec![0, 1],
        prerequisites: vec![],
        corequisites: vec![],
    }
}
fn p(courses: Vec<Course>) -> Problem {
    Problem {
        courses,
        requirements: vec![],
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    }
}
fn language(index: usize, name: &str, level: LanguageLevel) -> LanguageCourse {
    LanguageCourse {
        course: index,
        language: name.into(),
        level,
    }
}

#[test]
fn transfer_first_semester_only_requires_the_second_in_that_language() {
    let mut first = course("SPAN-1000", 4);
    first.completed = true;
    let mut second = course("SPAN-1020", 4);
    second.prerequisites = vec![0];
    let mut problem = p(vec![first, second]);
    append_language(
        &mut problem,
        &[
            language(0, "Spanish", LanguageLevel::FirstSemester),
            language(1, "Spanish", LanguageLevel::SecondSemester),
        ],
        LanguageLevel::SecondSemester,
        &[],
    )
    .unwrap();
    let s = oracle::solve(&problem, &[]).unwrap().unwrap();
    assert_eq!(s.additional_credits, 4);
    assert_eq!(s.plan.placements[0], Placement::Completed);
    assert!(matches!(s.plan.placements[1], Placement::Term(_)));
}

#[test]
fn two_first_semester_languages_do_not_add_up_to_second_semester_competence() {
    let mut a = course("SPAN-1000", 4);
    a.completed = true;
    let mut b = course("FREN-1000", 4);
    b.completed = true;
    let mut problem = p(vec![a, b]);
    let mapping = [
        language(0, "Spanish", LanguageLevel::FirstSemester),
        language(1, "French", LanguageLevel::FirstSemester),
    ];
    append_language(&mut problem, &mapping, LanguageLevel::SecondSemester, &[]).unwrap();
    assert!(oracle::solve(&problem, &[]).unwrap().is_none());
    let mut second = course("SPAN-1020", 4);
    second.prerequisites = vec![0];
    problem.courses.push(second);
    problem.requirements.clear();
    let mut mapping = mapping.to_vec();
    mapping.push(language(2, "Spanish", LanguageLevel::SecondSemester));
    append_language(&mut problem, &mapping, LanguageLevel::SecondSemester, &[]).unwrap();
    assert_eq!(
        oracle::solve(&problem, &[])
            .unwrap()
            .unwrap()
            .additional_credits,
        4
    );
}

#[test]
fn reduced_language_requires_first_semester_and_approved_evidence_awards_no_credits() {
    let mut problem = p(vec![course("SPAN-1000", 4)]);
    append_language(
        &mut problem,
        &[language(0, "Spanish", LanguageLevel::FirstSemester)],
        LanguageLevel::FirstSemester,
        &[],
    )
    .unwrap();
    assert_eq!(
        oracle::solve(&problem, &[])
            .unwrap()
            .unwrap()
            .additional_credits,
        4
    );
    let mut waived = p(vec![]);
    let result = append_language(
        &mut waived,
        &[],
        LanguageLevel::SecondSemester,
        &[ApprovedLanguageEvidence {
            language_or_approved_alternative: "Spanish placement".into(),
            level: LanguageLevel::SecondSemester,
            reference: "approved-record".into(),
        }],
    )
    .unwrap();
    assert_eq!(
        result,
        LanguageFulfillment::ApprovedEvidence("approved-record".into())
    );
    assert_eq!(
        oracle::solve(&waived, &[])
            .unwrap()
            .unwrap()
            .additional_credits,
        0
    );
    assert!(waived.courses.is_empty());
}

#[test]
fn core_philosophy_accepts_2310_and_wellness_substitution_is_nursing_only() {
    let codes: Vec<String> = [
        "ENGL-1010",
        "THEO-1100",
        "NURS-3200",
        "PHIL-2310",
        "EXSC-1100",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    let courses = codes.iter().map(|id| course(id, 3)).collect();
    let mut nursing = p(courses);
    append_course_components(&mut nursing, &codes, true).unwrap();
    assert!(oracle::solve(&nursing, &[]).unwrap().is_some());
    let mut other = p(nursing.courses.clone());
    append_course_components(&mut other, &codes, false).unwrap();
    assert!(oracle::solve(&other, &[]).unwrap().is_none());
    assert_eq!(
        nursing
            .requirements
            .iter()
            .find(|r| r.id == "core:philosophy")
            .unwrap()
            .eligible,
        vec![3]
    );
}

#[test]
fn core_foundation_exclusion_does_not_forbid_core_skill_sharing() {
    let mut problem = p(vec![course("synthetic-overlap", 3)]);
    for id in ["core:example", "gened:foundation", "gened:skill"] {
        problem.requirements.push(Requirement {
            id: id.into(),
            scope: id.into(),
            eligible: vec![0],
            minimum_courses: 1,
            minimum_credits: 0,
            minimum_upper_credits: 0,
            maximum_courses: None,
        });
    }
    problem.policy.allocation_limits.push(AllocationLimit {
        id: "gened:one-foundation".into(),
        requirements: vec![1],
        maximum_per_instance: 1,
    });
    install_core_foundation_exclusions(&mut problem).unwrap();
    assert!(oracle::solve(&problem, &[]).unwrap().is_none());
    problem.requirements[1].minimum_courses = 0;
    assert!(oracle::solve(&problem, &[]).unwrap().is_some());
}

#[test]
fn philosophy_credit_exclusion_applies_even_when_courses_fill_different_requirements() {
    let mut problem = p(vec![course("PHIL-2100", 3), course("PHIL-2310", 3)]);
    problem.policy.credit_exclusions.push((0, 1));
    for i in 0..2 {
        problem.requirements.push(Requirement {
            id: format!("r{i}"),
            scope: format!("s{i}"),
            eligible: vec![i],
            minimum_courses: 1,
            minimum_credits: 0,
            minimum_upper_credits: 0,
            maximum_courses: None,
        });
    }
    assert!(oracle::solve(&problem, &[]).unwrap().is_none());
    problem.requirements.pop();
    problem.courses[1].completed = true;
    assert!(oracle::solve(&problem, &[]).unwrap().is_none());
}

#[test]
fn planned_reduced_language_branch_cannot_omit_language_requirement() {
    let mut problem = p(vec![]);
    assert!(
        append_foundations_and_skills(
            &mut problem,
            &[],
            Pathway::Reduced {
                faith_or_inquiry: FaithOrInquiry::Faith,
                perspective_or_language: PerspectiveOrLanguage::PlannedFirstSemesterLanguage
            },
            1,
            false
        )
        .is_err()
    );
}
