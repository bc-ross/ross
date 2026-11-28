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
    for (name, minimum, prior_term) in [
        ("standing-transfer-60", 60, 0),
        ("standing-ordinary-62", 62, 0),
        ("standing-same-term-ineligible", 60, 1),
    ] {
        let mut history = course("history", 59);
        history.completed = true;
        let mut extra = course("exempt", 2);
        extra.exempt = true;
        extra.offered = vec![prior_term];
        let mut target = course("standing", 0);
        target.offered = vec![1];
        let mut p = Problem {
            courses: vec![history, extra, target],
            requirements: vec![req("target", "program", &[2], 0)],
            academic_maxima: vec![18, 18],
            policy: Default::default(),
        };
        p.policy.enrollment_rules.push(conditions::EnrollmentRule {
            course: 2,
            condition: conditions::Condition::CreditsAtLeast(minimum),
        });
        cases.push((name.into(), p));
    }
    let mut add = |name: &str, courses, requirements| {
        cases.push((
            name.into(),
            Problem {
                courses,
                requirements,
                academic_maxima: vec![3, 3],
                policy: Default::default(),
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
    add(
        "two-program-electives-plus-gened",
        vec![
            course("required-a-elective-b", 3),
            course("elective-a-required-b", 3),
        ],
        vec![
            req("required-a", "a", &[0], 3),
            req("elective-a", "a", &[0, 1], 3),
            req("required-b", "b", &[1], 3),
            req("elective-b", "b", &[0, 1], 3),
            req("gened", "gened", &[0, 1], 3),
        ],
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
    for (name, maximum, pool) in [
        ("subset-cap-forces-alternative", 1, vec![0, 1, 2]),
        ("subset-cap-infeasible", 1, vec![0, 1]),
        ("subset-cap-zero", 0, vec![0, 1, 2]),
    ] {
        let mut elective = req("elective", "program-a", &pool, 6);
        elective.minimum_courses = 2;
        let mut p = Problem {
            courses: vec![
                course("subset-a", 3),
                course("subset-b", 3),
                course("other", 3),
            ],
            requirements: vec![elective, req("other-program", "program-b", &[0], 3)],
            academic_maxima: vec![6, 6],
            policy: Default::default(),
        };
        p.policy.subset_limits.push(policy::SubsetLimit {
            requirement: 0,
            courses: [0, 1].into(),
            maximum_courses: maximum,
            minimum_courses: 0,
            minimum_credits: 0,
            maximum_credits: None,
        });
        cases.push((name.into(), p));
    }
    // Deterministic synthetic fixtures exercise combinations, not new catalog rules.
    for (name, alternatives) in [
        (
            "complete-bundle-or-single",
            vec![vec![vec![0], vec![1]], vec![vec![2]]],
        ),
        ("complete-bundle-missing-half", vec![vec![vec![0], vec![]]]),
        ("complete-bundle-required", vec![vec![vec![0], vec![1]]]),
    ] {
        let mut p = Problem {
            courses: vec![
                course("lecture", 2),
                course("lab", 2),
                course("integrated", 4),
            ],
            requirements: vec![req("choice", "program", &[0, 1, 2], 0)],
            academic_maxima: vec![4, 4],
            policy: Default::default(),
        };
        p.policy
            .alternative_allocations
            .push(policy::AlternativeAllocation {
                requirement: 0,
                alternatives,
            });
        cases.push((name.into(), p));
    }
    for maximum in [1, 2] {
        let mut p = Problem {
            courses: vec![
                course("sub-a", 1),
                course("original-a", 3),
                course("sub-b", 1),
                course("original-b", 3),
            ],
            requirements: vec![
                req("a", "program", &[0, 1], 0),
                req("b", "program", &[2, 3], 0),
            ],
            academic_maxima: vec![6, 6],
            policy: Default::default(),
        };
        p.policy.allocation_budgets.push(policy::AllocationBudget {
            terms: vec![(0, 0), (1, 2)],
            maximum,
        });
        cases.push((format!("shared-substitution-budget-{maximum}"), p));
    }
    for (name, minimum_courses, minimum_credits, maximum_credits) in [
        ("subset-minimum-course", 1, 0, None),
        ("subset-minimum-credits", 0, 4, None),
        ("subset-credit-cap", 0, 0, Some(3)),
        ("subset-credit-infeasible", 0, 5, Some(5)),
    ] {
        let p = Problem {
            courses: vec![
                course("subset-four", 4),
                course("subset-two", 2),
                course("outside", 3),
            ],
            requirements: vec![req("electives", "program", &[0, 1, 2], 6)],
            academic_maxima: vec![6, 6],
            policy: policy::Policy {
                subset_limits: vec![policy::SubsetLimit {
                    requirement: 0,
                    courses: [0, 1].into(),
                    maximum_courses: usize::MAX,
                    minimum_courses,
                    minimum_credits,
                    maximum_credits,
                }],
                ..Default::default()
            },
        };
        cases.push((name.into(), p));
    }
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
                policy: Default::default(),
            },
        ));
    }
    use ross_rebuild_core::{
        conditions::{Condition, EnrollmentRule, Timing},
        policy::{AllocationLimit, Distribution},
    };
    let mut overlap = Problem {
        courses: vec![course("eligible", 3)],
        requirements: (0..4)
            .map(|i| req(&format!("r{i}"), &format!("s{i}"), &[0], 0))
            .collect(),
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    };
    overlap.policy.allocation_limits.push(AllocationLimit {
        id: "skills".into(),
        requirements: vec![1, 2, 3],
        maximum_per_instance: 3,
    });
    cases.push(("foundation-plus-three-skills".into(), overlap.clone()));
    overlap.policy.allocation_limits[0].requirements.push(0);
    cases.push(("four-skills-infeasible".into(), overlap));
    let mut nw = Problem {
        courses: vec![course("lab", 4), course("other", 3)],
        requirements: vec![req("NW", "NW", &[0, 1], 7)],
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    };
    nw.policy.distributions.push(Distribution {
        requirement: 0,
        prefixes: BTreeMap::from([(0, "BIOL".into()), (1, "CHEM".into())]),
        minimum_prefixes: 2,
        labs: [0].into(),
        minimum_labs: 1,
    });
    cases.push(("nw-two-prefix-lab".into(), nw.clone()));
    nw.policy.distributions[0].prefixes.insert(1, "BIOL".into());
    cases.push(("nw-same-prefix-infeasible".into(), nw));
    let mut nested = Problem {
        courses: vec![course("a", 3), course("b", 3), course("target", 3)],
        requirements: vec![req("target", "p", &[2], 3)],
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    };
    nested
        .policy
        .facts
        .insert("ready".into(), vec![false, false]);
    nested.policy.enrollment_rules.push(EnrollmentRule {
        course: 2,
        condition: Condition::Any(vec![
            Condition::Course {
                index: 0,
                timing: Timing::Prior,
                minimum_grade: Some("C".into()),
            },
            Condition::All(vec![
                Condition::Fact("ready".into()),
                Condition::Course {
                    index: 1,
                    timing: Timing::PriorOrSame,
                    minimum_grade: None,
                },
            ]),
        ]),
    });
    cases.push(("nested-course-or-condition".into(), nested.clone()));
    nested.policy.facts.insert("ready".into(), vec![true, true]);
    nested.courses[2].offered = vec![0];
    cases.push(("nested-same-term-branch".into(), nested));
    let mut permission = Problem {
        courses: vec![course("target", 3)],
        requirements: vec![req("r", "p", &[0], 3)],
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    };
    permission
        .policy
        .facts
        .insert("junior".into(), vec![true, true]);
    permission.policy.enrollment_rules.push(EnrollmentRule {
        course: 0,
        condition: Condition::Any(vec![
            Condition::Fact("junior".into()),
            Condition::Permission {
                id: "target-chair".into(),
                authority: "Chair".into(),
                reason: "standing exception".into(),
            },
        ]),
    });
    cases.push(("standing-no-permission".into(), permission.clone()));
    permission
        .policy
        .facts
        .insert("junior".into(), vec![false, false]);
    cases.push(("permission-assumed".into(), permission.clone()));
    permission.policy.allow_assumed_permission = false;
    cases.push(("permission-disabled-infeasible".into(), permission));
    let mut completion = Problem {
        courses: vec![course("lab", 1), course("lecture", 3)],
        requirements: vec![req("gened", "gened", &[0], 0)],
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    };
    completion
        .policy
        .allocation_rules
        .push(ross_rebuild_core::conditions::AllocationRule {
            course: 0,
            requirement: 0,
            condition: Condition::Course {
                index: 1,
                timing: Timing::PriorOrSame,
                minimum_grade: None,
            },
        });
    cases.push((
        "course-specific-gened-completion".into(),
        completion.clone(),
    ));
    completion.courses[0].offered = vec![0];
    completion.courses[1].offered = vec![1];
    cases.push(("course-specific-gened-infeasible".into(), completion));
    use ross_rebuild_core::core_requirements::{self, LanguageCourse, LanguageLevel};
    let mut languages = Problem {
        courses: vec![course("SPAN-1000", 4), course("FREN-1000", 4)],
        requirements: vec![],
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    };
    languages.courses[0].completed = true;
    languages.courses[1].completed = true;
    let mut language_courses = vec![
        LanguageCourse {
            course: 0,
            language: "Spanish".into(),
            level: LanguageLevel::FirstSemester,
        },
        LanguageCourse {
            course: 1,
            language: "French".into(),
            level: LanguageLevel::FirstSemester,
        },
    ];
    core_requirements::append_language(
        &mut languages,
        &language_courses,
        LanguageLevel::SecondSemester,
        &[],
    )
    .unwrap();
    cases.push(("two-first-languages-insufficient".into(), languages.clone()));
    languages.requirements.clear();
    let mut spanish_second = course("SPAN-1020", 4);
    spanish_second.prerequisites = vec![0];
    languages.courses.push(spanish_second);
    language_courses.push(LanguageCourse {
        course: 2,
        language: "Spanish".into(),
        level: LanguageLevel::SecondSemester,
    });
    core_requirements::append_language(
        &mut languages,
        &language_courses,
        LanguageLevel::SecondSemester,
        &[],
    )
    .unwrap();
    cases.push(("transfer-language-finish-one".into(), languages));
    let mut excluded_phi = Problem {
        courses: vec![course("PHIL-2100", 3), course("PHIL-2310", 3)],
        requirements: vec![req("a", "a", &[0], 3), req("b", "b", &[1], 3)],
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    };
    excluded_phi.policy.credit_exclusions.push((0, 1));
    cases.push((
        "philosophy-both-credit-infeasible".into(),
        excluded_phi.clone(),
    ));
    excluded_phi.courses[1].completed = true;
    cases.push(("philosophy-completed-credit-exclusion".into(), excluded_phi));
    let core_codes: Vec<String> = [
        "ENGL-1010",
        "THEO-1100",
        "NURS-3200",
        "PHIL-2310",
        "EXSC-1100",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    let mut core = Problem {
        courses: core_codes.iter().map(|code| course(code, 3)).collect(),
        requirements: vec![],
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    };
    core_requirements::append_course_components(&mut core, &core_codes, true).unwrap();
    cases.push(("core-nursing-and-phil-substitution".into(), core.clone()));
    core.requirements.clear();
    core.policy = Default::default();
    core_requirements::append_course_components(&mut core, &core_codes, false).unwrap();
    cases.push(("core-nursing-substitution-ineligible".into(), core));
    use ross_rebuild_core::catalog::{DepartmentCatalog, Season};
    let catalog = DepartmentCatalog::math_cs().unwrap();
    let apply_catalog = |p: &mut Problem, codes: &[&str]| {
        catalog
            .apply_to_existing_candidates(
                p,
                &codes.iter().map(|s| s.to_string()).collect::<Vec<_>>(),
                &[Season::Fall, Season::Spring],
                1,
                true,
            )
            .unwrap();
    };
    let mut ordered_math = Problem {
        courses: vec![course("MATH-1020", 3), course("MATH-1300", 4)],
        requirements: vec![req("a", "a", &[0], 0), req("b", "b", &[1], 0)],
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    };
    apply_catalog(&mut ordered_math, &["MATH-1020", "MATH-1300"]);
    ordered_math
        .policy
        .facts
        .insert("placement:calculus-i-approved".into(), vec![true, true]);
    cases.push(("math-1020-before-higher-math".into(), ordered_math.clone()));
    ordered_math.courses[1].completed = true;
    cases.push(("math-1020-after-higher-infeasible".into(), ordered_math));
    let mut stats = Problem {
        courses: vec![course("MATH-1220", 4), course("BUSI-2650", 3)],
        requirements: vec![req("r", "p", &[0], 0)],
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    };
    stats.courses[1].completed = true;
    apply_catalog(&mut stats, &["MATH-1220", "BUSI-2650"]);
    cases.push(("math-business-statistics-exclusion".into(), stats));
    let mut discrete = Problem {
        courses: vec![course("MATH-2550", 3)],
        requirements: vec![req("r", "p", &[0], 0)],
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    };
    apply_catalog(&mut discrete, &["MATH-2550"]);
    cases.push(("math-2550-instructor-permission".into(), discrete.clone()));
    discrete.policy.allow_assumed_permission = false;
    cases.push(("math-2550-permission-disabled".into(), discrete));
    let mut upper = Problem {
        courses: vec![
            course("CSCI-4920", 3),
            course("CSCI-3800", 4),
            course("CSCI-3100", 4),
        ],
        requirements: vec![req("r", "p", &[0], 0)],
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    };
    upper.courses[1].completed = true;
    upper.courses[2].completed = true;
    apply_catalog(&mut upper, &["CSCI-4920", "CSCI-3800", "CSCI-3100"]);
    upper
        .policy
        .facts
        .insert("standing:senior".into(), vec![true, true]);
    upper
        .policy
        .facts
        .insert("program:computer-science-major".into(), vec![true, true]);
    cases.push(("cs-senior-two-prior-upper-courses".into(), upper.clone()));
    upper
        .policy
        .facts
        .insert("standing:senior".into(), vec![false, false]);
    cases.push(("cs-senior-standing-required".into(), upper));
    let mut scientific = Problem {
        courses: vec![
            course("CSCI-2300", 3),
            course("CSCI-2150", 4),
            course("MATH-1300", 4),
        ],
        requirements: vec![req("r", "p", &[0], 0)],
        academic_maxima: vec![18, 18],
        policy: Default::default(),
    };
    scientific.courses[1].completed = true;
    scientific.courses[2].completed = true;
    apply_catalog(&mut scientific, &["CSCI-2300", "CSCI-2150", "MATH-1300"]);
    cases.push((
        "cs-scientific-programming-permission".into(),
        scientific.clone(),
    ));
    scientific.policy.allow_assumed_permission = false;
    cases.push((
        "cs-scientific-programming-permission-disabled".into(),
        scientific,
    ));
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
