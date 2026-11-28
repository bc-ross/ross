use ross_rebuild_core::{audit, programs, *};
use serde_json::Value;
use std::collections::BTreeSet;

fn sources() -> Value {
    serde_json::from_str(include_str!(
        "../../../catalog/2026-27/program-sources.json"
    ))
    .unwrap()
}
fn definitions() -> Value {
    serde_json::from_str(include_str!("../../../catalog/2026-27/program-slices.json")).unwrap()
}
fn fixture() -> (Problem, Vec<String>) {
    let source: Value = serde_json::from_str(include_str!(
        "../../../catalog/2026-27/source-extraction.json"
    ))
    .unwrap();
    let mut seen = BTreeSet::new();
    let mut codes = vec![];
    let mut courses = vec![];
    for row in source["courses"].as_array().unwrap() {
        let code = row["code"].as_str().unwrap();
        if !seen.insert(code.to_owned()) {
            continue;
        }
        // Fixed-credit, undergraduate accepted history only; variable credits
        // and all enrollment rules are outside this allocation fixture.
        let Some(credits) = row["hours"]
            .as_str()
            .and_then(|h| catalog::source_credit_units(h, 1).ok())
        else {
            continue;
        };
        let number = code
            .split_once('-')
            .and_then(|(_, n)| n.parse::<u32>().ok())
            .unwrap_or(0);
        if number >= 5000 {
            continue;
        }
        codes.push(code.to_owned());
        courses.push(Course {
            id: code.into(),
            credits,
            upper: number >= 3000,
            exempt: false,
            completed: true,
            offered: vec![],
            prerequisites: vec![],
            corequisites: vec![],
        });
    }
    // SALE descriptions are missing from the captured subject index. The
    // program's explicit fixed-course rows still provide credit evidence.
    for page in sources()["pages"].as_array().unwrap() {
        for table in page["tables"].as_array().unwrap() {
            if table["caption"] != "Course List" && table["caption"] != "Plan of Study Grid" {
                continue;
            }
            for row in table["rows"].as_array().unwrap() {
                let Some(code) = row[0].as_str().filter(|c| {
                    (c.starts_with("SALE-") || c.ends_with("-COMP") || c.starts_with("PHYS-490"))
                        && !c.contains(' ')
                }) else {
                    continue;
                };
                let Some(credits) = row
                    .get(2)
                    .and_then(Value::as_str)
                    .and_then(|h| h.parse::<u32>().ok())
                else {
                    continue;
                };
                if codes.iter().any(|c| c == code) {
                    continue;
                }
                codes.push(code.to_owned());
                courses.push(Course {
                    id: code.into(),
                    credits,
                    upper: true,
                    exempt: false,
                    completed: true,
                    offered: vec![],
                    prerequisites: vec![],
                    corequisites: vec![],
                });
            }
        }
    }
    (
        Problem {
            courses,
            requirements: vec![],
            academic_maxima: vec![18],
            policy: Default::default(),
        },
        codes,
    )
}

#[test]
fn every_data_program_has_saved_evidence_and_available_credit_witnesses() {
    let source = sources();
    let definitions = definitions();
    assert_eq!(definitions["programs"].as_array().unwrap().len(), 69);
    for definition in definitions["programs"].as_array().unwrap() {
        let id = definition["id"].as_str().unwrap();
        assert!(programs::REVIEWED.contains(&id));
        let page = source["pages"]
            .as_array()
            .unwrap()
            .iter()
            .find(|p| p["url"] == definition["source_url"])
            .unwrap();
        for code in definition["fixed"].as_array().unwrap() {
            if id == "astronomy-bs" && code.as_str().unwrap().starts_with("PHYS-490") {
                continue; // Source states PHYS-4900–4903 as a range.
            }
            assert!(
                page["text"]
                    .as_str()
                    .unwrap()
                    .contains(code.as_str().unwrap())
                    || (id == "graphic-design-ba"
                        && code == "MKTG-2100"
                        && page["text"].as_str().unwrap().contains("MKTG-3100"))
            );
        }
        for group in definition["groups"].as_array().unwrap() {
            for code in group["codes"].as_array().unwrap() {
                if group["id"] == "upper-laboratories"
                    || group["id"] == "production-arts"
                    || (id.starts_with("evangelization-catechesis-ba-")
                        && group["id"] == "elective")
                    || (id == "art-ba"
                        && (group["id"] == "studio-exploration"
                            || group["id"] == "additional-art-history"))
                {
                    continue;
                }
                if id == "physics-minor" {
                    assert!(code.as_str().unwrap().starts_with("PHYS-"));
                    assert!(fixture().1.iter().any(|c| c == code.as_str().unwrap()));
                    continue;
                }
                if id == "journalism-mass-communications-ba" {
                    let code = code.as_str().unwrap();
                    let (prefix, number) = code.split_once('-').unwrap();
                    if ["2980", "3980", "4980"].contains(&number) {
                        assert!(
                            page["text"]
                                .as_str()
                                .unwrap()
                                .contains(&format!("{prefix}-1980/2980/3980/4980"))
                        );
                        continue;
                    }
                }
                assert!(
                    page["text"]
                        .as_str()
                        .unwrap()
                        .contains(code.as_str().unwrap())
                );
            }
        }
        let (mut p, codes) = fixture();
        if id == "writing-minor" {
            // Explicit fictional-history evidence, not a catalog-wide classification.
            for (i, code) in codes
                .iter()
                .enumerate()
                .filter(|(_, c)| c.starts_with("MCOM-") || c.starts_with("JOUR-"))
            {
                let _ = code;
                p.policy
                    .course_classifications
                    .insert((i, "writing-intensive-special-topic".into()), false);
            }
        }
        programs::append(&mut p, &codes, id, 1).unwrap();
        if definition["requires_other_major"] == true {
            programs::append(&mut p, &codes, "computer-science-ba", 1).unwrap();
        }
        let mut used = BTreeSet::new();
        let mut last_scope = String::new();
        let mut allocations = vec![];
        for (requirement_index, r) in p.requirements.iter().enumerate() {
            if last_scope != r.scope {
                used.clear();
                last_scope = r.scope.clone();
            }
            let mut selected = vec![];
            if let Some(choice) = p
                .policy
                .alternative_allocations
                .iter()
                .find(|c| c.requirement == requirement_index)
            {
                let option = choice
                    .alternatives
                    .iter()
                    .find(|option| {
                        option
                            .iter()
                            .all(|pool| pool.iter().any(|i| !used.contains(i)))
                    })
                    .unwrap();
                for pool in option {
                    let i = *pool.iter().find(|i| !used.contains(*i)).unwrap();
                    used.insert(i);
                    selected.push(i);
                }
            }
            for limit in p
                .policy
                .subset_limits
                .iter()
                .filter(|l| l.requirement == requirement_index)
            {
                for &i in &limit.courses {
                    let count = selected
                        .iter()
                        .filter(|j| limit.courses.contains(j))
                        .count();
                    let credits: u32 = selected
                        .iter()
                        .filter(|j| limit.courses.contains(j))
                        .map(|&j: &usize| p.courses[j].credits)
                        .sum();
                    if count >= limit.minimum_courses && credits >= limit.minimum_credits {
                        break;
                    }
                    if used.insert(i) {
                        selected.push(i);
                    }
                }
            }
            let mut eligible = r.eligible.clone();
            eligible.sort_by_key(|&i| !p.courses[i].upper);
            for i in eligible {
                let credits: u32 = selected.iter().map(|&j: &usize| p.courses[j].credits).sum();
                let upper: u32 = selected
                    .iter()
                    .filter(|&&j| p.courses[j].upper)
                    .map(|&j| p.courses[j].credits)
                    .sum();
                if selected.len() >= r.minimum_courses
                    && credits >= r.minimum_credits
                    && upper >= r.minimum_upper_credits
                {
                    break;
                }
                if p.policy.subset_limits.iter().any(|limit| {
                    limit.requirement == requirement_index
                        && limit.courses.contains(&i)
                        && selected
                            .iter()
                            .filter(|j| limit.courses.contains(j))
                            .count()
                            >= limit.maximum_courses
                        || (limit.requirement == requirement_index
                            && limit.courses.contains(&i)
                            && limit.maximum_credits.is_some_and(|max| {
                                let credits: u32 = selected
                                    .iter()
                                    .filter(|j| limit.courses.contains(j))
                                    .map(|&j| p.courses[j].credits)
                                    .sum();
                                credits + p.courses[i].credits > max
                            }))
                }) {
                    continue;
                }
                if used.insert(i) {
                    selected.push(i);
                }
            }
            allocations.push(selected);
        }
        let plan = Plan {
            placements: vec![Placement::Completed; codes.len()],
            allocations,
        };
        audit(&p, &plan).unwrap_or_else(|e| panic!("{id}: {e:?}"));
        let before = p.requirements.len();
        assert!(programs::append(&mut p, &codes, id, 1).is_err());
        assert_eq!(p.requirements.len(), before);
    }
}

#[test]
fn subset_caps_bind_to_existing_requirement_offsets_and_do_not_ban_enrollment() {
    let (mut p, codes) = fixture();
    for program in ["sales-minor", "marketing-minor", "theology-ba"] {
        programs::append(&mut p, &codes, program, 1).unwrap();
    }
    assert_eq!(p.policy.subset_limits.len(), 2);
    let mut plan = Plan {
        placements: vec![Placement::Completed; codes.len()],
        allocations: vec![vec![]; p.requirements.len()],
    };
    // Direct policy audit isolates subset semantics from other requirement minima.
    for limit in &p.policy.subset_limits {
        assert_eq!(limit.maximum_courses, 1);
        assert!(limit.courses.len() > 1);
        let indices: Vec<_> = limit.courses.iter().copied().take(2).collect();
        plan.allocations[limit.requirement] = indices;
        assert!(ross_rebuild_core::policy::audit(&p, &plan).is_err());
        plan.allocations[limit.requirement].pop();
        ross_rebuild_core::policy::audit(&p, &plan).unwrap();
        plan.allocations[limit.requirement].clear();
    }
    // Invalid references fail validation rather than indexing unchecked memory.
    p.policy.subset_limits[0].requirement = p.requirements.len();
    assert!(p.validate().is_err());
}

#[test]
fn explicit_exclusions_and_course_size_filters_are_preserved() {
    let (mut p, codes) = fixture();
    programs::append(&mut p, &codes, "theology-minor", 1).unwrap();
    let electives = p
        .requirements
        .iter()
        .find(|r| r.id.ends_with(":additional"))
        .unwrap();
    assert!(!electives.eligible.iter().any(|&i| codes[i] == "THEO-2010"));
    let (mut p, codes) = fixture();
    programs::append(&mut p, &codes, "political-science-minor", 1).unwrap();
    let electives = p
        .requirements
        .iter()
        .find(|r| r.id.ends_with(":additional"))
        .unwrap();
    assert_eq!(
        (electives.minimum_courses, electives.minimum_upper_credits),
        (4, 9)
    );
    assert!(
        electives
            .eligible
            .iter()
            .all(|&i| p.courses[i].credits == 3)
    );
}

#[test]
fn physics_additional_pool_excludes_labs_research_and_astronomy() {
    let (mut p, codes) = fixture();
    programs::append(&mut p, &codes, "physics-minor", 1).unwrap();
    let r = p
        .requirements
        .iter()
        .find(|r| r.id.ends_with(":additional-lectures"))
        .unwrap();
    assert_eq!(
        (r.minimum_courses, r.minimum_credits, r.maximum_courses),
        (2, 6, None)
    );
    for excluded in [
        "PHYS-3201",
        "PHYS-3211",
        "PHYS-4301",
        "PHYS-4910",
        "ASTR-4100",
    ] {
        assert!(!r.eligible.iter().any(|&i| codes[i] == excluded));
    }
    for included in ["PHYS-3500", "PHYS-4100", "PHYS-4800"] {
        assert!(r.eligible.iter().any(|&i| codes[i] == included));
    }
}

#[test]
fn economics_major_preserves_three_elective_courses_and_actual_statistics_credits() {
    let (mut p, codes) = fixture();
    programs::append(&mut p, &codes, "economics-ba", 1).unwrap();
    let r = p
        .requirements
        .iter()
        .find(|r| r.id.ends_with(":additional"))
        .unwrap();
    assert_eq!(
        (r.minimum_courses, r.minimum_credits, r.maximum_courses),
        (3, 9, None)
    );
    let stats = p
        .requirements
        .iter()
        .find(|r| r.id.ends_with(":MATH-1220"))
        .unwrap();
    assert_eq!(p.courses[stats.eligible[0]].credits, 4);
    assert!(!p.requirements.iter().any(|r| r.id.contains("MATH-1300")));
    let before = p.requirements.len();
    assert!(programs::append(&mut p, &codes, "economics-minor", 1).is_err());
    assert_eq!(p.requirements.len(), before);
}

#[test]
fn program_business_exclusion_is_order_independent_but_other_minors_can_share() {
    for first in ["business-administration-minor", "finance-ba"] {
        let second = if first == "finance-ba" {
            "business-administration-minor"
        } else {
            "finance-ba"
        };
        let (mut p, codes) = fixture();
        programs::append(&mut p, &codes, first, 1).unwrap();
        let before = p.requirements.len();
        assert!(programs::append(&mut p, &codes, second, 1).is_err());
        assert_eq!(p.requirements.len(), before);
    }
    let (mut p, codes) = fixture();
    programs::append(&mut p, &codes, "finance-ba", 1).unwrap();
    programs::append(&mut p, &codes, "marketing-minor", 1).unwrap();
}

#[test]
fn nested_elective_distributions_do_not_add_credits_and_scale_exactly() {
    let (mut p, codes) = fixture();
    for c in &mut p.courses {
        c.credits *= 2;
    }
    programs::append(&mut p, &codes, "english-ba", 2).unwrap();
    let r = p
        .requirements
        .iter()
        .position(|r| r.id.ends_with(":additional-upper"))
        .unwrap();
    assert_eq!(p.requirements[r].minimum_credits, 18);
    assert_eq!(p.policy.subset_limits.len(), 2);
    let index = |code| codes.iter().position(|c| c == code).unwrap();
    let mut plan = Plan {
        placements: vec![Placement::Completed; codes.len()],
        allocations: vec![vec![]; p.requirements.len()],
    };
    plan.allocations[r] = vec![index("ENGL-3110"), index("ENGL-3010"), index("ENGL-4500")];
    ross_rebuild_core::policy::audit(&p, &plan).unwrap();
    plan.allocations[r] = vec![index("ENGL-3110"), index("ENGL-3120"), index("ENGL-4500")];
    assert!(ross_rebuild_core::policy::audit(&p, &plan).is_err());
    let (mut p, codes) = fixture();
    for c in &mut p.courses {
        c.credits *= 2;
    }
    programs::append(&mut p, &codes, "sociology-ba", 2).unwrap();
    assert_eq!(p.policy.subset_limits[0].maximum_credits, Some(18));
}

#[test]
fn owner_credit_and_code_corrections_are_explicit_and_exact() {
    assert_eq!(
        catalog::source_credit_units("(NULL credits)", 1).unwrap(),
        0
    );
    assert_eq!(catalog::source_credit_units("0", 1).unwrap(), 0);
    assert_eq!(catalog::source_credit_units("(1.5 credits)", 2).unwrap(), 3);
    for bad in ["", "unknown", "(1-4 credits)", "-1", "1.5"] {
        assert!(catalog::source_credit_units(bad, 1).is_err());
    }
    assert!(catalog::source_credit_units("NULL", 0).is_err());
    assert_eq!(catalog::canonical_course_code("MKTG-3100"), "MKTG-2100");
    assert_eq!(catalog::canonical_course_code("MTKG-4810"), "MKTG-4810");
    let (mut p, mut codes) = fixture();
    let i = codes.iter().position(|c| c == "MKTG-2100").unwrap();
    codes[i] = "MKTG-3100".into();
    programs::append(&mut p, &codes, "graphic-design-ba", 1).unwrap();
    assert!(
        p.requirements
            .iter()
            .find(|r| r.id.ends_with(":MKTG-2100"))
            .unwrap()
            .eligible
            .contains(&i)
    );
}

#[test]
fn complete_anatomy_bundle_is_required_and_cannot_fill_electives_twice() {
    let (mut p, codes) = fixture();
    programs::append(&mut p, &codes, "exercise-science-minor", 1).unwrap();
    let choice = &p.policy.alternative_allocations[0];
    let index = |code| codes.iter().position(|c| c == code).unwrap();
    let mut plan = Plan {
        placements: vec![Placement::Completed; codes.len()],
        allocations: vec![vec![]; p.requirements.len()],
    };
    plan.allocations[choice.requirement] = vec![index("BIOL-2242")];
    assert!(policy::audit(&p, &plan).is_err());
    plan.allocations[choice.requirement].push(index("BIOL-2243"));
    policy::audit(&p, &plan).unwrap();
    plan.allocations[choice.requirement].push(index("EXSC-2240"));
    assert!(policy::audit(&p, &plan).is_err());
}

#[test]
fn psychology_uses_four_of_all_eight_zero_credit_sessions_and_evca_credits_are_filtered() {
    let (mut p, codes) = fixture();
    programs::append(&mut p, &codes, "psychology-ba", 1).unwrap();
    let r = p
        .requirements
        .iter()
        .find(|r| r.id.ends_with(":preparation-attendance"))
        .unwrap();
    assert_eq!((r.minimum_courses, r.eligible.len()), (4, 8));
    assert!(r.eligible.iter().all(|&i| p.courses[i].credits == 0));
    let (mut p, codes) = fixture();
    programs::append(
        &mut p,
        &codes,
        "evangelization-catechesis-ba-youth-ministry-catechesis-specialization",
        1,
    )
    .unwrap();
    let r = p
        .requirements
        .iter()
        .find(|r| r.id.ends_with(":elective"))
        .unwrap();
    assert_eq!(r.maximum_courses, Some(1));
    assert!(r.eligible.iter().all(|&i| p.courses[i].credits >= 3));
    assert!(r.eligible.iter().any(|&i| codes[i] == "THEO-3960"));
}

#[test]
fn inferred_laboratory_and_studio_pools_have_reviewed_source_evidence() {
    let source: Value = serde_json::from_str(include_str!(
        "../../../catalog/2026-27/source-extraction.json"
    ))
    .unwrap();
    let defs = definitions();
    let bio = defs["programs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|p| p["id"] == "biology-minor")
        .unwrap();
    let pool = &bio["groups"][0]["codes"];
    assert_eq!(pool.as_array().unwrap().len(), 16);
    for code in pool.as_array().unwrap() {
        let c = source["courses"]
            .as_array()
            .unwrap()
            .iter()
            .find(|c| c["code"] == *code)
            .unwrap();
        assert_eq!(c["hours"], "(4 credits)");
        assert!(c["text"].as_str().unwrap().to_lowercase().contains("lab"));
    }
    let art = defs["programs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|p| p["id"] == "art-ba")
        .unwrap();
    let pool = art["groups"][0]["codes"].as_array().unwrap();
    for excluded in [
        "ART-2410", "ART-3210", "ART-3411", "ART-3412", "ART-3413", "ART-3414", "ART-3415",
        "ART-3900", "ART-4901", "ART-4457", "ART-4460", "ART-4461", "ART-4462",
    ] {
        assert!(!pool.iter().any(|c| c == excluded));
    }
}

#[test]
fn journalism_accepts_two_one_credit_practicums_and_ceng_has_only_chemistry_elective() {
    let (mut p, codes) = fixture();
    programs::append(&mut p, &codes, "journalism-mass-communications-ba", 1).unwrap();
    let r = p
        .requirements
        .iter()
        .find(|r| r.id.ends_with(":practicums"))
        .unwrap();
    assert_eq!((r.minimum_courses, r.minimum_credits), (2, 0));
    let yearbook: Vec<_> = ["MCOM-1200", "MCOM-1210"]
        .iter()
        .map(|code| codes.iter().position(|c| c == code).unwrap())
        .collect();
    assert_eq!(
        yearbook.iter().map(|&i| p.courses[i].credits).sum::<u32>(),
        2
    );
    assert!(yearbook.iter().all(|i| r.eligible.contains(i)));
    let outside = p
        .policy
        .subset_limits
        .iter()
        .find(|s| s.maximum_courses == 1)
        .unwrap();
    let outside_codes: BTreeSet<_> = outside
        .courses
        .iter()
        .map(|&i| catalog::canonical_course_code(&codes[i]))
        .collect();
    assert_eq!(
        outside_codes,
        BTreeSet::from(["MKTG-2100".to_owned(), "GRDN-2100".to_owned()])
    );
    let (mut p, codes) = fixture();
    programs::append(&mut p, &codes, "chemical-engineering-bs", 1).unwrap();
    let elective = p
        .requirements
        .iter()
        .find(|r| r.id.ends_with(":advanced-chemistry-elective"))
        .unwrap();
    assert_eq!(elective.minimum_credits, 3);
    assert!(
        elective
            .eligible
            .iter()
            .all(|&i| codes[i].starts_with("CHEM-") && p.courses[i].upper)
    );
    assert!(
        !p.requirements
            .iter()
            .any(|r| r.id.contains("chemical-engineering-elective"))
    );
    assert!(!programs::REVIEWED.contains(&"secondary-education-ba"));
}
