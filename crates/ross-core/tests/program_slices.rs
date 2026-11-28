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
            .and_then(|h| h.trim_start_matches('(').split_whitespace().next())
            .and_then(|n| n.parse::<u32>().ok())
        else {
            continue;
        };
        let Some(number) = code
            .split_once('-')
            .and_then(|(_, n)| n.parse::<u32>().ok())
        else {
            continue;
        };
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
            if table["caption"] != "Course List" {
                continue;
            }
            for row in table["rows"].as_array().unwrap() {
                let Some(code) = row[0].as_str().filter(|c| {
                    (c.starts_with("SALE-") || c.ends_with("-COMP")) && !c.contains(' ')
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
fn every_data_program_has_saved_evidence_and_a_valid_allocation() {
    let source = sources();
    let definitions = definitions();
    assert_eq!(definitions["programs"].as_array().unwrap().len(), 20);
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
            assert!(
                page["text"]
                    .as_str()
                    .unwrap()
                    .contains(code.as_str().unwrap())
            );
        }
        for group in definition["groups"].as_array().unwrap() {
            for code in group["codes"].as_array().unwrap() {
                if id == "physics-minor" {
                    assert!(code.as_str().unwrap().starts_with("PHYS-"));
                    assert!(fixture().1.iter().any(|c| c == code.as_str().unwrap()));
                    continue;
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
        programs::append(&mut p, &codes, id, 1).unwrap();
        let mut used = BTreeSet::new();
        let mut allocations = vec![];
        for r in &p.requirements {
            let mut selected = vec![];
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
