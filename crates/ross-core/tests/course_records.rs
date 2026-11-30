use ross_rebuild_core::gened_pools;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

#[test]
fn classics_capstone_pool_includes_every_current_4000_level_latin_course() {
    let data: Value =
        serde_json::from_str(include_str!("../../../catalog/2026-27/courses.json")).unwrap();
    let records = data["courses"].as_array().unwrap();
    let expected: BTreeSet<_> = records
        .iter()
        .filter_map(|record| {
            let code = record["code"].as_str()?;
            let number = code.strip_prefix("LATN-")?.parse::<u32>().ok()?;
            (record["scope"] == "undergraduate" && (4000..5000).contains(&number)).then_some(code)
        })
        .collect();
    let capstone = records
        .iter()
        .find(|record| record["code"] == "CLSC-4440")
        .unwrap();
    let condition = &capstone["enrollment_condition"];
    assert_eq!(condition["timing"], "prior");
    assert_eq!(condition["count"], 1);
    let actual: BTreeSet<_> = condition["pool"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(!expected.is_empty());
    assert_eq!(actual, expected);
}

#[test]
fn every_explicit_language_placement_reference_has_an_incoming_zero_credit_equivalent() {
    let data: Value =
        serde_json::from_str(include_str!("../../../catalog/2026-27/courses.json")).unwrap();
    let courses = data["courses"].as_array().unwrap();
    let mut references = BTreeSet::new();
    for c in courses.iter().filter(|c| {
        ["FREN-", "SPAN-", "LATN-", "GREK-", "ITAL-"]
            .iter()
            .any(|prefix| c["code"].as_str().unwrap().starts_with(prefix))
    }) {
        for clause in c["clause_evidence"].as_array().unwrap() {
            let text = clause["source_text"].as_str().unwrap();
            if let Some((base, _)) = text.split_once(" or placement") {
                references.insert(base.trim());
            }
        }
    }
    assert!(!references.is_empty());
    for base in references {
        let code = format!("{base}P");
        let award = courses
            .iter()
            .find(|c| c["code"] == code)
            .unwrap_or_else(|| panic!("Missing placement equivalent for {base}"));
        assert_eq!(award["credits"], 0);
        assert_eq!(award["incoming_only"], true);
        assert_eq!(award["prerequisite_equivalent_to"], base);
        assert!(award["enrollment_condition"].is_null());
    }
}

#[test]
fn reverse_gened_indexes_are_exactly_derived_from_course_records() {
    let data: Value =
        serde_json::from_str(include_str!("../../../catalog/2026-27/courses.json")).unwrap();
    let mut expected: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let mut codes = BTreeSet::new();
    for course in data["courses"].as_array().unwrap() {
        let code = course["code"].as_str().unwrap();
        assert!(codes.insert(code));
        for membership in course["geneds"].as_array().unwrap() {
            assert!(
                expected
                    .entry(membership["category"].as_str().unwrap())
                    .or_default()
                    .insert(code)
            );
            assert!(
                membership["source_url"]
                    .as_str()
                    .unwrap()
                    .starts_with("https://coursecatalog.benedictine.edu/")
            );
        }
    }
    assert_eq!(expected.len(), 13);
    for (category, courses) in expected {
        assert_eq!(
            gened_pools::pool(category)
                .unwrap()
                .iter()
                .copied()
                .collect::<BTreeSet<_>>(),
            courses
        );
    }
}

#[test]
fn uncertain_course_prose_is_preserved_as_unresolved_evidence() {
    let data: Value =
        serde_json::from_str(include_str!("../../../catalog/2026-27/courses.json")).unwrap();
    let courses = data["courses"].as_array().unwrap();
    assert_eq!(
        courses
            .iter()
            .filter(|c| c["scope"] == "undergraduate")
            .count(),
        1564
    );
    assert!(
        !courses
            .iter()
            .any(|c| c["code"] == "ARCH-3100" || c["code"] == "ARCH-3101")
    );
    let plant = courses.iter().find(|c| c["code"] == "BIOL-3312").unwrap();
    let prerequisites = plant["enrollment_condition"]["children"]
        .as_array()
        .unwrap();
    assert_eq!(prerequisites[0]["code"], "CHEM-1210");
    assert!(prerequisites[0]["minimum_grade"].is_null());
    assert_eq!(prerequisites[1]["minimum_grade"], "C");
    assert_eq!(prerequisites[2]["minimum_grade"], "C");
    let developmental = courses.iter().find(|c| c["code"] == "BIOL-3345").unwrap();
    let prerequisites = developmental["enrollment_condition"]["children"]
        .as_array()
        .unwrap();
    assert!(prerequisites[0]["minimum_grade"].is_null());
    assert!(prerequisites[1]["minimum_grade"].is_null());
    assert_eq!(prerequisites[2]["code"], "CHEM-1210");
    assert_eq!(prerequisites[2]["minimum_grade"], "C");
    assert!(
        !developmental["internal_review"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    assert_eq!(
        developmental["enrollment_condition"]["children"][0]["code"],
        "BIOL-1121"
    );
    let astronomy = courses.iter().find(|c| c["code"] == "ASTR-3000").unwrap();
    assert_eq!(astronomy["enrollment_condition"]["code"], "PHYS-2110");
    for c in courses
        .iter()
        .filter(|c| c["condition_status"] == "needs-review")
    {
        assert!(!c["unresolved"].as_array().unwrap().is_empty());
    }
}

#[test]
fn companion_metadata_matches_memberships_and_existing_course_records() {
    let data: Value =
        serde_json::from_str(include_str!("../../../catalog/2026-27/courses.json")).unwrap();
    let courses = data["courses"].as_array().unwrap();
    let codes: BTreeSet<_> = courses
        .iter()
        .map(|c| c["code"].as_str().unwrap())
        .collect();
    let mut pairs = 0;
    for course in courses {
        if let Some(companions) = course["gened_companion_codes"].as_array() {
            pairs += 1;
            assert!(!companions.is_empty());
            for companion in companions {
                assert!(codes.contains(companion.as_str().unwrap()));
            }
            for membership in course["geneds"].as_array().unwrap() {
                assert_eq!(
                    membership["fulfillment_condition"]["kind"],
                    "any_credited_course"
                );
                assert_eq!(
                    membership["fulfillment_condition"]["codes"]
                        .as_array()
                        .unwrap(),
                    companions
                );
            }
        }
        if course["geneds"]
            .as_array()
            .unwrap()
            .iter()
            .any(|g| g["category"] == "NW")
        {
            assert!(course["natural_world_lab"].is_boolean());
        }
    }
    assert_eq!(pairs, 12);
}

#[test]
fn internal_career_review_is_separate_from_mandatory_finance_eligibility() {
    let data: Value =
        serde_json::from_str(include_str!("../../../catalog/2026-27/courses.json")).unwrap();
    let courses = data["courses"].as_array().unwrap();
    for code in ["BIOL-2242", "BIOL-2243"] {
        let course = courses.iter().find(|c| c["code"] == code).unwrap();
        assert!(course["enrollment_condition"].is_null());
        assert!(course["unresolved"].as_array().unwrap().is_empty());
        assert!(
            course["internal_review"]
                .as_array()
                .unwrap()
                .iter()
                .any(|note| note["kind"] == "career-interest-wording")
        );
    }
    let finance = courses.iter().find(|c| c["code"] == "FINC-4920").unwrap();
    let conditions = finance["enrollment_condition"]["children"]
        .as_array()
        .unwrap();
    assert_eq!(conditions[0]["children"][0]["code"], "FINC-3100");
    assert_eq!(conditions[0]["children"][1]["code"], "FINC-4100");
    assert_eq!(conditions[1]["kind"], "any");
    let majors: BTreeSet<_> = conditions[1]["children"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["id"].as_str().unwrap())
        .collect();
    assert_eq!(
        majors,
        BTreeSet::from([
            "program:finance-ba",
            "program:finance-ba-specialization-banking",
            "program:accounting-ba"
        ])
    );
    assert_eq!(conditions[2]["kind"], "standing_at_least");
    assert_eq!(conditions[2]["level"], "junior");
}

#[test]
fn robotics_math_pool_includes_every_course_strictly_above_1120() {
    let data: Value =
        serde_json::from_str(include_str!("../../../catalog/2026-27/courses.json")).unwrap();
    let courses = data["courses"].as_array().unwrap();
    let expected: BTreeSet<_> = courses
        .iter()
        .filter_map(|c| c["code"].as_str())
        .filter(|code| {
            *code == "MATH-1020"
                || code
                    .strip_prefix("MATH-")
                    .and_then(|n| n.parse::<u32>().ok())
                    .is_some_and(|n| n > 1120)
        })
        .collect();
    let robotics = courses.iter().find(|c| c["code"] == "ENGR-1001").unwrap();
    let actual: BTreeSet<_> = robotics["enrollment_condition"]["children"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| {
            assert_eq!(c["timing"], "prior");
            c["code"].as_str().unwrap()
        })
        .collect();
    assert_eq!(actual, expected);
    assert!(!actual.contains("MATH-1120"));
    assert!(!actual.contains("MATH-1040"));
}

#[test]
fn source_pass_leaves_no_scan_only_undergraduate_record_or_untracked_missing_reference() {
    let data: Value =
        serde_json::from_str(include_str!("../../../catalog/2026-27/courses.json")).unwrap();
    let records = data["courses"].as_array().unwrap();
    let codes: BTreeSet<_> = records
        .iter()
        .map(|c| c["code"].as_str().unwrap())
        .collect();
    fn references<'a>(value: &'a Value, out: &mut Vec<&'a str>) {
        if value["kind"] == "course" {
            out.push(value["code"].as_str().unwrap());
        }
        if let Some(pool) = value["pool"].as_array() {
            out.extend(pool.iter().map(|v| v.as_str().unwrap()));
        }
        if let Some(children) = value["children"].as_array() {
            for child in children {
                references(child, out);
            }
        }
        if let Some(child) = value.get("child") {
            references(child, out);
        }
    }
    for record in records.iter().filter(|c| c["scope"] == "undergraduate") {
        assert_ne!(
            record["condition_status"], "no-condition-cue-found",
            "{}",
            record["code"]
        );
        if !record["geneds"].as_array().unwrap().is_empty() {
            assert!(
                matches!(
                    record["gened_condition_review"]["status"].as_str(),
                    Some(
                        "reviewed-source-batch"
                            | "reviewed-companion-completion"
                            | "reviewed-owner"
                    )
                ),
                "{}",
                record["code"]
            );
        }
        let mut refs = vec![];
        references(&record["enrollment_condition"], &mut refs);
        for code in refs.into_iter().filter(|code| !codes.contains(code)) {
            assert_eq!(
                record["condition_status"], "needs-review",
                "{}: {code}",
                record["code"]
            );
            assert!(
                record["unresolved"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|u| u["type"] == "missing_course_reference"
                        && u["source_text"].as_str().unwrap().contains(code)),
                "{}: {code}",
                record["code"]
            );
        }
    }
}
