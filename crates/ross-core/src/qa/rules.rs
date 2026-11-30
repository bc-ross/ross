use super::InputCourse;
use crate::{
    catalog::{ApplicationReport, NamedCondition},
    conditions::{Condition, EnrollmentRule},
    *,
};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::OnceLock,
};

fn records() -> &'static BTreeMap<String, Value> {
    static RECORDS: OnceLock<BTreeMap<String, Value>> = OnceLock::new();
    RECORDS.get_or_init(|| {
        let data: Value =
            serde_json::from_str(include_str!("../../../../catalog/2026-27/courses.json"))
                .expect("Validated course records");
        let mut records: BTreeMap<String, Value> = data["courses"]
            .as_array()
            .unwrap()
            .iter()
            .map(|c| (c["code"].as_str().unwrap().to_owned(), c.clone()))
            .collect();
        // Materialize category selectors from course-owned memberships once, before
        // prerequisite closure and binding. New category-tagged courses then enter
        // every matching prerequisite pool without a second hand-maintained list.
        let mut category_pools: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for (code, record) in &records {
            if record["scope"] != "undergraduate" {
                continue;
            }
            for membership in record["geneds"].as_array().unwrap() {
                category_pools
                    .entry(membership["category"].as_str().unwrap().to_owned())
                    .or_default()
                    .push(code.clone());
            }
        }
        let numbered_courses: Vec<_> = records
            .iter()
            .filter_map(|(code, record)| {
                if record["scope"] != "undergraduate" {
                    return None;
                }
                let (prefix, number) = code.split_once('-')?;
                Some((code.clone(), prefix.to_owned(), number.parse::<u32>().ok()?))
            })
            .collect();
        fn resolve(
            value: &mut Value,
            pools: &BTreeMap<String, Vec<String>>,
            numbered: &[(String, String, u32)],
        ) {
            if value["kind"] == "at_least_courses"
                && let Some(category) = value["gened_category"].as_str()
            {
                let pool = pools
                    .get(category)
                    .expect("Unknown prerequisite gened category");
                value["pool"] = json!(pool);
                value.as_object_mut().unwrap().remove("gened_category");
            }
            if value["kind"] == "at_least_courses"
                && let Some(filter) = value.get("course_filter")
            {
                let prefix = filter["prefix"]
                    .as_str()
                    .expect("Missing course-filter prefix");
                let minimum = filter["minimum_number"]
                    .as_u64()
                    .expect("Missing course-filter minimum");
                let exclusions = filter["exclude_codes"]
                    .as_array()
                    .expect("Missing course-filter exclusions");
                let pool: Vec<_> = numbered
                    .iter()
                    .filter(|(code, candidate, number)| {
                        candidate == prefix
                            && u64::from(*number) >= minimum
                            && !exclusions.iter().any(|v| v.as_str() == Some(code.as_str()))
                    })
                    .map(|(code, _, _)| code.clone())
                    .collect();
                value["pool"] = json!(pool);
                value.as_object_mut().unwrap().remove("course_filter");
            }
            if let Some(children) = value.get_mut("children").and_then(Value::as_array_mut) {
                for child in children {
                    resolve(child, pools, numbered);
                }
            }
            if let Some(child) = value.get_mut("child") {
                resolve(child, pools, numbered);
            }
        }
        for record in records.values_mut() {
            resolve(
                &mut record["enrollment_condition"],
                &category_pools,
                &numbered_courses,
            );
        }
        records
    })
}
pub(super) fn record(code: &str) -> Option<&'static Value> {
    records().get(code)
}
pub(super) fn prerequisite_equivalent(code: &str) -> Option<&'static str> {
    record(code)?.get("prerequisite_equivalent_to")?.as_str()
}
// Confirmed identities cannot be taken twice, even in an isolated QA case
// that disables enrollment rules or geneds. Unconfirmed cross-list prose
// never creates a group automatically.
pub(super) fn append_identity_exclusions(p: &mut Problem, codes: &[String]) {
    let mut groups: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, code) in codes.iter().enumerate() {
        if let Some(group) = record(code).and_then(|r| r["same_course_group"].as_str()) {
            groups.entry(group).or_default().push(i);
        }
    }
    for indices in groups.values() {
        for (offset, &i) in indices.iter().enumerate() {
            for &j in &indices[offset + 1..] {
                if !p
                    .policy
                    .credit_exclusions
                    .iter()
                    .any(|&(a, b)| (a == i && b == j) || (a == j && b == i))
                {
                    p.policy.credit_exclusions.push((i, j));
                }
            }
        }
    }
}
pub(super) fn verification_flags(codes: &[String], plan: &Plan) -> Vec<String> {
    codes
        .iter()
        .enumerate()
        .filter(|(i, _)| matches!(plan.placements[*i], Placement::Term(_)))
        .flat_map(|(_, code)| {
            record(code)
                .and_then(|r| r["verification_notes"].as_array())
                .into_iter()
                .flatten()
                .filter_map(move |note| {
                    note["message"]
                        .as_str()
                        .map(|message| format!("{code}: {message}"))
                })
        })
        .collect()
}
fn references(c: &Value, negative: bool, out: &mut BTreeSet<String>) {
    if c["kind"] == "not" {
        references(&c["child"], true, out);
        return;
    }
    if !negative
        && c["kind"] == "course"
        && let Some(code) = c["code"].as_str()
    {
        out.insert(catalog::canonical_course_code(code));
    }
    if !negative
        && c["kind"] == "at_least_courses"
        && let Some(pool) = c["pool"].as_array()
    {
        out.extend(
            pool.iter()
                .filter_map(Value::as_str)
                .map(catalog::canonical_course_code),
        );
    }
    if let Some(children) = c["children"].as_array() {
        for child in children {
            references(child, negative, out);
        }
    }
}
pub(super) fn expand(
    inputs: &mut Vec<InputCourse>,
    excluded: &BTreeSet<String>,
) -> Result<Vec<String>, String> {
    let mut present: BTreeSet<_> = inputs
        .iter()
        .map(|c| catalog::canonical_course_code(&c.code))
        .collect();
    let mut added = vec![];
    let mut cursor = 0;
    while cursor < inputs.len() {
        if inputs.len() > 2000 {
            return Err("Prerequisite closure exceeds QA candidate limit".into());
        }
        let course = &inputs[cursor];
        cursor += 1;
        let completed = course.completed;
        let Some(record) = records().get(&catalog::canonical_course_code(&course.code)) else {
            continue;
        };
        let mut refs = BTreeSet::new();
        if !completed {
            references(&record["enrollment_condition"], false, &mut refs);
        }
        if let Some(partners) = record["elective_companion_codes"].as_array() {
            refs.extend(partners.iter().filter_map(Value::as_str).map(str::to_owned));
        }
        for code in refs {
            if present.contains(&code) || excluded.contains(&code) {
                continue;
            }
            let Some(record) = records().get(&code) else {
                continue;
            };
            let Some(credits) = record["credits"]
                .as_u64()
                .and_then(|v| u32::try_from(v).ok())
            else {
                continue;
            };
            inputs.push(InputCourse {
                code: code.clone(),
                credits,
                completed: false,
                exempt: false,
                term: None,
                prerequisites: vec![],
                corequisites: vec![],
                source: None,
            });
            present.insert(code.clone());
            added.push(code);
        }
    }
    Ok(added)
}
fn normalize(value: &mut Value, transfer: bool) -> Result<(), String> {
    if value["kind"] == "standing_below_junior" {
        *value = json!({"kind":"not","child":{"kind":"standing_at_least","level":"junior"}});
    }
    if value["kind"] == "standing_at_least" {
        let policy: Value = serde_json::from_str(include_str!(
            "../../../../catalog/2026-27/academic-policy.json"
        ))
        .map_err(|e| e.to_string())?;
        let level = value["level"].as_str().ok_or("Missing standing level")?;
        let key = if transfer && level == "junior" {
            "transfer_junior"
        } else {
            level
        };
        let credits = policy["standing_credits"][key]
            .as_u64()
            .ok_or("Unknown standing level")?;
        *value = json!({"kind":"credits_at_least","credits":credits});
        return Ok(());
    }
    if value["kind"] == "fact"
        && value["id"]
            .as_str()
            .is_some_and(|s| s.starts_with("standing:"))
    {
        let id = value["id"].as_str().unwrap().to_owned();
        let level = match id.trim_start_matches("standing:") {
            "sophomore-eligible" => "sophomore",
            "junior-or-senior" => "junior",
            level => level,
        };
        *value = json!({"kind":"standing_at_least","level":level});
        normalize(value, transfer)?;
    }
    if let Some(children) = value.get_mut("children").and_then(Value::as_array_mut) {
        for child in children {
            normalize(child, transfer)?;
        }
    }
    if value["kind"] == "not" {
        normalize(&mut value["child"], transfer)?;
    }
    Ok(())
}
fn facts(c: &Value, out: &mut BTreeSet<String>) {
    if c["kind"] == "fact"
        && let Some(id) = c["id"].as_str()
    {
        out.insert(id.to_owned());
    }
    if let Some(children) = c["children"].as_array() {
        for child in children {
            facts(child, out);
        }
    }
    if c["kind"] == "not" {
        facts(&c["child"], out);
    }
}
fn exclude_references(value: &mut Value, excluded: &BTreeSet<String>) {
    if value["kind"] == "course"
        && value["code"]
            .as_str()
            .is_some_and(|code| excluded.contains(&catalog::canonical_course_code(code)))
    {
        *value = json!({"kind":"at_least_courses","count":1,"pool":[],"timing":value["timing"]});
        return;
    }
    if value["kind"] == "at_least_courses"
        && let Some(pool) = value.get_mut("pool").and_then(Value::as_array_mut)
    {
        pool.retain(|v| {
            !v.as_str()
                .is_some_and(|code| excluded.contains(&catalog::canonical_course_code(code)))
        });
    }
    if let Some(children) = value.get_mut("children").and_then(Value::as_array_mut) {
        for child in children {
            exclude_references(child, excluded);
        }
    }
    if value["kind"] == "not" {
        exclude_references(&mut value["child"], excluded);
    }
}
pub(super) fn apply(
    p: &mut Problem,
    codes: &[String],
    input: &Value,
    excluded: &BTreeSet<String>,
) -> Result<BTreeMap<usize, String>, String> {
    let mut report = BTreeMap::new();
    let selected: Vec<String> =
        serde_json::from_value(input["programs"].clone()).map_err(|e| e.to_string())?;
    let mut by_code: BTreeMap<&str, Vec<usize>> = codes
        .iter()
        .enumerate()
        .map(|(i, c)| (c.as_str(), vec![i]))
        .collect();
    for (i, code) in codes.iter().enumerate() {
        if p.courses[i].completed
            && let Some(base) = prerequisite_equivalent(code)
        {
            by_code.entry(base).or_default().push(i);
        }
    }
    if let Some(languages) = input.get("nativeLanguages") {
        let languages: Vec<String> =
            serde_json::from_value(languages.clone()).map_err(|e| e.to_string())?;
        for language in ["french", "spanish", "english"] {
            p.policy.facts.insert(
                format!("native:{language}"),
                vec![
                    languages
                        .iter()
                        .any(|value| value.trim().eq_ignore_ascii_case(language));
                    p.academic_maxima.len()
                ],
            );
        }
    }
    let mut application = ApplicationReport::default();
    for (i, code) in codes.iter().enumerate() {
        if let Some(excludes) = records().get(code).and_then(|r| {
            r["credit_excludes"]
                .as_array()
                .or_else(|| r["reviewed_definition"]["credit_excludes"].as_array())
        }) {
            for other in excludes.iter().filter_map(Value::as_str) {
                if let Some(indices) = by_code.get(catalog::canonical_course_code(other).as_str()) {
                    for &j in indices {
                        if codes[j] != catalog::canonical_course_code(other) {
                            continue;
                        }
                        if !p
                            .policy
                            .credit_exclusions
                            .iter()
                            .any(|&(a, b)| (a == i && b == j) || (a == j && b == i))
                        {
                            p.policy.credit_exclusions.push((i, j));
                        }
                    }
                }
            }
        }
        if p.courses[i].completed {
            continue;
        }
        let Some(record) = records().get(code) else {
            report.insert(
                i,
                "no normalized course definition; explicit QA dependencies only".into(),
            );
            continue;
        };
        let status = record["condition_status"].as_str().unwrap_or("unknown");
        if status == "needs-review" {
            report.insert(i,"additional source conditions still need review; only normalized clauses are enforced".into());
        }
        let mut value = record["enrollment_condition"].clone();
        if value.is_null() {
            continue;
        }
        normalize(
            &mut value,
            input["transferredFromCollege"].as_bool().unwrap_or(false),
        )?;
        let effective_exclusions: BTreeSet<_> = excluded
            .iter()
            .filter(|base| {
                !codes.iter().enumerate().any(|(j, code)| {
                    p.courses[j].completed && prerequisite_equivalent(code) == Some(base.as_str())
                })
            })
            .cloned()
            .collect();
        exclude_references(&mut value, &effective_exclusions);
        let mut refs = BTreeSet::new();
        references(&value, false, &mut refs);
        if refs.iter().any(|c| !by_code.contains_key(c.as_str())) {
            report.insert(
                i,
                format!(
                    "unresolved prerequisite candidates/credits: {}",
                    refs.iter()
                        .filter(|c| !by_code.contains_key(c.as_str()))
                        .cloned()
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            );
        }
        let mut required_facts = BTreeSet::new();
        facts(&value, &mut required_facts);
        for id in required_facts {
            if id.starts_with("program:") && !p.policy.facts.contains_key(&id) {
                let name = id.trim_start_matches("program:");
                let active = match name {
                    "computer-science-major" => selected.iter().any(|s| {
                        ["computer-science-ba", "computer-science-bs"].contains(&s.as_str())
                    }),
                    "math-major" | "mathematics-major" => {
                        selected.iter().any(|s| s == "mathematics-ba")
                    }
                    _ => selected.iter().any(|s| s == name),
                };
                p.policy
                    .facts
                    .insert(id.clone(), vec![active; p.academic_maxima.len()]);
            }
            if !id.starts_with("native:")
                && !id.starts_with("calendar:")
                && id != "student:varsity-sport"
                && let Some(value) = input["facts"][&id].as_bool()
            {
                p.policy
                    .facts
                    .insert(id, vec![value; p.academic_maxima.len()]);
            }
        }
        let named: NamedCondition = serde_json::from_value(value)
            .map_err(|e| format!("Invalid normalized condition for {code}: {e}"))?;
        let condition: Condition =
            named.bind(&by_code, &BTreeMap::new(), code, &mut application)?;
        // An unresolved alternative must not discard separate mandatory AND
        // clauses. Preserve each fully connected conjunct and report the rest.
        let mut conjuncts = vec![];
        flatten_conjuncts(&condition, &mut conjuncts);
        for conjunct in conjuncts {
            let unresolved = p.courses[i]
                .offered
                .iter()
                .find_map(|&t| conditions::specialize(p, conjunct, t).err());
            if let Some(reason) = unresolved {
                report.insert(
                    i,
                    format!("condition not connected without evidence: {reason}"),
                );
            } else {
                p.policy.enrollment_rules.push(EnrollmentRule {
                    course: i,
                    condition: conjunct.clone(),
                });
            }
        }
    }
    p.validate()?;
    Ok(report)
}

fn flatten_conjuncts<'a>(condition: &'a Condition, out: &mut Vec<&'a Condition>) {
    if let Condition::All(children) = condition {
        for child in children {
            flatten_conjuncts(child, out);
        }
    } else {
        out.push(condition);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn missing_alternative_does_not_discard_an_independent_mandatory_clause() {
        let p = Problem {
            courses: vec![],
            requirements: vec![],
            academic_maxima: vec![18],
            policy: Default::default(),
        };
        let condition = Condition::All(vec![
            Condition::CreditsAtLeast(15),
            Condition::Any(vec![
                Condition::Unresolved("Missing course record".into()),
                Condition::Fact("unknown-approval".into()),
            ]),
        ]);
        let mut clauses = vec![];
        flatten_conjuncts(&condition, &mut clauses);
        assert_eq!(clauses.len(), 2);
        assert!(matches!(
            conditions::specialize(&p, clauses[0], 0).unwrap(),
            conditions::Residual::Constant(false)
        ));
        assert!(conditions::specialize(&p, clauses[1], 0).is_err());
        // An OR is kept intact; its children are never promoted to mandatory rules.
        assert!(matches!(clauses[1], Condition::Any(_)));
    }
}
