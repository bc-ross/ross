//! Data-backed course-selection slices; not complete administrative audits.
use crate::{Problem, Requirement};
use serde::Deserialize;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Catalog {
    edition: String,
    status: String,
    programs: Vec<Program>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Program {
    id: String,
    source_url: String,
    fixed: Vec<String>,
    groups: Vec<Group>,
    notes: Vec<String>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Group {
    id: String,
    codes: Vec<String>,
    prefixes: Vec<String>,
    minimum_credits: u32,
    minimum_courses: usize,
    minimum_number: u32,
    minimum_upper_credits: u32,
    course_credits: Option<u32>,
    #[serde(default)]
    excluded_codes: Vec<String>,
}

pub(crate) fn append(
    p: &mut Problem,
    codes: &[String],
    program: &str,
    scale: u32,
) -> Result<bool, String> {
    let catalog: Catalog =
        serde_json::from_str(include_str!("../../../catalog/2026-27/program-slices.json"))
            .map_err(|e| e.to_string())?;
    if catalog.edition != "2026-2027" || catalog.status != "reviewed-course-selection-slices" {
        return Err("Unexpected program-slice edition/status".into());
    }
    let Some(definition) = catalog.programs.iter().find(|d| d.id == program) else {
        return Ok(false);
    };
    if !definition
        .source_url
        .starts_with("https://coursecatalog.benedictine.edu/")
    {
        return Err("Program source URL missing".into());
    }
    // Notes are retained evidence, not silently implemented administrative rules.
    let _notes = &definition.notes;
    let scope = format!("program:{program}");
    let mut requirements = Vec::new();
    let scaled = |n: u32| n.checked_mul(scale).ok_or("Credit overflow".to_owned());
    for code in &definition.fixed {
        requirements.push(Requirement {
            id: format!("{scope}:{code}"),
            scope: scope.clone(),
            eligible: codes
                .iter()
                .enumerate()
                .filter_map(|(i, c)| (c == code).then_some(i))
                .collect(),
            minimum_courses: 1,
            minimum_credits: 0,
            minimum_upper_credits: 0,
            maximum_courses: Some(1),
        });
    }
    for group in &definition.groups {
        let exact_credits = group.course_credits.map(scaled).transpose()?;
        let eligible = codes
            .iter()
            .enumerate()
            .filter_map(|(i, code)| {
                let prefix_match = code.split_once('-').is_some_and(|(prefix, number)| {
                    group.prefixes.iter().any(|p| p == prefix)
                        && number
                            .parse::<u32>()
                            .is_ok_and(|n| n >= group.minimum_number && n < 5000)
                });
                ((group.codes.contains(code) || prefix_match)
                    && !group.excluded_codes.contains(code)
                    && exact_credits.is_none_or(|credits| p.courses[i].credits == credits))
                .then_some(i)
            })
            .collect();
        requirements.push(Requirement {
            id: format!("{scope}:{}", group.id),
            scope: scope.clone(),
            eligible,
            minimum_courses: group.minimum_courses,
            minimum_credits: scaled(group.minimum_credits)?,
            minimum_upper_credits: scaled(group.minimum_upper_credits)?,
            maximum_courses: (!group.codes.is_empty() && group.minimum_courses == 1).then_some(1),
        });
    }
    let mut updated = p.clone();
    updated.requirements.extend(requirements);
    updated.validate()?;
    *p = updated;
    Ok(true)
}
