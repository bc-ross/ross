//! Reviewed Core course requirements, separate from language proficiency evidence.
use crate::{Problem, Requirement, policy::AllocationLimit};

pub const FITNESS: &[&str] = &[
    "EXSC-SWMP",
    "EXSC-1100",
    "EXSC-1101",
    "EXSC-1105",
    "EXSC-1106",
    "EXSC-1107",
    "EXSC-1108",
    "EXSC-1111",
    "EXSC-1116",
    "EXSC-1117",
    "EXSC-1119",
    "EXSC-1126",
    "EXSC-1128",
    "EXSC-1129",
    "MILS-1160",
    "MILS-2160",
    "MILS-3160",
];

/// This installs the five course-based Core components. Language proficiency is
/// intentionally a separate requirement; this function is not a complete gened builder.
/// Honors substitutions are outside this ordinary-student slice (deferred scope).
pub fn append_course_components(
    p: &mut Problem,
    codes: &[String],
    nursing_major: bool,
) -> Result<(), String> {
    p.validate()?;
    if codes.len() != p.courses.len() || codes.iter().any(|c| c.is_empty()) {
        return Err("Invalid course code metadata".into());
    }
    if p.requirements.iter().any(|r| r.id.starts_with("core:")) {
        return Err("Core already attached".into());
    }
    let mut updated = p.clone();
    let wellness = if nursing_major {
        vec!["EXSC-1115", "NURS-3200"]
    } else {
        vec!["EXSC-1115"]
    };
    // Owner confirms this substitution for every pathway.
    let philosophy_pool = vec!["PHIL-2100", "PHIL-2310"];
    for (id, pool) in [
        ("composition", vec!["ENGL-1000", "ENGL-1010"]),
        ("theology", vec!["THEO-1100"]),
        ("wellness", wellness),
        ("philosophy", philosophy_pool),
        ("fitness", FITNESS.to_vec()),
    ] {
        updated.requirements.push(Requirement {
            id: format!("core:{id}"),
            scope: format!("core:{id}"),
            eligible: codes
                .iter()
                .enumerate()
                .filter_map(|(i, c)| pool.contains(&c.as_str()).then_some(i))
                .collect(),
            minimum_courses: 1,
            minimum_credits: 0,
            minimum_upper_credits: 0,
            maximum_courses: Some(1),
        });
    }
    install_core_foundation_exclusions(&mut updated)?;
    for (left, code) in codes.iter().enumerate() {
        if code != "PHIL-2100" {
            continue;
        }
        for (right, other) in codes.iter().enumerate() {
            if other == "PHIL-2310"
                && !updated
                    .policy
                    .credit_exclusions
                    .iter()
                    .any(|&(a, b)| (a == left && b == right) || (a == right && b == left))
            {
                updated.policy.credit_exclusions.push((left, right));
            }
        }
    }
    updated.validate()?;
    *p = updated;
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum LanguageLevel {
    FirstSemester,
    SecondSemester,
}

#[derive(Clone, Debug)]
pub struct LanguageCourse {
    pub course: usize,
    pub language: String,
    /// Explicitly reviewed competency level, never inferred from credits.
    pub level: LanguageLevel,
}

#[derive(Clone, Debug)]
pub struct ApprovedLanguageEvidence {
    pub language_or_approved_alternative: String,
    pub level: LanguageLevel,
    pub reference: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LanguageFulfillment {
    ApprovedEvidence(String),
    CourseRequirement(usize),
}

/// Full geneds require SecondSemester; the reduced language alternative requires
/// FirstSemester. Two FirstSemester records never combine into SecondSemester.
/// Existing accepted course instances remain fixed history. Their normal course
/// prerequisites govern which next language course can be planned.
pub fn append_language(
    p: &mut Problem,
    courses: &[LanguageCourse],
    required: LanguageLevel,
    evidence: &[ApprovedLanguageEvidence],
) -> Result<LanguageFulfillment, String> {
    p.validate()?;
    if p.requirements.iter().any(|r| r.id == "core:language") {
        return Err("Language already attached".into());
    }
    let mut seen = std::collections::BTreeSet::new();
    if courses
        .iter()
        .any(|c| c.course >= p.courses.len() || c.language.is_empty() || !seen.insert(c.course))
        || evidence
            .iter()
            .any(|e| e.reference.is_empty() || e.language_or_approved_alternative.is_empty())
    {
        return Err("Invalid language course metadata or approved evidence".into());
    }
    if let Some(approved) = evidence.iter().find(|e| e.level >= required) {
        return Ok(LanguageFulfillment::ApprovedEvidence(
            approved.reference.clone(),
        ));
    }
    let r = p.requirements.len();
    p.requirements.push(Requirement {
        id: "core:language".into(),
        scope: "core:language".into(),
        eligible: courses
            .iter()
            .filter(|c| c.level >= required)
            .map(|c| c.course)
            .collect(),
        minimum_courses: 1,
        minimum_credits: 0,
        minimum_upper_credits: 0,
        maximum_courses: Some(1),
    });
    install_core_foundation_exclusions(p)?;
    Ok(LanguageFulfillment::CourseRequirement(r))
}

/// Called by either builder so construction order cannot affect sharing policy.
pub fn install_core_foundation_exclusions(p: &mut Problem) -> Result<(), String> {
    let foundation = p
        .policy
        .allocation_limits
        .iter()
        .find(|l| l.id == "gened:one-foundation")
        .map(|l| l.requirements.clone())
        .unwrap_or_default();
    let core: Vec<_> = p
        .requirements
        .iter()
        .enumerate()
        .filter_map(|(i, r)| r.id.starts_with("core:").then_some(i))
        .collect();
    for c in core {
        for &f in &foundation {
            let id = format!("core-foundation:{c}:{f}");
            if !p.policy.allocation_limits.iter().any(|l| l.id == id) {
                p.policy.allocation_limits.push(AllocationLimit {
                    id,
                    requirements: vec![c, f],
                    maximum_per_instance: 1,
                });
            }
        }
    }
    p.validate()
}
