//! Declarative, code-referenced course rules. Text extraction is not executable input.
use crate::{
    Problem,
    conditions::{Condition, EnrollmentRule, Timing},
};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Owner-confirmed catalog spelling corrections. Raw snapshots retain provenance.
pub fn canonical_course_code(code: &str) -> String {
    if code == "MKTG-3100" {
        return "MKTG-2100".into();
    }
    if let Some(number) = code.strip_prefix("MTKG-") {
        return format!("MKTG-{number}");
    }
    code.into()
}

/// Fixed source credits in exact caller-scaled units. The owner confirms literal
/// NULL and zero are interchangeable; absent/variable/invalid values still error.
pub fn source_credit_units(hours: &str, scale: u32) -> Result<u32, String> {
    if scale == 0 {
        return Err("Credit scale must be positive".into());
    }
    let token = hours
        .trim()
        .trim_start_matches('(')
        .split_whitespace()
        .next()
        .ok_or("Missing credit value")?
        .trim_end_matches(')');
    if token.eq_ignore_ascii_case("NULL") {
        return Ok(0);
    }
    let (whole, fraction) = token.split_once('.').unwrap_or((token, ""));
    if whole.is_empty()
        || !whole.chars().all(|c| c.is_ascii_digit())
        || !fraction.chars().all(|c| c.is_ascii_digit())
    {
        return Err(format!("Credit value is not fixed: {hours}"));
    }
    let denominator = 10u64
        .checked_pow(
            fraction
                .len()
                .try_into()
                .map_err(|_| "Credit precision overflow")?,
        )
        .ok_or("Credit precision overflow")?;
    let whole: u64 = whole.parse().map_err(|_| "Credit overflow")?;
    let fractional: u64 = if fraction.is_empty() {
        0
    } else {
        fraction.parse().map_err(|_| "Credit overflow")?
    };
    let numerator = whole
        .checked_mul(denominator)
        .and_then(|v| v.checked_add(fractional))
        .and_then(|v| v.checked_mul(u64::from(scale)))
        .ok_or("Credit overflow")?;
    if numerator % denominator != 0 {
        return Err("Credit value is not exact at chosen scale".into());
    }
    (numerator / denominator)
        .try_into()
        .map_err(|_| "Credit overflow".into())
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DepartmentCatalog {
    pub schema_version: u32,
    pub edition: String,
    pub department: String,
    pub scope: String,
    pub courses: Vec<CourseDefinition>,
}
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CourseDefinition {
    pub code: String,
    pub title: String,
    #[serde(deserialize_with = "deserialize_fixed_credits")]
    pub credits: u32,
    pub credit_source: String,
    pub offering: Offering,
    pub condition: Option<NamedCondition>,
    pub credit_excludes: Vec<String>,
    pub overload_exempt: bool,
    pub repeat_policy: RepeatPolicy,
    pub source_url: String,
    pub source_text: String,
    #[serde(default)]
    pub owner_decisions: Vec<String>,
}
#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Offering {
    Fall,
    Spring,
    Both,
    Discretionary,
    Infrequent,
}
#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RepeatPolicy {
    NotSpecified,
    DifferentProgrammingLanguage,
}
#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum NamedCondition {
    CreditsAtLeast {
        credits: u32,
    },
    All {
        children: Vec<NamedCondition>,
    },
    Any {
        children: Vec<NamedCondition>,
    },
    Not {
        child: Box<NamedCondition>,
    },
    Course {
        code: String,
        timing: NamedTiming,
        minimum_grade: Option<String>,
    },
    AtLeastCourses {
        count: usize,
        pool: Vec<String>,
        timing: NamedTiming,
    },
    Fact {
        id: String,
    },
    Permission {
        id: String,
        authority: String,
        reason: String,
    },
}

fn deserialize_fixed_credits<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> Result<u32, D::Error> {
    let value = serde_json::Value::deserialize(deserializer)?;
    match value {
        serde_json::Value::Null => Ok(0),
        serde_json::Value::String(s) => {
            source_credit_units(&s, 1).map_err(serde::de::Error::custom)
        }
        serde_json::Value::Number(n) => n
            .as_u64()
            .and_then(|n| n.try_into().ok())
            .ok_or_else(|| serde::de::Error::custom("Invalid fixed credit value")),
        _ => Err(serde::de::Error::custom("Invalid fixed credit value")),
    }
}

fn canonicalize_condition(condition: &mut NamedCondition) {
    match condition {
        NamedCondition::All { children } | NamedCondition::Any { children } => {
            children.iter_mut().for_each(canonicalize_condition)
        }
        NamedCondition::Not { child } => canonicalize_condition(child),
        NamedCondition::Course { code, .. } => *code = canonical_course_code(code),
        NamedCondition::AtLeastCourses { pool, .. } => {
            *pool = pool
                .iter()
                .map(|code| canonical_course_code(code))
                .collect();
            pool.sort();
            pool.dedup();
        }
        _ => {}
    }
}
#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NamedTiming {
    Prior,
    PriorOrSame,
    Same,
    ImmediatelyPrevious,
}
impl From<NamedTiming> for Timing {
    fn from(t: NamedTiming) -> Self {
        match t {
            NamedTiming::Prior => Self::Prior,
            NamedTiming::PriorOrSame => Self::PriorOrSame,
            NamedTiming::Same => Self::Same,
            NamedTiming::ImmediatelyPrevious => Self::ImmediatelyPrevious,
        }
    }
}
#[derive(Clone, Copy, Debug)]
pub enum Season {
    Fall,
    Spring,
}
#[derive(Clone, Debug, Default)]
pub struct ApplicationReport {
    pub applied_codes: Vec<String>,
    pub uncertain_offerings: Vec<String>,
    pub external_references: Vec<String>,
    pub repeat_policy_notes: Vec<String>,
}

impl DepartmentCatalog {
    pub fn parse(json: &str) -> Result<Self, String> {
        let mut catalog: Self = serde_json::from_str(json).map_err(|e| e.to_string())?;
        for course in &mut catalog.courses {
            course.code = canonical_course_code(&course.code);
            course.credit_excludes = course
                .credit_excludes
                .iter()
                .map(|c| canonical_course_code(c))
                .collect();
            if let Some(condition) = &mut course.condition {
                canonicalize_condition(condition);
            }
        }
        if catalog.schema_version != 1 || catalog.edition != "2026-2027" {
            return Err("Unsupported catalog schema/edition".into());
        }
        let mut seen = BTreeSet::new();
        for c in &catalog.courses {
            if c.code.is_empty()
                || c.title.is_empty()
                || c.source_url.is_empty()
                || c.source_text.is_empty()
                || c.credit_source.is_empty()
                || !seen.insert(&c.code)
            {
                return Err("Invalid/duplicate course definition or missing provenance".into());
            }
            if let Some(condition) = &c.condition {
                condition.validate()?;
            }
        }
        Ok(catalog)
    }
    pub fn math_cs() -> Result<Self, String> {
        Self::parse(include_str!("../../../catalog/2026-27/math-cs.json"))
    }

    /// Applies definitions to an explicitly restricted candidate universe. This does
    /// not perform prerequisite closure or import missing courses. Completed accepted
    /// credits are retained. Future fixed credits and offering terms come from source.
    pub fn apply_to_existing_candidates(
        &self,
        p: &mut Problem,
        codes: &[String],
        seasons: &[Season],
        scale: u32,
        include_uncertain: bool,
    ) -> Result<ApplicationReport, String> {
        p.validate()?;
        if codes.len() != p.courses.len() || seasons.len() != p.academic_maxima.len() || scale == 0
        {
            return Err("Invalid course metadata, term calendar, or credit scale".into());
        }
        let canonical_codes: Vec<_> = codes
            .iter()
            .map(|code| canonical_course_code(code))
            .collect();
        let codes = canonical_codes.as_slice();
        let definitions: BTreeMap<_, _> =
            self.courses.iter().map(|d| (d.code.as_str(), d)).collect();
        let mut by_code: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for (i, code) in codes.iter().enumerate() {
            by_code.entry(code).or_default().push(i);
        }
        let mut updated = p.clone();
        let mut report = ApplicationReport::default();
        for (i, code) in codes.iter().enumerate() {
            let Some(d) = definitions.get(code.as_str()) else {
                continue;
            };
            if updated
                .policy
                .enrollment_rules
                .iter()
                .any(|r| r.course == i)
            {
                return Err(format!(
                    "Course rule already attached: {}",
                    updated.courses[i].id
                ));
            }
            if !updated.courses[i].completed {
                updated.courses[i].credits =
                    d.credits.checked_mul(scale).ok_or("Credit overflow")?;
                updated.courses[i].offered = seasons
                    .iter()
                    .enumerate()
                    .filter_map(|(t, s)| {
                        let matches = match (d.offering, s) {
                            (Offering::Both, _)
                            | (Offering::Fall, Season::Fall)
                            | (Offering::Spring, Season::Spring) => true,
                            (Offering::Discretionary | Offering::Infrequent, _) => {
                                include_uncertain
                            }
                            _ => false,
                        };
                        matches.then_some(t)
                    })
                    .collect();
            }
            updated.courses[i].upper = d
                .code
                .split_once('-')
                .and_then(|(_, n)| n.parse::<u32>().ok())
                .is_some_and(|n| (3000..5000).contains(&n));
            updated.courses[i].exempt = d.overload_exempt;
            if matches!(d.offering, Offering::Discretionary | Offering::Infrequent)
                && !updated.courses[i].completed
            {
                report
                    .uncertain_offerings
                    .push(updated.courses[i].id.clone());
            }
            if let Some(c) = &d.condition {
                let bound = c.bind(&by_code, &definitions, &updated.courses[i].id, &mut report)?;
                updated.policy.enrollment_rules.push(EnrollmentRule {
                    course: i,
                    condition: bound,
                });
            }
            for excluded in &d.credit_excludes {
                if let Some(indices) = by_code.get(excluded.as_str()) {
                    for &j in indices {
                        if !updated
                            .policy
                            .credit_exclusions
                            .iter()
                            .any(|&(a, b)| (a == i && b == j) || (a == j && b == i))
                        {
                            updated.policy.credit_exclusions.push((i, j));
                        }
                    }
                }
            }
            if let RepeatPolicy::DifferentProgrammingLanguage = d.repeat_policy {
                report.repeat_policy_notes.push(format!("{}: repeat credit requires a different programming language; validate topic metadata before adding repeated instances",d.code));
                if by_code[d.code.as_str()].len() > 1 {
                    return Err("Programming-language repeat metadata is required before repeated CSCI-2000 instances can be admitted".into());
                }
            }
            report.applied_codes.push(d.code.clone());
        }
        updated.validate()?;
        report.external_references.sort();
        report.external_references.dedup();
        *p = updated;
        Ok(report)
    }
}

impl NamedCondition {
    fn validate(&self) -> Result<(), String> {
        match self {
            Self::All { children } | Self::Any { children } => {
                if children.is_empty() {
                    return Err("Empty named logical expression".into());
                }
                for c in children {
                    c.validate()?;
                }
            }
            Self::Not { child } => child.validate()?,
            Self::Course { code, .. } if code.is_empty() => {
                return Err("Empty course reference".into());
            }
            Self::AtLeastCourses { count, pool, .. } => {
                let mut unique = BTreeSet::new();
                if *count == 0 || pool.iter().any(|c| c.is_empty() || !unique.insert(c)) {
                    return Err("Invalid counted-course pool".into());
                }
            }
            Self::Fact { id } if id.is_empty() => return Err("Empty fact identity".into()),
            Self::Permission {
                id,
                authority,
                reason,
            } if id.is_empty() || authority.is_empty() || reason.is_empty() => {
                return Err("Incomplete permission rule".into());
            }
            _ => {}
        }
        Ok(())
    }
    pub(crate) fn bind(
        &self,
        by_code: &BTreeMap<&str, Vec<usize>>,
        definitions: &BTreeMap<&str, &CourseDefinition>,
        instance: &str,
        report: &mut ApplicationReport,
    ) -> Result<Condition, String> {
        let bind_course = |code: &str,
                           timing: NamedTiming,
                           grade: &Option<String>,
                           report: &mut ApplicationReport| {
            match by_code.get(code) {
                Some(indices) => {
                    let children: Vec<_> = indices
                        .iter()
                        .map(|&index| Condition::Course {
                            index,
                            timing: timing.into(),
                            minimum_grade: grade.clone(),
                        })
                        .collect();
                    if children.len() == 1 {
                        children[0].clone()
                    } else {
                        Condition::Any(children)
                    }
                }
                None if definitions.contains_key(code) => Condition::AtLeast {
                    count: 1,
                    children: vec![],
                },
                None => {
                    report.external_references.push(code.into());
                    Condition::Unresolved(format!(
                        "Referenced course {code} requires another reviewed department/candidate definition"
                    ))
                }
            }
        };
        Ok(match self {
            Self::CreditsAtLeast { credits } => Condition::CreditsAtLeast(*credits),
            Self::All { children } => Condition::All(
                children
                    .iter()
                    .map(|c| c.bind(by_code, definitions, instance, report))
                    .collect::<Result<_, _>>()?,
            ),
            Self::Any { children } => Condition::Any(
                children
                    .iter()
                    .map(|c| c.bind(by_code, definitions, instance, report))
                    .collect::<Result<_, _>>()?,
            ),
            Self::Not { child } => Condition::Not(Box::new(child.bind(
                by_code,
                definitions,
                instance,
                report,
            )?)),
            Self::Course {
                code,
                timing,
                minimum_grade,
            } => bind_course(code, *timing, minimum_grade, report),
            Self::AtLeastCourses {
                count,
                pool,
                timing,
            } => Condition::AtLeast {
                count: *count,
                children: pool
                    .iter()
                    .map(|code| bind_course(code, *timing, &None, report))
                    .collect(),
            },
            Self::Fact { id } => Condition::Fact(id.clone()),
            Self::Permission {
                id,
                authority,
                reason,
            } => Condition::Permission {
                id: format!("{id}:{instance}"),
                authority: authority.clone(),
                reason: reason.clone(),
            },
        })
    }
}

/// Apply course-owned completion companions to elective allocations in the named program.
/// Presence counts completed history or any planned term, without forcing co-allocation.
pub fn append_elective_companions(
    p: &mut Problem,
    codes: &[String],
    program: &str,
) -> Result<(), String> {
    use std::sync::OnceLock;
    static RECORDS: OnceLock<serde_json::Value> = OnceLock::new();
    let data = RECORDS.get_or_init(|| {
        serde_json::from_str(include_str!("../../../catalog/2026-27/courses.json"))
            .expect("validated catalog")
    });
    let scope = format!("program:{program}");
    for record in data["courses"].as_array().ok_or("Missing courses")? {
        let Some(partners) = record["elective_companion_codes"].as_array() else {
            continue;
        };
        if !record["elective_companion_programs"]
            .as_array()
            .is_some_and(|v| v.iter().any(|v| v == program))
        {
            continue;
        }
        let code = record["code"].as_str().ok_or("Missing course code")?;
        for (course, _) in codes.iter().enumerate().filter(|(_, c)| c.as_str() == code) {
            for (requirement, r) in p.requirements.iter().enumerate() {
                if r.scope != scope
                    || r.id == format!("{scope}:{code}")
                    || !r.eligible.contains(&course)
                {
                    continue;
                }
                for partner in partners {
                    let partner = partner.as_str().ok_or("Invalid elective companion")?;
                    let any_of = codes
                        .iter()
                        .enumerate()
                        .filter_map(|(i, c)| (c == partner).then_some(i))
                        .collect();
                    p.policy
                        .allocation_presence
                        .push(crate::policy::AllocationPresence {
                            requirement,
                            course,
                            any_of,
                        });
                }
            }
        }
    }
    p.validate()
}
