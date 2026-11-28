//! Data-backed course-selection slices; not complete administrative audits.
use crate::{Problem, Requirement};
use serde::Deserialize;
use std::collections::BTreeSet;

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
    #[serde(default)]
    allocation_budgets: Vec<NamedBudget>,
    #[serde(default)]
    requires_programs_any: Vec<String>,
    #[serde(default)]
    requires_other_major: bool,
    #[serde(default)]
    enrollment_permissions: Vec<EnrollmentPermission>,
    #[serde(default)]
    waivable_fixed: std::collections::BTreeMap<String, String>,
    #[serde(default)]
    minimum_upper_credits: u32,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Approval {
    authority: String,
    reason: String,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct EnrollmentPermission {
    prefixes: Vec<String>,
    minimum_number: u32,
    approval: Approval,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct NamedBudget {
    maximum: usize,
    contributions: Vec<NamedBudgetContribution>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct NamedBudgetContribution {
    group: String,
    codes: Vec<String>,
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
    minimum_course_credits: u32,
    maximum_courses: Option<usize>,
    #[serde(default)]
    any_course: bool,
    approval: Option<Approval>,
    #[serde(default)]
    excluded_codes: Vec<String>,
    #[serde(default)]
    subset_limits: Vec<NamedSubsetLimit>,
    #[serde(default)]
    alternatives: Vec<Vec<String>>,
    #[serde(default)]
    companions: Vec<Vec<String>>,
    #[serde(default)]
    classified_pools: Vec<ClassifiedPool>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ClassifiedPool {
    codes: Vec<String>,
    tag: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct NamedSubsetLimit {
    #[serde(default)]
    prefixes: Vec<String>,
    #[serde(default)]
    codes: Vec<String>,
    maximum_courses: Option<usize>,
    #[serde(default)]
    minimum_courses: usize,
    #[serde(default)]
    minimum_credits: u32,
    maximum_credits: Option<u32>,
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
    let mut subset_limits = Vec::new();
    let mut alternative_allocations = Vec::new();
    let mut allocation_rules = Vec::new();
    let mut allocation_companions = Vec::new();
    let scaled = |n: u32| n.checked_mul(scale).ok_or("Credit overflow".to_owned());
    for code in &definition.fixed {
        if definition
            .waivable_fixed
            .get(code)
            .is_some_and(|id| p.policy.approved_waivers.contains(id))
        {
            continue;
        }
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
        let mut classified = BTreeSet::new();
        for pool in &group.classified_pools {
            for (i, _) in codes
                .iter()
                .enumerate()
                .filter(|(_, c)| pool.codes.contains(c))
            {
                match p.policy.course_classifications.get(&(i, pool.tag.clone())) {
                    Some(true) => {
                        classified.insert(i);
                    }
                    Some(false) => {}
                    None => {
                        return Err(format!(
                            "Unresolved course classification {} for {} in {program}",
                            pool.tag, p.courses[i].id
                        ));
                    }
                }
            }
        }
        let exact_credits = group.course_credits.map(scaled).transpose()?;
        let minimum_course_credits = scaled(group.minimum_course_credits)?;
        let eligible: Vec<usize> = codes
            .iter()
            .enumerate()
            .filter_map(|(i, code)| {
                let prefix_match = code.split_once('-').is_some_and(|(prefix, number)| {
                    group.prefixes.iter().any(|p| p == prefix)
                        && number
                            .parse::<u32>()
                            .is_ok_and(|n| n >= group.minimum_number && n < 5000)
                });
                ((classified.contains(&i)
                    || group.any_course
                    || group.codes.contains(code)
                    || prefix_match
                    || group
                        .alternatives
                        .iter()
                        .any(|option| option.contains(code)))
                    && !group.excluded_codes.contains(code)
                    && exact_credits.is_none_or(|credits| p.courses[i].credits == credits))
                .then_some(i)
                .filter(|&i| p.courses[i].credits >= minimum_course_credits)
            })
            .collect();
        for limit in &group.subset_limits {
            subset_limits.push(crate::policy::SubsetLimit {
                requirement: p.requirements.len() + requirements.len(),
                courses: eligible
                    .iter()
                    .copied()
                    .filter(|&i| {
                        limit.codes.contains(&codes[i])
                            || codes[i].split_once('-').is_some_and(|(prefix, _)| {
                                limit.prefixes.iter().any(|p| p == prefix)
                            })
                    })
                    .collect(),
                maximum_courses: limit.maximum_courses.unwrap_or(usize::MAX),
                minimum_courses: limit.minimum_courses,
                minimum_credits: scaled(limit.minimum_credits)?,
                maximum_credits: limit.maximum_credits.map(scaled).transpose()?,
            });
        }
        if let Some(approval) = &group.approval {
            for &i in &eligible {
                allocation_rules.push(crate::conditions::AllocationRule {
                    course: i,
                    requirement: p.requirements.len() + requirements.len(),
                    condition: crate::conditions::Condition::Permission {
                        id: format!("{scope}:{}:{}", group.id, p.courses[i].id),
                        authority: approval.authority.clone(),
                        reason: approval.reason.clone(),
                    },
                });
            }
        }
        if !group.alternatives.is_empty() {
            alternative_allocations.push(crate::policy::AlternativeAllocation {
                requirement: p.requirements.len() + requirements.len(),
                alternatives: group
                    .alternatives
                    .iter()
                    .map(|option| {
                        option
                            .iter()
                            .map(|code| {
                                eligible
                                    .iter()
                                    .copied()
                                    .filter(|&i| codes[i] == *code)
                                    .collect()
                            })
                            .collect()
                    })
                    .collect(),
            });
        }
        for companion in &group.companions {
            allocation_companions.push(crate::policy::AllocationCompanion {
                requirement: p.requirements.len() + requirements.len(),
                pools: companion
                    .iter()
                    .map(|code| {
                        eligible
                            .iter()
                            .copied()
                            .filter(|&i| codes[i] == *code)
                            .collect()
                    })
                    .collect(),
            });
        }
        requirements.push(Requirement {
            id: format!("{scope}:{}", group.id),
            scope: scope.clone(),
            eligible,
            minimum_courses: group.minimum_courses,
            minimum_credits: scaled(group.minimum_credits)?,
            minimum_upper_credits: scaled(group.minimum_upper_credits)?,
            maximum_courses: group.maximum_courses.or_else(|| {
                (!group.codes.is_empty()
                    && group.prefixes.is_empty()
                    && group.minimum_courses == 1
                    && group.minimum_credits == 0)
                    .then_some(1)
            }),
        });
    }
    let mut updated = p.clone();
    updated.requirements.extend(requirements);
    if definition.minimum_upper_credits > 0 {
        updated
            .policy
            .program_upper_minima
            .push(crate::policy::ProgramUpperMinimum {
                scope: scope.clone(),
                credits: scaled(definition.minimum_upper_credits)?,
            });
    }
    updated.policy.allocation_rules.extend(allocation_rules);
    updated
        .policy
        .allocation_companions
        .extend(allocation_companions);
    for permission in &definition.enrollment_permissions {
        for (i, code) in codes.iter().enumerate() {
            if code.split_once('-').is_some_and(|(prefix, n)| {
                permission.prefixes.iter().any(|p| p == prefix)
                    && n.parse::<u32>()
                        .is_ok_and(|n| n >= permission.minimum_number)
            }) {
                updated
                    .policy
                    .enrollment_rules
                    .push(crate::conditions::EnrollmentRule {
                        course: i,
                        condition: crate::conditions::Condition::Permission {
                            id: format!("{scope}:enrollment:{}", updated.courses[i].id),
                            authority: permission.approval.authority.clone(),
                            reason: permission.approval.reason.clone(),
                        },
                    });
            }
        }
    }
    updated.policy.subset_limits.extend(subset_limits);
    updated
        .policy
        .alternative_allocations
        .extend(alternative_allocations);
    if definition.requires_other_major || !definition.requires_programs_any.is_empty() {
        updated
            .policy
            .program_dependencies
            .push(crate::policy::ProgramDependency {
                program: program.into(),
                any_of: definition.requires_programs_any.clone(),
                any_other_major: definition.requires_other_major,
            });
    }
    updated.validate()?;
    for budget in &definition.allocation_budgets {
        let mut terms = Vec::new();
        for contribution in &budget.contributions {
            let r = updated
                .requirements
                .iter()
                .position(|r| r.id == format!("{scope}:{}", contribution.group))
                .ok_or("Budget references unknown program requirement")?;
            terms.extend(
                updated.requirements[r]
                    .eligible
                    .iter()
                    .filter(|&&i| contribution.codes.contains(&codes[i]))
                    .map(|&i| (r, i)),
            );
        }
        updated
            .policy
            .allocation_budgets
            .push(crate::policy::AllocationBudget {
                terms,
                maximum: budget.maximum,
            });
    }
    updated.validate()?;
    *p = updated;
    Ok(true)
}
