//! Explicit QA wiring for the reviewed gened builders and source-reviewed metadata.
use super::InputCourse;
use crate::{
    conditions::{Condition, EnrollmentRule, Timing},
    core_requirements::*,
    gened::*,
    policy::AllocationPresence,
    *,
};
use serde_json::{Value, json};

pub fn language_codes() -> &'static [&'static str] {
    &[
        "FREN-1000",
        "FREN-1020",
        "SPAN-1000",
        "SPAN-1020",
        "LATN-1000",
        "LATN-1010",
        "LATN-1020",
        "LATN-1030",
        "GREK-1000",
        "GREK-1010",
        "GREK-1020",
        "GREK-1030",
        "ITAL-1000",
        "ITAL-1020",
    ]
}
fn lab(code: &str) -> Option<bool> {
    super::rules::record(code).and_then(|record| record["natural_world_lab"].as_bool())
}
pub(super) fn append(
    p: &mut Problem,
    codes: &[String],
    inputs: &[InputCourse],
    input: &Value,
    nursing: bool,
) -> Result<Value, String> {
    let mut incoming = vec![];
    for (i, c) in inputs.iter().enumerate().filter(|(_, c)| c.completed) {
        let source = match c.source.as_deref() {
            Some("bc") => continue,
            Some("college") => Source::CollegeEarned,
            Some("ap") => Source::Ap,
            Some("ib") => Source::Ib,
            Some("clep") => Source::Clep,
            Some("placement") => Source::Placement,
            Some("proficiency") => Source::Proficiency,
            None | Some("unknown") => Source::Unresolved,
            _ => return Err(format!("Unknown accepted-credit source for {}", c.code)),
        };
        incoming.push(IncomingCredit {
            award_id: format!("qa:{i}"),
            credits: c.credits,
            source,
        });
    }
    let pathway = transfer_pathway(
        input["transferredFromCollege"].as_bool().unwrap_or(false),
        &incoming,
        1,
    )?;
    if pathway == TransferPathway::Unresolved {
        return Err("Transfer pathway unresolved: classify accepted-credit sources; >=60 college-earned transfer credits qualify, AP/IB/CLEP do not".into());
    }
    let reduced = pathway == TransferPathway::Reduced;
    append_course_components(p, codes, nursing)?;
    let index = |code: &str| codes.iter().position(|c| c == code);
    let condition = |pool: &[&str], timing| -> Condition {
        Condition::AtLeast {
            count: 1,
            children: pool
                .iter()
                .flat_map(|code| {
                    codes
                        .iter()
                        .enumerate()
                        .filter(move |(_, candidate)| {
                            candidate.as_str() == *code
                                || super::rules::prerequisite_equivalent(candidate) == Some(*code)
                        })
                        .map(|(i, _)| Condition::Course {
                            index: i,
                            timing,
                            minimum_grade: None,
                        })
                })
                .collect(),
        }
    };
    // Source-backed same-language progression; alternatives are not interchangeable languages.
    let sequences: [(&str, &[&str]); 6] = [
        ("FREN-1020", &["FREN-1000"]),
        ("SPAN-1020", &["SPAN-1000"]),
        ("LATN-1020", &["LATN-1000", "LATN-1010"]),
        ("LATN-1030", &["LATN-1000", "LATN-1010"]),
        ("GREK-1020", &["GREK-1000"]),
        ("GREK-1030", &["GREK-1000", "GREK-1010"]),
    ];
    for (second, first) in sequences {
        if let Some(i) = index(second) {
            p.policy.enrollment_rules.push(EnrollmentRule {
                course: i,
                condition: condition(first, Timing::Prior),
            });
        }
    }
    for (code, dependency, timing, minimum_grade) in [
        ("CHEM-1210", "CHEM-1201", Timing::Prior, Some("C")),
        ("PHYS-2100", "MATH-1300", Timing::PriorOrSame, None),
        ("PHYS-2110", "PHYS-2100", Timing::Prior, None),
        ("PSYC-4050", "PSYC-2010", Timing::Prior, None),
    ] {
        if let Some(i) = index(code) {
            let rule = index(dependency).map_or_else(
                || Condition::AtLeast {
                    count: 1,
                    children: vec![],
                },
                |index| Condition::Course {
                    index,
                    timing,
                    minimum_grade: minimum_grade.map(str::to_owned),
                },
            );
            p.policy.enrollment_rules.push(EnrollmentRule {
                course: i,
                condition: rule,
            });
        }
    }
    for pair in [
        ["GREK-1000", "GREK-1010"],
        ["GREK-1020", "GREK-1030"],
        ["LATN-1000", "LATN-1010"],
        ["LATN-1020", "LATN-1030"],
    ] {
        if let (Some(a), Some(b)) = (index(pair[0]), index(pair[1]))
            && !p
                .policy
                .credit_exclusions
                .iter()
                .any(|&(left, right)| (left == a && right == b) || (left == b && right == a))
        {
            p.policy.credit_exclusions.push((a, b));
        }
    }
    let language_branch = !reduced || input["perspectiveBranch"] == "language";
    let native: Vec<String> =
        serde_json::from_value(input.get("nativeLanguages").cloned().unwrap_or(json!([])))
            .map_err(|_| "nativeLanguages must be a list of strings")?;
    let international_non_native = input["internationalStudent"].as_bool().unwrap_or(false)
        && native.iter().any(|s| !s.trim().is_empty())
        && !native
            .iter()
            .any(|s| s.trim().eq_ignore_ascii_case("english"));
    let languages: Vec<_> = codes
        .iter()
        .enumerate()
        .filter(|(_, c)| {
            language_codes().contains(&c.as_str())
                || super::rules::record(c).is_some_and(|r| {
                    !r["core_language"].is_null()
                        || (r["core_language_context"] == "international-non-native-english"
                            && international_non_native)
                })
        })
        .map(|(i, c)| LanguageCourse {
            course: i,
            language: c.split_once('-').unwrap().0.into(),
            level: if c.trim_end_matches('P').ends_with("1000") || c.ends_with("1010") {
                LanguageLevel::FirstSemester
            } else {
                LanguageLevel::SecondSemester
            },
        })
        .collect();
    if language_branch {
        append_language(
            p,
            &languages,
            if reduced {
                LanguageLevel::FirstSemester
            } else {
                LanguageLevel::SecondSemester
            },
            &[],
        )?;
    }
    let metadata: Vec<_> = codes
        .iter()
        .map(|code| CourseMetadata {
            code: code.clone(),
            prefix: code.split_once('-').map(|v| v.0).unwrap_or(code).into(),
            has_lab: lab(code),
        })
        .collect();
    let branch = if reduced {
        Pathway::Reduced {
            faith_or_inquiry: if input["faithBranch"] == "inquiry" {
                FaithOrInquiry::PhilosophicalInquiry
            } else {
                FaithOrInquiry::Faith
            },
            perspective_or_language: if language_branch {
                PerspectiveOrLanguage::PlannedFirstSemesterLanguage
            } else {
                PerspectiveOrLanguage::GlobalPerspective
            },
        }
    } else {
        Pathway::Full
    };
    append_foundations_and_skills(p, &metadata, branch, 1, false)?;
    for (i, code) in codes.iter().enumerate() {
        if let Some(values) =
            super::rules::record(code).and_then(|r| r["gened_companion_codes"].as_array())
        {
            let pool: Vec<_> = values.iter().filter_map(Value::as_str).collect();
            if pool.len() != values.len() {
                return Err(format!("Invalid gened companion metadata for {code}"));
            }
            p.policy.enrollment_rules.push(EnrollmentRule {
                course: i,
                condition: condition(&pool, Timing::PriorOrSame),
            });
            for (r, req) in p
                .requirements
                .iter()
                .enumerate()
                .filter(|(_, r)| r.id.starts_with("gened:") && r.eligible.contains(&i))
            {
                let _ = req;
                p.policy.allocation_presence.push(AllocationPresence {
                    requirement: r,
                    course: i,
                    any_of: pool.iter().filter_map(|c| index(c)).collect(),
                });
            }
        }
    }
    // These candidates need unresolved or external context. Keep source evidence and
    // program requirements; do not let gened optimization silently assume eligibility.
    let blocked = ["HONR-2400", "NASC-3100"];
    for req in p
        .requirements
        .iter_mut()
        .filter(|r| r.id.starts_with("gened:"))
    {
        req.eligible
            .retain(|&i| !blocked.contains(&codes[i].as_str()));
    }
    for distribution in &mut p.policy.distributions {
        let eligible = &p.requirements[distribution.requirement].eligible;
        distribution.prefixes.retain(|i, _| eligible.contains(i));
        distribution.labs.retain(|i| eligible.contains(i));
    }
    // Planned Italian requires the Florence program context, not modeled in QA.
    for (i, c) in codes
        .iter()
        .enumerate()
        .filter(|(_, c)| c.starts_with("ITAL-") && language_codes().contains(&c.as_str()))
    {
        let _ = c;
        if !p.courses[i].completed {
            p.courses[i].offered.clear();
        }
    }
    p.validate()?;
    Ok(
        json!({"pathway":if reduced{"reduced"}else{"full"},"collegeEarnedTransferCredits":incoming.iter().filter(|a|a.source==Source::CollegeEarned).map(|a|u64::from(a.credits)).sum::<u64>(),"faithBranch":input["faithBranch"],"perspectiveBranch":input["perspectiveBranch"],"limitations":["Other course prerequisites, native-speaker restrictions, offerings and admission conditions are not fully connected; this remains QA only."]}),
    )
}
