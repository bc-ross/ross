//! Source-backed Foundation/Skills policy construction, not a complete Core audit.
use crate::{
    Problem, Requirement,
    policy::{AllocationLimit, Distribution},
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    CollegeEarned,
    Ap,
    Ib,
    Clep,
    Placement,
    Proficiency,
    Unresolved,
}
#[derive(Clone, Debug)]
pub struct IncomingCredit {
    pub award_id: String,
    pub credits: u32,
    pub source: Source,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TransferPathway {
    Full,
    Reduced,
    Unresolved,
}

pub fn transfer_pathway(
    transferred_from_college: bool,
    incoming: &[IncomingCredit],
    units_per_credit: u32,
) -> Result<TransferPathway, String> {
    if units_per_credit == 0 {
        return Err("Credit scale must be positive".into());
    }
    let mut ids = BTreeSet::new();
    let mut college = 0_u64;
    let mut unknown = 0_u64;
    for award in incoming {
        if award.award_id.is_empty() || !ids.insert(&award.award_id) {
            return Err("Duplicate/empty award identity".into());
        }
        match award.source {
            Source::CollegeEarned => college += u64::from(award.credits),
            Source::Unresolved => unknown += u64::from(award.credits),
            _ => {}
        }
    }
    if !transferred_from_college {
        return Ok(TransferPathway::Full);
    }
    let threshold = 60 * u64::from(units_per_credit);
    Ok(if college >= threshold {
        TransferPathway::Reduced
    } else if college + unknown >= threshold {
        TransferPathway::Unresolved
    } else {
        TransferPathway::Full
    })
}

#[derive(Clone, Debug)]
pub struct CourseMetadata {
    pub code: String,
    pub prefix: String,
    /// Lab eligibility must be individually reviewed; NULL does not mean false.
    pub has_lab: Option<bool>,
}
#[derive(Clone, Copy, Debug)]
pub enum FaithOrInquiry {
    Faith,
    PhilosophicalInquiry,
}
#[derive(Clone, Copy, Debug)]
pub enum PerspectiveOrLanguage {
    GlobalPerspective,
    ApprovedFirstSemesterLanguage,
    /// A matching core:language course requirement is attached separately.
    PlannedFirstSemesterLanguage,
}
#[derive(Clone, Copy, Debug)]
pub enum Pathway {
    Full,
    /// Explicit alternative branch. An orchestrator must compare valid branches.
    Reduced {
        faith_or_inquiry: FaithOrInquiry,
        perspective_or_language: PerspectiveOrLanguage,
    },
}

/// Appends Foundation/Skills requirements only. Core and course-specific gened
/// conditions must be supplied separately; absence of them is not a complete audit.
pub fn append_foundations_and_skills(
    p: &mut Problem,
    metadata: &[CourseMetadata],
    pathway: Pathway,
    units_per_credit: u32,
    approved_first_semester_language: bool,
) -> Result<(), String> {
    p.validate()?;
    if units_per_credit == 0 || metadata.len() != p.courses.len() {
        return Err("Invalid scale or metadata length".into());
    }
    if metadata
        .iter()
        .any(|m| m.code.is_empty() || m.prefix.is_empty())
    {
        return Err("Missing course code/prefix metadata".into());
    }
    if p.requirements.iter().any(|r| r.id.starts_with("gened:")) {
        return Err("Geneds already attached".into());
    }
    let full = matches!(pathway, Pathway::Full);
    let mut foundations = if full {
        vec![
            ("AE", 6),
            ("F", 6),
            ("HI", 6),
            ("MR", 3),
            ("PI", 6),
            ("PC", 3),
            ("NW", 7),
        ]
    } else {
        vec![("AE", 3), ("HI", 3), ("MR", 3), ("PC", 3), ("NW", 3)]
    };
    let mut skills = if full {
        vec![
            ("GP", 1),
            ("OC", 1),
            ("SM", 1),
            ("VC", 1),
            ("WP", 1),
            ("WC", 2),
        ]
    } else {
        vec![]
    };
    if let Pathway::Reduced {
        faith_or_inquiry,
        perspective_or_language,
    } = pathway
    {
        foundations.push((
            match faith_or_inquiry {
                FaithOrInquiry::Faith => "F",
                FaithOrInquiry::PhilosophicalInquiry => "PI",
            },
            3,
        ));
        match perspective_or_language {
            PerspectiveOrLanguage::GlobalPerspective => skills.push(("GP", 1)),
            PerspectiveOrLanguage::ApprovedFirstSemesterLanguage
                if !approved_first_semester_language =>
            {
                return Err(
                    "Reduced language branch requires approved proficiency evidence".into(),
                );
            }
            PerspectiveOrLanguage::PlannedFirstSemesterLanguage
                if !p.requirements.iter().any(|r| r.id == "core:language") =>
            {
                return Err(
                    "Planned language alternative requires an attached language requirement".into(),
                );
            }
            _ => {}
        }
    }
    // Transactional: do not leave partial requirements behind on a review error.
    let mut updated = p.clone();
    let mut foundation_indices = vec![];
    let mut skill_indices = vec![];
    for (category, credit_minimum, course_minimum, foundation) in foundations
        .iter()
        .map(|&(c, v)| (c, v, 1, true))
        .chain(skills.iter().map(|&(c, n)| (c, 0, n, false)))
    {
        let pool = crate::gened_pools::pool(category).ok_or("Unknown gened category")?;
        let eligible: Vec<_> = metadata
            .iter()
            .enumerate()
            .filter_map(|(i, m)| pool.contains(&m.code.as_str()).then_some(i))
            .collect();
        if category == "WC" {
            let mut seen = BTreeSet::new();
            if eligible.iter().any(|&i| !seen.insert(&metadata[i].code)) {
                return Err(
                    "Repeated same-code WC fulfillment is an unresolved policy question".into(),
                );
            }
        }
        let r = updated.requirements.len();
        updated.requirements.push(Requirement {
            id: format!("gened:{category}"),
            scope: format!("gened:{category}"),
            eligible: eligible.clone(),
            minimum_courses: course_minimum,
            minimum_credits: units_per_credit
                .checked_mul(credit_minimum)
                .ok_or("Credit scale overflow")?,
            minimum_upper_credits: 0,
            maximum_courses: if !full && category == "NW" {
                Some(1)
            } else {
                None
            },
        });
        if foundation {
            foundation_indices.push(r);
        } else {
            skill_indices.push(r);
        }
        if category == "NW" && full {
            if eligible.iter().any(|&i| metadata[i].has_lab.is_none()) {
                return Err("Natural World lab classification is unreviewed".into());
            }
            updated.policy.distributions.push(Distribution {
                requirement: r,
                prefixes: eligible
                    .iter()
                    .map(|&i| (i, metadata[i].prefix.clone()))
                    .collect::<BTreeMap<_, _>>(),
                minimum_prefixes: 2,
                labs: eligible
                    .iter()
                    .copied()
                    .filter(|&i| metadata[i].has_lab == Some(true))
                    .collect(),
                minimum_labs: 1,
            });
        }
    }
    updated.policy.allocation_limits.push(AllocationLimit {
        id: "gened:one-foundation".into(),
        requirements: foundation_indices,
        maximum_per_instance: 1,
    });
    updated.policy.allocation_limits.push(AllocationLimit {
        id: "gened:three-skills-perspectives".into(),
        requirements: skill_indices,
        maximum_per_instance: 3,
    });
    crate::core_requirements::install_core_foundation_exclusions(&mut updated)?;
    updated.validate()?;
    *p = updated;
    Ok(())
}
