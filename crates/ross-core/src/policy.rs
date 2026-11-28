//! Explicit allocation policies supplement the initial program-scope constraints.
use crate::{Plan, Problem};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub struct Policy {
    pub allocation_limits: Vec<AllocationLimit>,
    pub distributions: Vec<Distribution>,
    /// Credited course instances that cannot both be present.
    pub credit_exclusions: Vec<(usize, usize)>,
    pub enrollment_rules: Vec<crate::conditions::EnrollmentRule>,
    pub allocation_rules: Vec<crate::conditions::AllocationRule>,
    pub facts: BTreeMap<String, Vec<bool>>,
    pub completed_terms: BTreeMap<usize, i64>,
    pub allow_assumed_permission: bool,
    pub granted_permissions: BTreeSet<String>,
}
impl Default for Policy {
    fn default() -> Self {
        Self {
            allocation_limits: vec![],
            distributions: vec![],
            credit_exclusions: vec![],
            enrollment_rules: vec![],
            allocation_rules: vec![],
            facts: BTreeMap::new(),
            completed_terms: BTreeMap::new(),
            allow_assumed_permission: true,
            granted_permissions: BTreeSet::new(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct AllocationLimit {
    pub id: String,
    pub requirements: Vec<usize>,
    pub maximum_per_instance: usize,
}

#[derive(Clone, Debug)]
pub struct Distribution {
    pub requirement: usize,
    /// Explicit reviewed discipline values; no inference from arbitrary IDs.
    pub prefixes: BTreeMap<usize, String>,
    pub minimum_prefixes: usize,
    /// Integrated labs or separately enrolled labs, reviewed individually.
    pub labs: BTreeSet<usize>,
    pub minimum_labs: usize,
}

impl Policy {
    pub fn validate(&self, p: &Problem) -> Result<(), String> {
        let mut exclusions = BTreeSet::new();
        for &(a, b) in &self.credit_exclusions {
            if a == b
                || a >= p.courses.len()
                || b >= p.courses.len()
                || !exclusions.insert((a.min(b), a.max(b)))
            {
                return Err("Invalid/duplicate course credit exclusion".into());
            }
        }
        for r in &self.enrollment_rules {
            if r.course >= p.courses.len() {
                return Err("Unknown enrollment-rule course".into());
            }
            crate::conditions::validate(&r.condition, p.courses.len())?;
        }
        for r in &self.allocation_rules {
            if r.course >= p.courses.len()
                || r.requirement >= p.requirements.len()
                || !p.requirements[r.requirement].eligible.contains(&r.course)
            {
                return Err("Invalid allocation-condition reference".into());
            }
            crate::conditions::validate(&r.condition, p.courses.len())?;
        }
        if self
            .facts
            .values()
            .any(|values| values.len() != p.academic_maxima.len())
            || self
                .completed_terms
                .iter()
                .any(|(&i, &t)| i >= p.courses.len() || !p.courses[i].completed || t >= 0)
        {
            return Err("Invalid contextual fact horizon or completed term".into());
        }
        let mut ids = BTreeSet::new();
        for limit in &self.allocation_limits {
            let mut requirements = BTreeSet::new();
            if limit.id.is_empty()
                || !ids.insert(&limit.id)
                || limit
                    .requirements
                    .iter()
                    .any(|r| *r >= p.requirements.len() || !requirements.insert(r))
            {
                return Err("Invalid allocation-limit identity or requirement reference".into());
            }
        }
        let mut distributed = BTreeSet::new();
        for d in &self.distributions {
            if d.requirement >= p.requirements.len() || !distributed.insert(d.requirement) {
                return Err("Invalid or duplicate distribution requirement".into());
            }
            let pool = &p.requirements[d.requirement].eligible;
            if d.prefixes
                .iter()
                .any(|(i, prefix)| !pool.contains(i) || prefix.is_empty())
                || d.labs.iter().any(|i| !pool.contains(i))
                || (d.minimum_prefixes > 0 && pool.iter().any(|i| !d.prefixes.contains_key(i)))
            {
                return Err("Distribution metadata is missing or outside its eligible pool".into());
            }
        }
        Ok(())
    }
}

pub fn audit(p: &Problem, plan: &Plan) -> Result<(), String> {
    for &(a, b) in &p.policy.credit_exclusions {
        if plan.placements[a] != crate::Placement::Omitted
            && plan.placements[b] != crate::Placement::Omitted
        {
            return Err(format!(
                "Cannot receive credit for both {} and {}",
                p.courses[a].id, p.courses[b].id
            ));
        }
    }
    crate::conditions::audit(p, plan)?;
    for limit in &p.policy.allocation_limits {
        for i in 0..p.courses.len() {
            let used = limit
                .requirements
                .iter()
                .filter(|&&r| plan.allocations[r].contains(&i))
                .count();
            if used > limit.maximum_per_instance {
                return Err(format!("Allocation limit exceeded: {}", limit.id));
            }
        }
    }
    for d in &p.policy.distributions {
        let selected = &plan.allocations[d.requirement];
        let prefixes: BTreeSet<_> = selected.iter().filter_map(|i| d.prefixes.get(i)).collect();
        let labs = selected.iter().filter(|i| d.labs.contains(i)).count();
        if prefixes.len() < d.minimum_prefixes || labs < d.minimum_labs {
            return Err(format!(
                "Distribution unmet: {}",
                p.requirements[d.requirement].id
            ));
        }
    }
    Ok(())
}
