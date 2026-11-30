//! Explicit allocation policies supplement the initial program-scope constraints.
use crate::{Plan, Problem};
use std::collections::{BTreeMap, BTreeSet};

/// Using a course for a requirement requires at least one credited companion.
#[derive(Clone, Debug)]
pub struct AllocationPresence {
    pub requirement: usize,
    pub course: usize,
    pub any_of: Vec<usize>,
}

#[derive(Clone, Debug)]
pub struct Policy {
    pub allocation_presence: Vec<AllocationPresence>,
    pub approved_waivers: BTreeSet<String>,
    pub program_upper_minima: Vec<ProgramUpperMinimum>,
    /// Explicit reviewed enrollment classification; absence is unknown, not false.
    pub course_classifications: BTreeMap<(usize, String), bool>,
    pub allocation_companions: Vec<AllocationCompanion>,
    pub program_dependencies: Vec<ProgramDependency>,
    pub allocation_budgets: Vec<AllocationBudget>,
    pub alternative_allocations: Vec<AlternativeAllocation>,
    pub subset_limits: Vec<SubsetLimit>,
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
            allocation_presence: vec![],
            approved_waivers: BTreeSet::new(),
            program_upper_minima: vec![],
            course_classifications: BTreeMap::new(),
            allocation_companions: vec![],
            program_dependencies: vec![],
            allocation_budgets: vec![],
            alternative_allocations: vec![],
            subset_limits: vec![],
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

/// Limit allocations from a reviewed subset, without forbidding enrollment or
/// use of those courses in a different program.
#[derive(Clone, Debug)]
pub struct SubsetLimit {
    pub requirement: usize,
    pub courses: BTreeSet<usize>,
    pub maximum_courses: usize,
    pub minimum_courses: usize,
    pub minimum_credits: u32,
    pub maximum_credits: Option<u32>,
}

/// One complete alternative; each alternative contains one candidate pool per
/// required course code. This preserves lecture-plus-lab bundles without
/// inventing synthetic credited courses.
#[derive(Clone, Debug)]
pub struct AlternativeAllocation {
    pub requirement: usize,
    pub alternatives: Vec<Vec<Vec<usize>>>,
}

#[derive(Clone, Debug)]
pub struct AllocationBudget {
    /// (requirement, course) allocations counted toward this shared cap.
    pub terms: Vec<(usize, usize)>,
    pub maximum: usize,
}

#[derive(Clone, Debug)]
pub struct ProgramDependency {
    pub program: String,
    pub any_of: Vec<String>,
    pub any_other_major: bool,
}

#[derive(Clone, Debug)]
pub struct AllocationCompanion {
    pub requirement: usize,
    /// Course-code pools that must be allocated in equal numbers, including zero.
    pub pools: Vec<Vec<usize>>,
}

#[derive(Clone, Debug)]
pub struct ProgramUpperMinimum {
    pub scope: String,
    pub credits: u32,
}

/// Final selected-program validation is separate from appending programs, so
/// either declaration order is supported. Missing declarations are input errors.
pub fn validate_program_dependencies(p: &Problem) -> Result<(), String> {
    let scopes: BTreeSet<_> = p.requirements.iter().map(|r| r.scope.as_str()).collect();
    for dependency in &p.policy.program_dependencies {
        let satisfied = dependency
            .any_of
            .iter()
            .any(|id| scopes.contains(format!("program:{id}").as_str()))
            || (dependency.any_other_major
                && scopes.iter().any(|scope| {
                    let Some(id) = scope.strip_prefix("program:") else {
                        return false;
                    };
                    id != dependency.program
                        && !id.ends_with("-minor")
                        && (id.contains("-ba") || id.contains("-bs") || id.contains("-bme"))
                }));
        if !satisfied {
            return Err(format!(
                "Program {} requires a companion major/minor declaration",
                dependency.program
            ));
        }
    }
    Ok(())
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
        for rule in &self.allocation_presence {
            if rule.requirement >= p.requirements.len()
                || !p.requirements[rule.requirement]
                    .eligible
                    .contains(&rule.course)
                || rule
                    .any_of
                    .iter()
                    .any(|&i| i >= p.courses.len() || i == rule.course)
            {
                return Err("Invalid allocation presence condition".into());
            }
        }
        if self.approved_waivers.iter().any(|id| id.is_empty())
            || self
                .program_upper_minima
                .iter()
                .any(|m| !p.requirements.iter().any(|r| r.scope == m.scope))
        {
            return Err("Invalid program upper minimum or waiver evidence".into());
        }
        if self
            .course_classifications
            .keys()
            .any(|(i, tag)| *i >= p.courses.len() || tag.is_empty())
        {
            return Err("Invalid course classification".into());
        }
        for companion in &self.allocation_companions {
            let mut seen = BTreeSet::new();
            if companion.requirement >= p.requirements.len()
                || companion.pools.len() < 2
                || companion.pools.iter().flatten().any(|i| {
                    !p.requirements[companion.requirement].eligible.contains(i) || !seen.insert(*i)
                })
            {
                return Err("Invalid allocation companion".into());
            }
        }
        for dependency in &self.program_dependencies {
            if !p
                .requirements
                .iter()
                .any(|r| r.scope == format!("program:{}", dependency.program))
                || (!dependency.any_other_major && dependency.any_of.is_empty())
                || dependency.any_of.contains(&dependency.program)
            {
                return Err("Invalid program-dependency declaration".into());
            }
        }
        for budget in &self.allocation_budgets {
            let mut seen = BTreeSet::new();
            if budget.terms.iter().any(|&(r, i)| {
                r >= p.requirements.len()
                    || !p.requirements[r].eligible.contains(&i)
                    || !seen.insert((r, i))
            }) {
                return Err("Invalid allocation budget".into());
            }
        }
        let mut choice_requirements = BTreeSet::new();
        for choice in &self.alternative_allocations {
            if choice.requirement >= p.requirements.len()
                || choice.alternatives.is_empty()
                || !choice_requirements.insert(choice.requirement)
            {
                return Err("Invalid alternative-allocation requirement".into());
            }
            for option in &choice.alternatives {
                let mut seen = BTreeSet::new();
                if option.is_empty()
                    || option.iter().flatten().any(|i| {
                        !p.requirements[choice.requirement].eligible.contains(i) || !seen.insert(*i)
                    })
                {
                    return Err("Invalid alternative-allocation course pool".into());
                }
            }
        }
        for limit in &self.subset_limits {
            if limit.requirement >= p.requirements.len()
                || limit.minimum_courses > limit.maximum_courses
                || limit
                    .maximum_credits
                    .is_some_and(|max| max < limit.minimum_credits)
                || limit
                    .courses
                    .iter()
                    .any(|i| !p.requirements[limit.requirement].eligible.contains(i))
            {
                return Err("Invalid subset-limit reference".into());
            }
        }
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
    for rule in &p.policy.allocation_presence {
        if plan.allocations[rule.requirement].contains(&rule.course)
            && !rule
                .any_of
                .iter()
                .any(|&i| plan.placements[i] != crate::Placement::Omitted)
        {
            return Err("Allocated course lacks its required completion companion".into());
        }
    }
    validate_program_dependencies(p)?;
    for minimum in &p.policy.program_upper_minima {
        let courses: BTreeSet<_> = p
            .requirements
            .iter()
            .enumerate()
            .filter(|(_, r)| r.scope == minimum.scope)
            .flat_map(|(r, _)| plan.allocations[r].iter().copied())
            .collect();
        let credits: u64 = courses
            .iter()
            .filter(|&&i| p.courses[i].upper)
            .map(|&i| u64::from(p.courses[i].credits))
            .sum();
        if credits < u64::from(minimum.credits) {
            return Err(format!(
                "Program upper-credit minimum unmet: {}",
                minimum.scope
            ));
        }
    }
    for companion in &p.policy.allocation_companions {
        let selected = &plan.allocations[companion.requirement];
        let first = selected
            .iter()
            .filter(|i| companion.pools[0].contains(i))
            .count();
        if companion
            .pools
            .iter()
            .skip(1)
            .any(|pool| selected.iter().filter(|i| pool.contains(i)).count() != first)
        {
            return Err("Incomplete elective lecture/lab companion bundle".into());
        }
    }
    for budget in &p.policy.allocation_budgets {
        if budget
            .terms
            .iter()
            .filter(|&&(r, i)| plan.allocations[r].contains(&i))
            .count()
            > budget.maximum
        {
            return Err("Shared allocation budget exceeded".into());
        }
    }
    for choice in &p.policy.alternative_allocations {
        let selected = &plan.allocations[choice.requirement];
        if !choice.alternatives.iter().any(|option| {
            selected.len() == option.len()
                && option
                    .iter()
                    .all(|pool| selected.iter().filter(|i| pool.contains(i)).count() == 1)
        }) {
            return Err(format!(
                "No complete allocation alternative: {}",
                p.requirements[choice.requirement].id
            ));
        }
    }
    for limit in &p.policy.subset_limits {
        let count = plan.allocations[limit.requirement]
            .iter()
            .filter(|i| limit.courses.contains(i))
            .count();
        let credits: u64 = plan.allocations[limit.requirement]
            .iter()
            .filter(|i| limit.courses.contains(i))
            .map(|&i| u64::from(p.courses[i].credits))
            .sum();
        if count > limit.maximum_courses
            || count < limit.minimum_courses
            || credits < u64::from(limit.minimum_credits)
            || limit
                .maximum_credits
                .is_some_and(|max| credits > u64::from(max))
        {
            return Err(format!(
                "Allocation subset limit exceeded: {}",
                p.requirements[limit.requirement].id
            ));
        }
    }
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
