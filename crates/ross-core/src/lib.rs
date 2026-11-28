//! Small rebuild kernel, MIP compiler, and exhaustive correctness oracle.
//! This is not a complete catalog engine or a production optimizer.
pub mod catalog;
pub mod conditions;
pub mod core_requirements;
pub mod gened;
pub mod gened_pools;
pub mod mip;
pub mod oracle;
pub mod policy;
mod program_slices;
pub mod programs;
pub mod qa;

/// Exact integer credit units. The caller supplies one validated common scale.
pub type Credits = u32;

#[derive(Clone, Debug)]
pub struct Course {
    pub id: String,
    pub credits: Credits,
    pub upper: bool,
    pub exempt: bool,
    pub completed: bool,
    /// Explicitly reviewed eligible future term indices.
    pub offered: Vec<usize>,
    /// Conjunction of prior-only course prerequisites, by index.
    pub prerequisites: Vec<usize>,
    /// Conjunction of prior-or-same-term corequisites, by index.
    pub corequisites: Vec<usize>,
}

#[derive(Clone, Debug)]
pub struct Requirement {
    pub id: String,
    /// Allocation scopes are program identities in this initial slice.
    pub scope: String,
    pub eligible: Vec<usize>,
    pub minimum_courses: usize,
    pub minimum_credits: Credits,
    pub minimum_upper_credits: Credits,
    pub maximum_courses: Option<usize>,
}

#[derive(Clone, Debug)]
pub struct Problem {
    pub courses: Vec<Course>,
    pub requirements: Vec<Requirement>,
    pub academic_maxima: Vec<Credits>,
    pub policy: policy::Policy,
}

impl Problem {
    pub fn validate(&self) -> Result<(), String> {
        self.policy.validate(self)?;
        if self.academic_maxima.is_empty() {
            return Err("At least one future term is required in this slice".into());
        }
        let mut course_ids = std::collections::HashSet::new();
        for (i, c) in self.courses.iter().enumerate() {
            if c.id.is_empty() || !course_ids.insert(&c.id) {
                return Err("Empty or duplicate course identity".into());
            }
            if c.offered.iter().any(|&t| t >= self.academic_maxima.len()) {
                return Err(format!("Invalid offering term for {}", c.id));
            }
            if c.prerequisites
                .iter()
                .chain(&c.corequisites)
                .any(|&p| p >= self.courses.len() || p == i)
            {
                return Err(format!("Invalid dependency for {}", c.id));
            }
        }
        let mut ids = std::collections::HashSet::new();
        for r in &self.requirements {
            if r.id.is_empty() || r.scope.is_empty() || !ids.insert(&r.id) {
                return Err("Empty or duplicate requirement identity/scope".into());
            }
            let mut pool = std::collections::HashSet::new();
            if r.eligible
                .iter()
                .any(|&i| i >= self.courses.len() || !pool.insert(i))
            {
                return Err(format!("Invalid/duplicate pool entry for {}", r.id));
            }
            if r.maximum_courses.is_some_and(|m| m < r.minimum_courses) {
                return Err(format!("Contradictory course count for {}", r.id));
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Placement {
    Omitted,
    Completed,
    Term(usize),
}

#[derive(Clone, Debug)]
pub struct Plan {
    pub placements: Vec<Placement>,
    /// Course indices allocated to each requirement, in requirement order.
    pub allocations: Vec<Vec<usize>>,
}

/// Independently check a supplied witness; do not trust solver output alone.
pub fn audit(problem: &Problem, plan: &Plan) -> Result<(), String> {
    problem.validate()?;
    if plan.placements.len() != problem.courses.len()
        || plan.allocations.len() != problem.requirements.len()
    {
        return Err("Witness shape mismatch".into());
    }
    let mut loads = vec![0_u64; problem.academic_maxima.len()];
    for (i, c) in problem.courses.iter().enumerate() {
        let placement = &plan.placements[i];
        if c.completed != (*placement == Placement::Completed) {
            return Err(format!("Completed history changed: {}", c.id));
        }
        if let Placement::Term(t) = placement {
            if !c.offered.contains(t) || *t >= loads.len() {
                return Err(format!("Invalid offering: {}", c.id));
            }
            if !c.exempt {
                loads[*t] += u64::from(c.credits);
            }
            for (&p, same_allowed) in c
                .prerequisites
                .iter()
                .map(|p| (p, false))
                .chain(c.corequisites.iter().map(|p| (p, true)))
            {
                let valid = match plan.placements[p] {
                    Placement::Completed => true,
                    Placement::Term(pt) => pt < *t || (same_allowed && pt == *t),
                    Placement::Omitted => false,
                };
                if !valid {
                    return Err(format!("Unsatisfied dependency: {}", c.id));
                }
            }
        }
    }
    if loads
        .iter()
        .zip(&problem.academic_maxima)
        .any(|(l, m)| *l > u64::from(*m))
    {
        return Err("Academic maximum exceeded".into());
    }
    let mut used = std::collections::HashSet::new();
    for (r, allocation) in problem.requirements.iter().zip(&plan.allocations) {
        let mut credits = 0_u64;
        let mut upper = 0_u64;
        for &i in allocation {
            if !r.eligible.contains(&i)
                || i >= problem.courses.len()
                || plan.placements[i] == Placement::Omitted
            {
                return Err(format!("Ineligible allocation: {}", r.id));
            }
            if !used.insert((&r.scope, i)) {
                return Err(format!("Course reused within program: {}", r.id));
            }
            credits += u64::from(problem.courses[i].credits);
            if problem.courses[i].upper {
                upper += u64::from(problem.courses[i].credits);
            }
        }
        if allocation.len() < r.minimum_courses
            || r.maximum_courses.is_some_and(|m| allocation.len() > m)
            || credits < u64::from(r.minimum_credits)
            || upper < u64::from(r.minimum_upper_credits)
        {
            return Err(format!("Unmet requirement: {}", r.id));
        }
    }
    policy::audit(problem, plan)?;
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CreditWarnings {
    pub total_shortfall: u64,
    pub upper_shortfall: u64,
    pub below_full_time_terms: Vec<usize>,
}

/// Thresholds are audit inputs, not filler-generating constraints.
pub fn credit_warnings(
    problem: &Problem,
    plan: &Plan,
    total: Credits,
    upper: Credits,
    full_time: Credits,
) -> Result<CreditWarnings, String> {
    audit(problem, plan)?;
    let mut earned = 0_u64;
    let mut earned_upper = 0_u64;
    let mut loads = vec![0_u64; problem.academic_maxima.len()];
    for (c, p) in problem.courses.iter().zip(&plan.placements) {
        if *p == Placement::Omitted {
            continue;
        }
        earned += u64::from(c.credits);
        if c.upper {
            earned_upper += u64::from(c.credits);
        }
        if let Placement::Term(t) = p {
            loads[*t] += u64::from(c.credits);
        }
    }
    Ok(CreditWarnings {
        total_shortfall: u64::from(total).saturating_sub(earned),
        upper_shortfall: u64::from(upper).saturating_sub(earned_upper),
        below_full_time_terms: loads
            .iter()
            .enumerate()
            .filter_map(|(t, l)| (*l < u64::from(full_time)).then_some(t))
            .collect(),
    })
}
