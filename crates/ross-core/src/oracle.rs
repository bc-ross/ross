//! Exhaustive search restricted to tiny fixtures. No timeout means complete proof.
use crate::{Placement, Plan, Problem, audit};

#[derive(Clone, Debug)]
pub struct Solution {
    pub plan: Plan,
    pub additional_credits: u64,
    pub academic_peak: u64,
    pub academic_deviation: u64,
}

fn objective(problem: &Problem, plan: &Plan) -> (u64, u64, u64) {
    let mut credits = 0;
    let mut loads = vec![0_u64; problem.academic_maxima.len()];
    for (c, p) in problem.courses.iter().zip(&plan.placements) {
        if let Placement::Term(t) = p {
            credits += u64::from(c.credits);
            if !c.exempt {
                loads[*t] += u64::from(c.credits);
            }
        }
    }
    let sum: u64 = loads.iter().sum();
    let deviation = loads
        .iter()
        .map(|l| (l * loads.len() as u64).abs_diff(sum))
        .sum();
    (credits, *loads.iter().max().unwrap_or(&0), deviation)
}

/// Returns a proved optimum or proved infeasibility only within this small model.
/// Peak then absolute deviation is an experimental balancing metric, not policy.
pub fn solve(problem: &Problem, excluded: &[usize]) -> Result<Option<Solution>, String> {
    problem.validate()?;
    crate::policy::validate_program_dependencies(problem)?;
    crate::conditions::preflight(problem, excluded)?;
    if problem.courses.len() > 8
        || problem.requirements.len() > 8
        || problem.academic_maxima.len() > 4
    {
        return Err("Oracle limit: at most 8 instances, 8 requirements, 4 terms".into());
    }
    if excluded
        .iter()
        .any(|&i| i >= problem.courses.len() || problem.courses[i].completed)
    {
        return Err("Cannot exclude missing or completed instance".into());
    }
    let mut plan = Plan {
        placements: vec![Placement::Omitted; problem.courses.len()],
        allocations: vec![vec![]; problem.requirements.len()],
    };
    let mut best = None;
    place(problem, excluded, 0, &mut plan, &mut best);
    Ok(best)
}

fn place(
    problem: &Problem,
    excluded: &[usize],
    i: usize,
    plan: &mut Plan,
    best: &mut Option<Solution>,
) {
    if i == problem.courses.len() {
        allocate(problem, 0, plan, best);
        return;
    }
    let c = &problem.courses[i];
    if c.completed {
        plan.placements[i] = Placement::Completed;
        place(problem, excluded, i + 1, plan, best);
    } else {
        plan.placements[i] = Placement::Omitted;
        place(problem, excluded, i + 1, plan, best);
        if !excluded.contains(&i) {
            for &t in &c.offered {
                plan.placements[i] = Placement::Term(t);
                place(problem, excluded, i + 1, plan, best);
            }
        }
    }
}

fn allocate(problem: &Problem, r: usize, plan: &mut Plan, best: &mut Option<Solution>) {
    if r == problem.requirements.len() {
        if audit(problem, plan).is_err() {
            return;
        }
        let value = objective(problem, plan);
        if best
            .as_ref()
            .is_none_or(|b| value < (b.additional_credits, b.academic_peak, b.academic_deviation))
        {
            *best = Some(Solution {
                plan: plan.clone(),
                additional_credits: value.0,
                academic_peak: value.1,
                academic_deviation: value.2,
            });
        }
        return;
    }
    let req = &problem.requirements[r];
    let candidates: Vec<_> = req
        .eligible
        .iter()
        .copied()
        .filter(|&i| {
            plan.placements[i] != Placement::Omitted
                && !(0..r).any(|prev| {
                    problem.requirements[prev].scope == req.scope
                        && plan.allocations[prev].contains(&i)
                })
        })
        .collect();
    for mask in 0..(1_usize << candidates.len()) {
        let selected: Vec<_> = candidates
            .iter()
            .enumerate()
            .filter_map(|(j, &i)| (mask & (1 << j) != 0).then_some(i))
            .collect();
        let credits: u64 = selected
            .iter()
            .map(|&i| u64::from(problem.courses[i].credits))
            .sum();
        let upper: u64 = selected
            .iter()
            .filter(|&&i| problem.courses[i].upper)
            .map(|&i| u64::from(problem.courses[i].credits))
            .sum();
        if selected.len() < req.minimum_courses
            || req.maximum_courses.is_some_and(|m| selected.len() > m)
            || credits < u64::from(req.minimum_credits)
            || upper < u64::from(req.minimum_upper_credits)
        {
            continue;
        }
        plan.allocations[r] = selected;
        allocate(problem, r + 1, plan, best);
    }
    plan.allocations[r].clear();
}
