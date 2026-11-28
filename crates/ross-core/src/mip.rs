//! LP-format MIP compiler for the same restricted model as the reference oracle.
//! No native solver dependency; generated LP can be solved by HiGHS WASM.
use crate::{Placement, Plan, Problem, audit};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug)]
pub enum Objective {
    Credits,
    Peak,
    Deviation,
}

#[derive(Default)]
struct Expression(BTreeMap<String, i64>);
impl Expression {
    fn add(&mut self, name: String, value: i64) {
        *self.0.entry(name).or_default() += value;
    }
    fn text(&self) -> String {
        let terms: Vec<_> = self
            .0
            .iter()
            .filter(|(_, v)| **v != 0)
            .map(|(n, v)| format!("{} {} {n}", if *v < 0 { "-" } else { "+" }, v.abs()))
            .collect();
        if terms.is_empty() {
            "+ 0 anchor".into()
        } else {
            terms.join(" ")
        }
    }
}
fn x(i: usize, t: usize) -> String {
    format!("x_{i}_{t}")
}
fn a(r: usize, i: usize) -> String {
    format!("a_{r}_{i}")
}

fn compile_condition(
    c: &crate::conditions::Residual,
    rows: &mut Vec<String>,
    binary: &mut Vec<String>,
    cache: &mut BTreeMap<crate::conditions::Residual, String>,
) -> String {
    use crate::conditions::Residual;
    if let Some(name) = cache.get(c) {
        return name.clone();
    }
    let name = format!("condition_{}", binary.len());
    binary.push(name.clone());
    match c {
        Residual::CreditSum {
            minimum,
            maximum,
            terms,
        } => {
            let mut lower = Expression::default();
            let mut upper = Expression::default();
            for (i, prior, credits) in terms {
                for &t in prior {
                    lower.add(x(*i, t), i64::from(*credits));
                    upper.add(x(*i, t), i64::from(*credits));
                }
            }
            lower.add(name.clone(), -(*minimum as i64));
            upper.add(name.clone(), -((maximum - minimum + 1) as i64));
            rows.push(format!("{} >= 0", lower.text()));
            rows.push(format!("{} <= {}", upper.text(), minimum - 1));
        }
        Residual::Not(child) => {
            let child = compile_condition(child, rows, binary, cache);
            rows.push(format!("{name} + {child} = 1"));
        }
        Residual::AtLeast { count, children } => {
            let names: Vec<_> = children
                .iter()
                .map(|c| compile_condition(c, rows, binary, cache))
                .collect();
            let mut lower = Expression::default();
            let mut upper = Expression::default();
            for n in &names {
                lower.add(n.clone(), 1);
                upper.add(n.clone(), 1);
            }
            lower.add(name.clone(), -(*count as i64));
            upper.add(name.clone(), -(names.len() as i64 - *count as i64 + 1));
            rows.push(format!("{} >= 0", lower.text()));
            rows.push(format!("{} <= {}", upper.text(), *count as i64 - 1));
        }
        Residual::Constant(value) => rows.push(format!("{name} = {}", usize::from(*value))),
        Residual::Window(i, terms) => {
            let mut expr = Expression::default();
            expr.add(name.clone(), 1);
            for &t in terms {
                expr.add(x(*i, t), -1);
            }
            rows.push(format!("{} = 0", expr.text()));
        }
        Residual::All(children) | Residual::Any(children) => {
            let all = matches!(c, Residual::All(_));
            let names: Vec<_> = children
                .iter()
                .map(|c| compile_condition(c, rows, binary, cache))
                .collect();
            let mut sum = Expression::default();
            sum.add(name.clone(), 1);
            for n in &names {
                sum.add(n.clone(), -1);
                rows.push(format!("{name} - {n} {} 0", if all { "<=" } else { ">=" }));
            }
            rows.push(format!(
                "{} {} {}",
                sum.text(),
                if all { ">=" } else { "<=" },
                if all { 1 - names.len() as i64 } else { 0 }
            ));
        }
    }
    cache.insert(c.clone(), name.clone());
    name
}

/// Fixed objective values establish lexicographic stages; never use big weights.
pub fn compile(
    problem: &Problem,
    excluded: &[usize],
    objective: Objective,
    fixed_credits: Option<u64>,
    fixed_peak: Option<u64>,
) -> Result<String, String> {
    problem.validate()?;
    crate::policy::validate_program_dependencies(problem)?;
    crate::conditions::preflight(problem, excluded)?;
    if excluded
        .iter()
        .any(|&i| i >= problem.courses.len() || problem.courses[i].completed)
    {
        return Err("Cannot exclude missing or completed instance".into());
    }
    let mut binary = Vec::new();
    let mut rows = Vec::new();
    let mut condition_cache = BTreeMap::new();
    for rule in &problem.policy.allocation_presence {
        if rule.any_of.iter().any(|&i| problem.courses[i].completed) {
            continue;
        }
        let mut relation = Expression::default();
        relation.add(a(rule.requirement, rule.course), 1);
        for &i in &rule.any_of {
            for t in 0..problem.academic_maxima.len() {
                relation.add(x(i, t), -1);
            }
        }
        rows.push(format!("{} <= 0", relation.text()));
    }
    let mut credits = Expression::default();
    for &(left, right) in &problem.policy.credit_exclusions {
        let mut present = Expression::default();
        let mut completed = 0;
        for i in [left, right] {
            if problem.courses[i].completed {
                completed += 1;
            } else {
                for t in 0..problem.academic_maxima.len() {
                    present.add(x(i, t), 1);
                }
            }
        }
        rows.push(format!("{} <= {}", present.text(), 1 - completed));
    }
    let mut loads: Vec<_> = problem
        .academic_maxima
        .iter()
        .map(|_| Expression::default())
        .collect();
    for (i, c) in problem.courses.iter().enumerate() {
        if c.completed {
            continue;
        }
        let mut presence = Expression::default();
        for (t, load) in loads.iter_mut().enumerate() {
            binary.push(x(i, t));
            presence.add(x(i, t), 1);
            credits.add(x(i, t), i64::from(c.credits));
            if !c.exempt {
                load.add(x(i, t), i64::from(c.credits));
            }
            if !c.offered.contains(&t) || excluded.contains(&i) {
                rows.push(format!("{} = 0", x(i, t)));
            }
            for (&p, same) in c
                .prerequisites
                .iter()
                .map(|p| (p, false))
                .chain(c.corequisites.iter().map(|p| (p, true)))
            {
                if problem.courses[p].completed {
                    continue;
                }
                let mut relation = Expression::default();
                relation.add(x(i, t), 1);
                for pt in 0..(t + usize::from(same)) {
                    relation.add(x(p, pt), -1);
                }
                rows.push(format!("{} <= 0", relation.text()));
            }
        }
        rows.push(format!("{} <= 1", presence.text()));
    }
    let mut scopes: BTreeMap<(&str, usize), Expression> = BTreeMap::new();
    for (r, req) in problem.requirements.iter().enumerate() {
        let mut count = Expression::default();
        let mut amount = Expression::default();
        let mut upper = Expression::default();
        for &i in &req.eligible {
            let name = a(r, i);
            binary.push(name.clone());
            count.add(name.clone(), 1);
            amount.add(name.clone(), i64::from(problem.courses[i].credits));
            if problem.courses[i].upper {
                upper.add(name.clone(), i64::from(problem.courses[i].credits));
            }
            scopes
                .entry((&req.scope, i))
                .or_default()
                .add(name.clone(), 1);
            if !problem.courses[i].completed {
                let mut link = Expression::default();
                link.add(name, 1);
                for t in 0..loads.len() {
                    link.add(x(i, t), -1);
                }
                rows.push(format!("{} <= 0", link.text()));
            }
        }
        rows.push(format!("{} >= {}", count.text(), req.minimum_courses));
        if let Some(max) = req.maximum_courses {
            rows.push(format!("{} <= {max}", count.text()));
        }
        rows.push(format!("{} >= {}", amount.text(), req.minimum_credits));
        rows.push(format!("{} >= {}", upper.text(), req.minimum_upper_credits));
    }
    for expression in scopes.values() {
        rows.push(format!("{} <= 1", expression.text()));
    }
    for rule in &problem.policy.enrollment_rules {
        if problem.courses[rule.course].completed || excluded.contains(&rule.course) {
            continue;
        }
        for &t in &problem.courses[rule.course].offered {
            let residual = crate::conditions::specialize(problem, &rule.condition, t)?;
            let truth = compile_condition(&residual, &mut rows, &mut binary, &mut condition_cache);
            rows.push(format!("{} - {truth} <= 0", x(rule.course, t)));
        }
    }
    for rule in &problem.policy.allocation_rules {
        if excluded.contains(&rule.course) {
            continue;
        }
        if problem.courses[rule.course].completed {
            let residual = crate::conditions::specialize(problem, &rule.condition, 0)?;
            let truth = compile_condition(&residual, &mut rows, &mut binary, &mut condition_cache);
            rows.push(format!(
                "{} - {truth} <= 0",
                a(rule.requirement, rule.course)
            ));
            continue;
        }
        for &t in &problem.courses[rule.course].offered {
            let residual = crate::conditions::specialize(problem, &rule.condition, t)?;
            let truth = compile_condition(&residual, &mut rows, &mut binary, &mut condition_cache);
            rows.push(format!(
                "{} + {} - {truth} <= 1",
                a(rule.requirement, rule.course),
                x(rule.course, t)
            ));
        }
    }
    for limit in &problem.policy.allocation_limits {
        for i in 0..problem.courses.len() {
            let mut expression = Expression::default();
            for &r in &limit.requirements {
                if problem.requirements[r].eligible.contains(&i) {
                    expression.add(a(r, i), 1);
                }
            }
            rows.push(format!(
                "{} <= {}",
                expression.text(),
                limit.maximum_per_instance
            ));
        }
    }
    for d in &problem.policy.distributions {
        let mut groups: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for (&i, prefix) in &d.prefixes {
            groups.entry(prefix).or_default().push(i);
        }
        let mut distinct = Expression::default();
        for (j, indices) in groups.values().enumerate() {
            let name = format!("prefix_{}_{}", d.requirement, j);
            binary.push(name.clone());
            distinct.add(name.clone(), 1);
            let mut link = Expression::default();
            link.add(name.clone(), 1);
            for &i in indices {
                link.add(a(d.requirement, i), -1);
                rows.push(format!("{} - {name} <= 0", a(d.requirement, i)));
            }
            rows.push(format!("{} <= 0", link.text()));
        }
        rows.push(format!("{} >= {}", distinct.text(), d.minimum_prefixes));
        let mut labs = Expression::default();
        for &i in &d.labs {
            labs.add(a(d.requirement, i), 1);
        }
        rows.push(format!("{} >= {}", labs.text(), d.minimum_labs));
    }
    for limit in &problem.policy.subset_limits {
        let mut selected = Expression::default();
        let mut credits = Expression::default();
        for &i in &limit.courses {
            selected.add(a(limit.requirement, i), 1);
            credits.add(
                a(limit.requirement, i),
                i64::from(problem.courses[i].credits),
            );
        }
        if limit.maximum_courses != usize::MAX {
            rows.push(format!("{} <= {}", selected.text(), limit.maximum_courses));
        }
        rows.push(format!("{} >= {}", selected.text(), limit.minimum_courses));
        rows.push(format!("{} >= {}", credits.text(), limit.minimum_credits));
        if let Some(max) = limit.maximum_credits {
            rows.push(format!("{} <= {}", credits.text(), max));
        }
    }
    for choice in &problem.policy.alternative_allocations {
        let mut one = Expression::default();
        let mut size = Expression::default();
        for &i in &problem.requirements[choice.requirement].eligible {
            size.add(a(choice.requirement, i), 1);
        }
        for (b, option) in choice.alternatives.iter().enumerate() {
            let name = format!("option_{}_{}", choice.requirement, b);
            binary.push(name.clone());
            one.add(name.clone(), 1);
            size.add(name.clone(), -(option.len() as i64));
            for pool in option {
                let mut required = Expression::default();
                for &i in pool {
                    required.add(a(choice.requirement, i), 1);
                }
                required.add(name.clone(), -1);
                rows.push(format!("{} >= 0", required.text()));
            }
        }
        rows.push(format!("{} = 1", one.text()));
        rows.push(format!("{} = 0", size.text()));
        for &i in &problem.requirements[choice.requirement].eligible {
            let mut allowed = Expression::default();
            allowed.add(a(choice.requirement, i), 1);
            for (b, option) in choice.alternatives.iter().enumerate() {
                if option.iter().any(|pool| pool.contains(&i)) {
                    allowed.add(format!("option_{}_{}", choice.requirement, b), -1);
                }
            }
            rows.push(format!("{} <= 0", allowed.text()));
        }
    }
    for budget in &problem.policy.allocation_budgets {
        let mut selected = Expression::default();
        for &(r, i) in &budget.terms {
            selected.add(a(r, i), 1);
        }
        rows.push(format!("{} <= {}", selected.text(), budget.maximum));
    }
    for companion in &problem.policy.allocation_companions {
        for pool in companion.pools.iter().skip(1) {
            let mut equal = Expression::default();
            for &i in &companion.pools[0] {
                equal.add(a(companion.requirement, i), 1);
            }
            for &i in pool {
                equal.add(a(companion.requirement, i), -1);
            }
            rows.push(format!("{} = 0", equal.text()));
        }
    }
    for minimum in &problem.policy.program_upper_minima {
        let mut upper = Expression::default();
        for (r, req) in problem
            .requirements
            .iter()
            .enumerate()
            .filter(|(_, r)| r.scope == minimum.scope)
        {
            for &i in req.eligible.iter().filter(|&&i| problem.courses[i].upper) {
                upper.add(a(r, i), i64::from(problem.courses[i].credits));
            }
        }
        rows.push(format!("{} >= {}", upper.text(), minimum.credits));
    }
    for (t, load) in loads.iter().enumerate() {
        rows.push(format!("{} <= {}", load.text(), problem.academic_maxima[t]));
        rows.push(format!("{} - peak <= 0", load.text()));
        for sign in [-1, 1] {
            let mut dev = Expression::default();
            for (j, other) in loads.iter().enumerate() {
                for (n, v) in &other.0 {
                    dev.add(
                        n.clone(),
                        sign * v * (if t == j { loads.len() as i64 } else { 0 } - 1),
                    );
                }
            }
            dev.add(format!("d_{t}"), -1);
            rows.push(format!("{} <= 0", dev.text()));
        }
    }
    if let Some(c) = fixed_credits {
        rows.push(format!("{} = {c}", credits.text()));
    }
    if let Some(p) = fixed_peak {
        rows.push(format!("peak = {p}"));
    }
    let cost = match objective {
        Objective::Credits => credits.text(),
        Objective::Peak => "peak".into(),
        Objective::Deviation => (0..loads.len())
            .map(|t| format!("+ d_{t}"))
            .collect::<Vec<_>>()
            .join(" "),
    };
    let mut lp = format!("Minimize\n cost: {cost}\nSubject To\n");
    for (i, row) in rows.iter().enumerate() {
        lp.push_str(&format!(" r_{i}: {row}\n"));
    }
    lp.push_str("Bounds\n anchor = 0\n peak >= 0\n");
    for t in 0..loads.len() {
        lp.push_str(&format!(" d_{t} >= 0\n"));
    }
    if !binary.is_empty() {
        lp.push_str("Binary\n");
        lp.push_str(&binary.join("\n"));
        lp.push('\n');
    }
    lp.push_str("End\n");
    Ok(lp)
}

/// Strict decoding and independent domain audit; missing/NaN/fractional values fail.
pub fn decode(problem: &Problem, values: &BTreeMap<String, f64>) -> Result<Plan, String> {
    problem.validate()?;
    let bit = |name: String| -> Result<bool, String> {
        let value = *values
            .get(&name)
            .ok_or_else(|| format!("Missing value: {name}"))?;
        if !value.is_finite() || value.abs().min((value - 1.0).abs()) > 1e-6 {
            return Err(format!("Nonbinary value: {name}"));
        }
        Ok(value > 0.5)
    };
    let mut plan = Plan {
        placements: vec![Placement::Omitted; problem.courses.len()],
        allocations: vec![vec![]; problem.requirements.len()],
    };
    for (i, c) in problem.courses.iter().enumerate() {
        if c.completed {
            plan.placements[i] = Placement::Completed;
            continue;
        }
        for t in 0..problem.academic_maxima.len() {
            if bit(x(i, t))? {
                if plan.placements[i] != Placement::Omitted {
                    return Err("Multiple terms selected".into());
                }
                plan.placements[i] = Placement::Term(t);
            }
        }
    }
    for (r, req) in problem.requirements.iter().enumerate() {
        for &i in &req.eligible {
            if bit(a(r, i))? {
                plan.allocations[r].push(i);
            }
        }
    }
    audit(problem, &plan)?;
    Ok(plan)
}
