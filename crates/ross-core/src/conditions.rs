//! Nested course conditions; unknown evidence is never implicitly satisfied.
use crate::{Placement, Plan, Problem};

#[derive(Clone, Debug)]
pub enum Condition {
    /// Total credited units completed before the course's planned term.
    CreditsAtLeast(u32),
    All(Vec<Condition>),
    Any(Vec<Condition>),
    Not(Box<Condition>),
    AtLeast {
        count: usize,
        children: Vec<Condition>,
    },
    Course {
        index: usize,
        timing: Timing,
        minimum_grade: Option<String>,
    },
    /// Explicit contextual evidence, evaluated at the planned term.
    Fact(String),
    Permission {
        id: String,
        authority: String,
        reason: String,
    },
    Unresolved(String),
}
#[derive(Clone, Copy, Debug)]
pub enum Timing {
    Prior,
    PriorOrSame,
    Same,
    ImmediatelyPrevious,
}
#[derive(Clone, Debug)]
pub struct EnrollmentRule {
    pub course: usize,
    pub condition: Condition,
}
#[derive(Clone, Debug)]
pub struct AllocationRule {
    pub course: usize,
    pub requirement: usize,
    pub condition: Condition,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Status {
    Satisfied,
    Unmet,
    Unresolved,
}
#[derive(Clone, Debug)]
pub struct Evaluation {
    pub status: Status,
    pub flags: Vec<String>,
}
impl Evaluation {
    fn new(status: Status) -> Self {
        Self {
            status,
            flags: vec![],
        }
    }
}

pub fn validate(c: &Condition, course_count: usize) -> Result<(), String> {
    match c {
        Condition::Not(child) => validate(child, course_count)?,
        Condition::AtLeast { children, .. } => {
            for child in children {
                validate(child, course_count)?;
            }
        }
        Condition::All(children) | Condition::Any(children) => {
            if children.is_empty() {
                return Err("Empty logical condition must be explicit".into());
            }
            for child in children {
                validate(child, course_count)?;
            }
        }
        Condition::Course { index, .. } if *index >= course_count => {
            return Err("Unknown course in condition".into());
        }
        Condition::Fact(id) | Condition::Unresolved(id) if id.is_empty() => {
            return Err("Missing condition evidence identity".into());
        }
        Condition::Permission {
            id,
            authority,
            reason,
        } if id.is_empty() || authority.is_empty() || reason.is_empty() => {
            return Err("Missing permission identity/authority/reason".into());
        }
        _ => {}
    }
    Ok(())
}

pub fn evaluate(p: &Problem, plan: &Plan, c: &Condition, term: usize) -> Evaluation {
    match c {
        Condition::CreditsAtLeast(minimum) => {
            let credits: u64 = p
                .courses
                .iter()
                .zip(&plan.placements)
                .filter(|(_, place)| {
                    matches!(place, Placement::Completed)
                        || matches!(place,Placement::Term(t) if *t<term)
                })
                .map(|(c, _)| u64::from(c.credits))
                .sum();
            Evaluation::new(if credits >= u64::from(*minimum) {
                Status::Satisfied
            } else {
                Status::Unmet
            })
        }
        Condition::Not(child) => {
            let value = evaluate(p, plan, child, term);
            Evaluation {
                status: match value.status {
                    Status::Satisfied => Status::Unmet,
                    Status::Unmet => Status::Satisfied,
                    Status::Unresolved => Status::Unresolved,
                },
                flags: value.flags,
            }
        }
        Condition::AtLeast { count, children } => {
            let mut values: Vec<_> = children
                .iter()
                .map(|child| evaluate(p, plan, child, term))
                .collect();
            let satisfied = values
                .iter()
                .filter(|v| v.status == Status::Satisfied)
                .count();
            let possible = values.iter().filter(|v| v.status != Status::Unmet).count();
            if satisfied >= *count {
                values.retain(|v| v.status == Status::Satisfied);
                values.sort_by_key(|v| v.flags.len());
                Evaluation {
                    status: Status::Satisfied,
                    flags: values
                        .into_iter()
                        .take(*count)
                        .flat_map(|v| v.flags)
                        .collect(),
                }
            } else {
                Evaluation::new(if possible >= *count {
                    Status::Unresolved
                } else {
                    Status::Unmet
                })
            }
        }
        Condition::All(children) | Condition::Any(children) => {
            let all = matches!(c, Condition::All(_));
            let values: Vec<_> = children
                .iter()
                .map(|c| evaluate(p, plan, c, term))
                .collect();
            if all {
                if values.iter().any(|v| v.status == Status::Unmet) {
                    return Evaluation::new(Status::Unmet);
                }
                let unknown = values.iter().any(|v| v.status == Status::Unresolved);
                Evaluation {
                    status: if unknown {
                        Status::Unresolved
                    } else {
                        Status::Satisfied
                    },
                    flags: values.into_iter().flat_map(|v| v.flags).collect(),
                }
            } else {
                // Prefer a satisfied branch without outstanding permission/grade actions.
                if let Some(v) = values
                    .iter()
                    .filter(|v| v.status == Status::Satisfied)
                    .min_by_key(|v| v.flags.len())
                {
                    return v.clone();
                }
                if values.iter().any(|v| v.status == Status::Unresolved) {
                    Evaluation {
                        status: Status::Unresolved,
                        flags: values.into_iter().flat_map(|v| v.flags).collect(),
                    }
                } else {
                    Evaluation::new(Status::Unmet)
                }
            }
        }
        Condition::Course {
            index,
            timing,
            minimum_grade,
        } => {
            let status = match plan.placements.get(*index) {
                Some(Placement::Completed) => match timing {
                    Timing::Same => Status::Unmet,
                    Timing::ImmediatelyPrevious => match p.policy.completed_terms.get(index) {
                        Some(t) if *t == term as i64 - 1 => Status::Satisfied,
                        Some(_) => Status::Unmet,
                        None => Status::Unresolved,
                    },
                    _ => Status::Satisfied,
                },
                Some(Placement::Term(t)) => {
                    let valid = match timing {
                        Timing::Prior => *t < term,
                        Timing::PriorOrSame => *t <= term,
                        Timing::Same => *t == term,
                        Timing::ImmediatelyPrevious => *t as i64 == term as i64 - 1,
                    };
                    if valid {
                        Status::Satisfied
                    } else {
                        Status::Unmet
                    }
                }
                _ => Status::Unmet,
            };
            let mut result = Evaluation::new(status);
            if result.status == Status::Satisfied
                && let Some(grade) = minimum_grade
            {
                result.flags.push(format!(
                    "{} requires grade {grade} or better; grade not verified",
                    p.courses[*index].id
                ));
            }
            result
        }
        Condition::Fact(id) => match p.policy.facts.get(id).and_then(|v| v.get(term)) {
            Some(true) => Evaluation::new(Status::Satisfied),
            Some(false) => Evaluation::new(Status::Unmet),
            None => Evaluation {
                status: Status::Unresolved,
                flags: vec![format!("Missing contextual evidence: {id}")],
            },
        },
        Condition::Permission {
            id,
            authority,
            reason,
        } => {
            let granted = p.policy.granted_permissions.contains(id);
            if granted || p.policy.allow_assumed_permission {
                Evaluation {
                    status: Status::Satisfied,
                    flags: if granted {
                        vec![]
                    } else {
                        vec![format!("Obtain {authority}: {reason}")]
                    },
                }
            } else {
                Evaluation::new(Status::Unmet)
            }
        }
        Condition::Unresolved(question) => Evaluation {
            status: Status::Unresolved,
            flags: vec![question.clone()],
        },
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Residual {
    CreditSum {
        minimum: u64,
        maximum: u64,
        terms: Vec<(usize, Vec<usize>, u32)>,
    },
    Constant(bool),
    Window(usize, Vec<usize>),
    All(Vec<Residual>),
    Any(Vec<Residual>),
    Not(Box<Residual>),
    AtLeast {
        count: usize,
        children: Vec<Residual>,
    },
}

/// Resolve contextual facts without assuming any future course selection.
pub fn specialize(p: &Problem, c: &Condition, term: usize) -> Result<Residual, String> {
    match c {
        Condition::CreditsAtLeast(minimum) => {
            let completed: u64 = p
                .courses
                .iter()
                .filter(|c| c.completed)
                .map(|c| u64::from(c.credits))
                .sum();
            if completed >= u64::from(*minimum) {
                return Ok(Residual::Constant(true));
            }
            let terms: Vec<_> = p
                .courses
                .iter()
                .enumerate()
                .filter(|(_, c)| !c.completed && c.credits > 0)
                .filter_map(|(i, c)| {
                    let prior: Vec<_> = c.offered.iter().copied().filter(|&t| t < term).collect();
                    (!prior.is_empty()).then_some((i, prior, c.credits))
                })
                .collect();
            // Academic credits cannot exceed prior-term capacity. Exempt credits
            // still contribute to standing and may be added above that capacity.
            // This is a bound on the existing rule, not an enrollment restriction.
            let (academic, exempt) =
                terms
                    .iter()
                    .fold((0_u64, 0_u64), |(a, e), (i, _, credits)| {
                        if p.courses[*i].exempt {
                            (a, e + u64::from(*credits))
                        } else {
                            (a + u64::from(*credits), e)
                        }
                    });
            let capacity: u64 = p
                .academic_maxima
                .iter()
                .take(term)
                .map(|v| u64::from(*v))
                .sum();
            let maximum = academic.min(capacity) + exempt;
            let minimum = u64::from(*minimum) - completed;
            Ok(if maximum < minimum {
                Residual::Constant(false)
            } else {
                Residual::CreditSum {
                    minimum,
                    maximum,
                    terms,
                }
            })
        }
        Condition::Not(child) => Ok(match specialize(p, child, term)? {
            Residual::Constant(v) => Residual::Constant(!v),
            v => Residual::Not(Box::new(v)),
        }),
        Condition::AtLeast { count, children } => {
            let values: Vec<_> = children.iter().map(|c| specialize(p, c, term)).collect();
            let known = values
                .iter()
                .filter(|v| matches!(v, Ok(Residual::Constant(true))))
                .count();
            if known >= *count {
                return Ok(Residual::Constant(true));
            }
            let possible = values
                .iter()
                .filter(|v| !matches!(v, Ok(Residual::Constant(false))))
                .count();
            if possible < *count {
                return Ok(Residual::Constant(false));
            }
            let mut rest = vec![];
            for value in values {
                match value? {
                    Residual::Constant(_) => {}
                    v => rest.push(v),
                }
            }
            Ok(Residual::AtLeast {
                count: *count - known,
                children: rest,
            })
        }
        Condition::All(children) | Condition::Any(children) => {
            let all = matches!(c, Condition::All(_));
            let values: Vec<_> = children.iter().map(|c| specialize(p, c, term)).collect();
            if values
                .iter()
                .any(|v| matches!(v, Ok(Residual::Constant(b)) if *b != all))
            {
                return Ok(Residual::Constant(!all));
            }
            let mut residual = vec![];
            for value in values {
                match value? {
                    Residual::Constant(_) => {}
                    v => residual.push(v),
                }
            }
            Ok(if residual.is_empty() {
                Residual::Constant(all)
            } else if all {
                Residual::All(residual)
            } else {
                Residual::Any(residual)
            })
        }
        Condition::Course { index, timing, .. } => {
            if p.courses[*index].completed {
                return Ok(Residual::Constant(match timing {
                    Timing::Same => false,
                    Timing::ImmediatelyPrevious => {
                        *p.policy.completed_terms.get(index).ok_or(
                            "Immediately-previous prerequisite has no completed-term evidence",
                        )? == term as i64 - 1
                    }
                    _ => true,
                }));
            }
            let terms = (0..p.academic_maxima.len())
                .filter(|t| match timing {
                    Timing::Prior => *t < term,
                    Timing::PriorOrSame => *t <= term,
                    Timing::Same => *t == term,
                    Timing::ImmediatelyPrevious => *t as i64 == term as i64 - 1,
                })
                .collect::<Vec<_>>();
            Ok(if terms.is_empty() {
                Residual::Constant(false)
            } else {
                Residual::Window(*index, terms)
            })
        }
        Condition::Fact(id) => p
            .policy
            .facts
            .get(id)
            .and_then(|v| v.get(term))
            .map(|b| Residual::Constant(*b))
            .ok_or_else(|| format!("Unresolved contextual fact: {id}")),
        Condition::Permission { id, .. } => Ok(Residual::Constant(
            p.policy.granted_permissions.contains(id) || p.policy.allow_assumed_permission,
        )),
        Condition::Unresolved(question) => Err(format!("Unresolved catalog rule: {question}")),
    }
}

pub fn preflight(p: &Problem, excluded: &[usize]) -> Result<(), String> {
    for rule in &p.policy.enrollment_rules {
        if p.courses[rule.course].completed || excluded.contains(&rule.course) {
            continue;
        }
        for &t in &p.courses[rule.course].offered {
            specialize(p, &rule.condition, t)?;
        }
    }
    for rule in &p.policy.allocation_rules {
        if excluded.contains(&rule.course) {
            continue;
        }
        if p.courses[rule.course].completed && !permission_only(&rule.condition) {
            return Err(
                "Historical gened-completion conditions require reviewed fulfillment evidence"
                    .into(),
            );
        }
        if p.courses[rule.course].completed {
            specialize(p, &rule.condition, 0)?;
            continue;
        }
        for &t in &p.courses[rule.course].offered {
            specialize(p, &rule.condition, t)?;
        }
    }
    Ok(())
}

/// Collects only relevant flags from the branch actually satisfying each rule.
pub fn audit(p: &Problem, plan: &Plan) -> Result<Vec<String>, String> {
    let mut flags = vec![];
    for rule in &p.policy.enrollment_rules {
        if let Placement::Term(t) = plan.placements[rule.course] {
            let value = evaluate(p, plan, &rule.condition, t);
            if value.status != Status::Satisfied {
                return Err(format!(
                    "Course condition {:?}: {}",
                    value.status, p.courses[rule.course].id
                ));
            }
            flags.extend(value.flags);
        }
    }
    for rule in &p.policy.allocation_rules {
        if plan.allocations[rule.requirement].contains(&rule.course) {
            let term = match plan.placements[rule.course] {
                Placement::Term(t) => t,
                Placement::Completed if permission_only(&rule.condition) => 0,
                // Historical fulfillment conditions require an explicit term/evidence context.
                _ => return Err(
                    "Historical gened-completion conditions require reviewed fulfillment evidence"
                        .into(),
                ),
            };
            let value = evaluate(p, plan, &rule.condition, term);
            if value.status != Status::Satisfied {
                return Err(format!("Allocation condition {:?}", value.status));
            }
            flags.extend(value.flags);
        }
    }
    flags.sort();
    flags.dedup();
    Ok(flags)
}

/// Current allocation approval can be considered for an accepted historical
/// course without asserting anything about its original enrollment timing.
pub fn permission_only(condition: &Condition) -> bool {
    match condition {
        Condition::Permission { .. } => true,
        Condition::All(children)
        | Condition::Any(children)
        | Condition::AtLeast { children, .. } => children.iter().all(permission_only),
        Condition::Not(child) => permission_only(child),
        _ => false,
    }
}
