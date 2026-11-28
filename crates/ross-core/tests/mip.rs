use ross_rebuild_core::{
    mip::{self, Objective},
    *,
};
use std::collections::BTreeMap;

fn problem() -> Problem {
    Problem {
        courses: vec![Course {
            id: "fixture".into(),
            credits: 3,
            upper: false,
            exempt: false,
            completed: false,
            offered: vec![0],
            prerequisites: vec![],
            corequisites: vec![],
        }],
        requirements: vec![Requirement {
            id: "required".into(),
            scope: "p".into(),
            eligible: vec![0],
            minimum_courses: 1,
            minimum_credits: 3,
            minimum_upper_credits: 0,
            maximum_courses: Some(1),
        }],
        academic_maxima: vec![18],
        policy: Default::default(),
    }
}
fn values(x: f64, a: f64) -> BTreeMap<String, f64> {
    [("x_0_0".into(), x), ("a_0_0".into(), a)].into()
}

#[test]
fn decoder_rejects_missing_fractional_and_nonfinite_values() {
    let p = problem();
    assert!(mip::decode(&p, &BTreeMap::new()).is_err());
    for value in [0.5, -1.0, 2.0, f64::NAN, f64::INFINITY] {
        assert!(mip::decode(&p, &values(value, 1.0)).is_err());
        assert!(mip::decode(&p, &values(1.0, value)).is_err());
    }
}

#[test]
fn decoder_checks_domain_witness_not_just_binary_values() {
    let p = problem();
    assert!(mip::decode(&p, &values(0.0, 1.0)).is_err());
    assert!(mip::decode(&p, &values(1.0, 0.0)).is_err());
    assert!(mip::decode(&p, &values(1.0, 1.0)).is_ok());
    let mut overloaded = p;
    overloaded.academic_maxima = vec![2];
    assert!(mip::decode(&overloaded, &values(1.0, 1.0)).is_err());
}

#[test]
fn decoder_rejects_two_terms_for_one_instance() {
    let mut p = problem();
    p.courses[0].offered.push(1);
    p.academic_maxima.push(18);
    let mut v = values(1.0, 1.0);
    v.insert("x_0_1".into(), 1.0);
    assert!(mip::decode(&p, &v).is_err());
}

#[test]
fn compiler_rejects_invalid_input_and_exclusions() {
    let mut p = problem();
    assert!(mip::compile(&p, &[99], Objective::Credits, None, None).is_err());
    p.courses[0].completed = true;
    assert!(mip::compile(&p, &[0], Objective::Credits, None, None).is_err());
    p.requirements[0].eligible = vec![99];
    assert!(mip::compile(&p, &[], Objective::Credits, None, None).is_err());
}
