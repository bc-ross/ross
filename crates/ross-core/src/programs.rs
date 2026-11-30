//! Reviewed course/selection requirements only; administrative rules remain separate.
use crate::{Problem, Requirement};

pub const REVIEWED: &[&str] = &[
    "journalism-mass-communications-ba",
    "chemical-engineering-bs",
    "theatre-arts-ba",
    "theatre-arts-management-ba",
    "theatre-arts-minor",
    "dance-minor",
    "mechanical-engineering-bs",
    "environmental-studies-minor",
    "writing-minor",
    "philosophy-ba",
    "education-minor",
    "constitutional-studies-minor",
    "nonprofit-leadership-minor",
    "military-science-minor",
    "physics-ba",
    "electrical-engineering-bs",
    "evangelization-catechesis-ba-new-evangelization-studies-specialization",
    "evangelization-catechesis-ba-youth-ministry-catechesis-specialization",
    "psychology-ba",
    "art-ba",
    "classics-ba-latin",
    "classics-ba-latin-greek",
    "classics-ba-latin-greek-hebrew",
    "social-science-noteach-ba",
    "management-ba",
    "graphic-design-ba",
    "athletic-health-care-ba",
    "philosophy-ba-professional-major",
    "biology-minor",
    "biology-bs",
    "exercise-science-minor",
    "teaching-physical-education-minor",
    "strength-conditioning-ba",
    "nursing-bsn",
    "accounting-ba",
    "finance-ba",
    "marketing-ba",
    "business-administration-minor",
    "architecture-ba",
    "political-science-ba",
    "physics-bs",
    "astronomy-bs",
    "french-ba",
    "spanish-ba",
    "sociology-ba",
    "english-ba",
    "finance-minor",
    "marketing-minor",
    "theology-ba",
    "physics-minor",
    "french-minor",
    "spanish-minor",
    "economics-politics-minor",
    "history-minor",
    "economics-ba",
    "accounting-minor",
    "entrepreneurship-minor",
    "sales-minor",
    "astronomy-minor",
    "classics-minor",
    "latin-minor",
    "criminology-minor",
    "sociology-minor",
    "economics-minor",
    "psychology-minor",
    "political-science-minor",
    "theology-minor",
    "philosophy-minor",
    "journalism-mass-communications-minor",
    "mathematics-minor",
    "computer-science-minor",
    "computer-science-bs",
    "computer-science-ba",
    "mathematics-ba",
    "history-ba",
    "chemistry-ba",
    "chemistry-bs",
    "biochemistry-ba",
    "biochemistry-bs",
];

/// Course codes are parallel metadata, not instance IDs: repeated topics may share codes.
/// Appends this program's course requirement slice atomically. It does not claim
/// residency, admissions, geneds, or full degree completion have been audited.
pub fn append(p: &mut Problem, codes: &[String], program: &str, scale: u32) -> Result<(), String> {
    p.validate()?;
    if codes.len() != p.courses.len() || scale == 0 {
        return Err("Invalid code metadata/credit scale".into());
    }
    let canonical_codes: Vec<_> = codes
        .iter()
        .map(|c| crate::catalog::canonical_course_code(c))
        .collect();
    let codes = canonical_codes.as_slice();
    if !REVIEWED.contains(&program) {
        return Err(format!(
            "Program has not been normalized/reviewed: {program}"
        ));
    }
    let scope = format!("program:{program}");
    let politics = [
        "political-science-ba",
        "political-science-minor",
        "political-science-ba-pre-law-specialization",
    ];
    if (program == "constitutional-studies-minor"
        && politics.iter().any(|id| {
            p.requirements
                .iter()
                .any(|r| r.scope == format!("program:{id}"))
        }))
        || (politics.contains(&program)
            && p.requirements
                .iter()
                .any(|r| r.scope == "program:constitutional-studies-minor"))
    {
        return Err(
            "Constitutional Studies minor cannot accompany Politics and Government major/minor"
                .into(),
        );
    }
    let business_majors = [
        "accounting-ba",
        "finance-ba",
        "marketing-ba",
        "management-ba",
        "international-business-ba",
    ];
    if (program == "business-administration-minor"
        && business_majors.iter().any(|id| {
            p.requirements
                .iter()
                .any(|r| r.scope == format!("program:{id}"))
        }))
        || (business_majors.contains(&program)
            && p.requirements
                .iter()
                .any(|r| r.scope == "program:business-administration-minor"))
    {
        return Err(
            "Business Administration minor is unavailable to School of Business majors".into(),
        );
    }
    if program == "computer-science-minor" {
        let pool = [
            "CSCI-2560",
            "CSCI-3100",
            "CSCI-3500",
            "CSCI-3570",
            "CSCI-3600",
            "CSCI-3800",
            "CSCI-4200",
            "CSCI-4400",
        ];
        let mut seen = std::collections::BTreeSet::new();
        if codes
            .iter()
            .filter(|c| pool.contains(&c.as_str()))
            .any(|c| !seen.insert(c))
        {
            return Err("CS minor requires distinct courses; repeated-code credit reconciliation is not implemented".into());
        }
    }
    let subject = |name: &str| {
        if name.starts_with("evangelization-catechesis-ba-") {
            return "evangelization-catechesis".to_owned();
        }
        if name.starts_with("classics-ba-") {
            return "classics".to_owned();
        }
        if name == "philosophy-ba-professional-major" {
            return "philosophy".to_owned();
        }
        name.strip_suffix("-minor")
            .or_else(|| name.strip_suffix("-ba"))
            .or_else(|| name.strip_suffix("-bs"))
            .unwrap_or(name)
            .to_owned()
    };
    for other in REVIEWED {
        if !p
            .requirements
            .iter()
            .any(|r| r.scope == format!("program:{other}"))
        {
            continue;
        }
        if subject(other) == subject(program) {
            return Err("Same-subject credentials are mutually exclusive".into());
        }
        if (program == "chemistry-bs" && *other == "biochemistry-bs")
            || (program == "biochemistry-bs" && *other == "chemistry-bs")
        {
            return Err("Unresolved owner question: Chemistry BS plus Biochemistry BS".into());
        }
    }
    if p.requirements.iter().any(|r| r.scope == scope) {
        return Err("Program already attached".into());
    }
    let mut updated = p.clone();
    if crate::program_slices::append(&mut updated, codes, program, scale)? {
        crate::catalog::append_elective_companions(&mut updated, codes, program)?;
        *p = updated;
        return Ok(());
    }
    let mut add = |label: &str,
                   pool: &[&str],
                   count: usize,
                   credits: u32,
                   upper: u32,
                   maximum: Option<usize>|
     -> Result<(), String> {
        let eligible: Vec<_> = codes
            .iter()
            .enumerate()
            .filter_map(|(i, c)| pool.contains(&c.as_str()).then_some(i))
            .collect();
        updated.requirements.push(Requirement {
            id: format!("{scope}:{label}"),
            scope: scope.clone(),
            eligible,
            minimum_courses: count,
            minimum_credits: credits.checked_mul(scale).ok_or("Credit overflow")?,
            minimum_upper_credits: upper.checked_mul(scale).ok_or("Credit overflow")?,
            maximum_courses: maximum,
        });
        Ok(())
    };
    let fixed: Vec<&str> = match program {
        "mathematics-ba" => vec![
            "MATH-1300",
            "MATH-1350",
            "MATH-2300",
            "MATH-2500",
            "MATH-2550",
            "MATH-3200",
            "MATH-3600",
            "MATH-4930",
            "MATH-COMP",
        ],
        "computer-science-ba" => vec![
            "CSCI-1140",
            "CSCI-2150",
            "MATH-2550",
            "CSCI-2560",
            "CSCI-3100",
            "CSCI-3500",
            "CSCI-4200",
            "CSCI-4400",
            "CSCI-4920",
            "CSCI-4930",
            "CSCI-COMP",
        ],
        "mathematics-minor" => vec!["MATH-1300", "MATH-1350"],
        "computer-science-minor" => vec!["CSCI-1140", "CSCI-2150", "MATH-2550"],
        "computer-science-bs" => vec![
            "CSCI-1140",
            "CSCI-2150",
            "MATH-2550",
            "CSCI-2560",
            "CSCI-3100",
            "CSCI-3500",
            "CSCI-3570",
            "CSCI-3600",
            "CSCI-4200",
            "CSCI-4400",
            "CSCI-4920",
            "CSCI-4930",
            "CSCI-COMP",
            "MATH-1220",
            "MATH-3400",
        ],
        "history-ba" => vec![
            "HIST-1100",
            "HIST-1101",
            "HIST-1300",
            "HIST-1380",
            "HIST-2000",
            "HIST-4000",
            "HIST-COMP",
        ],
        _ => {
            let mut fixed = vec![
                "MATH-1300",
                "MATH-1350",
                "PHYS-2100",
                "PHYS-2101",
                "PHYS-2110",
                "PHYS-2111",
                "CHEM-1200",
                "CHEM-1201",
                "CHEM-1210",
                "CHEM-1211",
                "CHEM-2200",
                "CHEM-2201",
                "CHEM-2210",
                "CHEM-2211",
                "CHEM-3300",
                "CHEM-3301",
                "CHEM-3311",
                "CHEM-3500",
                "CHEM-3501",
                "CHEM-4900",
                "CHEM-4901",
                "CHEM-4902",
                "CHEM-4903",
            ];
            if program.starts_with("biochemistry") {
                fixed.extend([
                    "BIOL-1121",
                    "BIOL-1122",
                    "CHEM-3510",
                    "CHEM-3511",
                    "CHEM-4450",
                    "CHEM-4451",
                    "BIOC-COMP",
                ]);
                if program.ends_with("bs") {
                    fixed.extend(["CHEM-3800", "CHEM-3801"]);
                }
            } else {
                fixed.extend([
                    "CHEM-3400",
                    "CHEM-3401",
                    "CHEM-3800",
                    "CHEM-3801",
                    "CHEM-COMP",
                ]);
                if program.ends_with("bs") {
                    fixed.extend(["CHEM-4200", "CHEM-4201"]);
                }
            }
            if program.ends_with("bs") {
                fixed.extend(["CHEM-4801", "CHEM-4811"]);
            }
            fixed
        }
    };
    for code in fixed {
        add(code, &[code], 1, 0, 0, Some(1))?;
    }
    match program {
        "mathematics-ba" => {
            add(
                "advanced-choice",
                &["MATH-3610", "MATH-4700", "MATH-4800"],
                1,
                0,
                0,
                Some(1),
            )?;
            add(
                "programming-choice",
                &["CSCI-1140", "CSCI-2300"],
                1,
                0,
                0,
                Some(1),
            )?;
            let pool: Vec<_> = codes
                .iter()
                .filter(|code| {
                    code.strip_prefix("MATH-")
                        .and_then(|n| n.parse::<u32>().ok())
                        .is_some_and(|n| (3000..5000).contains(&n))
                })
                .map(String::as_str)
                .collect();
            add("additional-upper-math", &pool, 1, 6, 6, None)?;
        }
        "computer-science-ba" => add(
            "mathematics-choice",
            &["MATH-1220", "MATH-1300"],
            1,
            0,
            0,
            Some(1),
        )?,
        "mathematics-minor" => {
            add(
                "required-choice",
                &["MATH-2500", "MATH-2550"],
                1,
                0,
                0,
                Some(1),
            )?;
            let pool: Vec<_> = codes
                .iter()
                .filter(|code| code.starts_with("MATH-"))
                .map(String::as_str)
                .collect();
            add("additional", &pool, 1, 6, 3, None)?;
        }
        "computer-science-minor" => add(
            "electives",
            &[
                "CSCI-2560",
                "CSCI-3100",
                "CSCI-3500",
                "CSCI-3570",
                "CSCI-3600",
                "CSCI-3800",
                "CSCI-4200",
                "CSCI-4400",
            ],
            2,
            0,
            0,
            None,
        )?,
        "computer-science-bs" => {
            let pool: Vec<_> = codes
                .iter()
                .filter(|code| {
                    code.strip_prefix("CSCI-")
                        .and_then(|n| n.parse::<u32>().ok())
                        .is_some_and(|n| n >= 2000)
                })
                .map(String::as_str)
                .collect();
            add("electives", &pool, 1, 6, 3, None)?;
        }
        "history-ba" => {
            add(
                "ancient-medieval",
                &[
                    "HIST-3140",
                    "HIST-3141",
                    "HIST-3520",
                    "HIST-3521",
                    "HIST-3522",
                    "HIST-3540",
                    "HIST-3541",
                    "HIST-3542",
                    "HIST-3543",
                    "HIST-3544",
                    "HIST-3720",
                ],
                1,
                0,
                0,
                None,
            )?;
            add(
                "modern-europe",
                &[
                    "HIST-3660",
                    "HIST-3661",
                    "HIST-3680",
                    "HIST-3681",
                    "HIST-3682",
                    "HIST-3684",
                    "HIST-3685",
                    "HIST-3686",
                    "HIST-3687",
                ],
                1,
                0,
                0,
                None,
            )?;
            add(
                "us",
                &[
                    "HIST-3100",
                    "HIST-3300",
                    "HIST-3301",
                    "HIST-3302",
                    "HIST-3360",
                    "HIST-3380",
                    "HIST-3381",
                    "HIST-3382",
                    "HIST-3383",
                    "HIST-3384",
                    "HIST-3385",
                ],
                1,
                0,
                0,
                None,
            )?;
            add(
                "non-western",
                &[
                    "HIST-3140",
                    "HIST-3141",
                    "HIST-3280",
                    "HIST-3302",
                    "HIST-3400",
                    "HIST-3541",
                    "HIST-3684",
                    "HIST-3720",
                ],
                1,
                0,
                0,
                None,
            )?;
            let pool: Vec<_> = codes
                .iter()
                .filter(|code| code.starts_with("HIST-"))
                .map(String::as_str)
                .collect();
            add("additional", &pool, 1, 6, 0, None)?;
        }
        _ => {
            let pool: &[&str] = match program {
                "chemistry-ba" => &[
                    "CHEM-3150",
                    "CHEM-3250",
                    "CHEM-3510",
                    "CHEM-3650",
                    "CHEM-3980",
                    "CHEM-4980",
                    "CHEM-4350",
                    "CHEM-4450",
                    "CHEM-4650",
                    "CHEM-4200",
                ],
                "chemistry-bs" => &[
                    "CHEM-3150",
                    "CHEM-3250",
                    "CHEM-3510",
                    "CHEM-3650",
                    "CHEM-3980",
                    "CHEM-4980",
                    "CHEM-4350",
                    "CHEM-4450",
                    "CHEM-4650",
                ],
                "biochemistry-ba" => &[
                    "CHEM-3150",
                    "CHEM-3250",
                    "CHEM-3400",
                    "CHEM-3650",
                    "CHEM-3800",
                    "CHEM-3980",
                    "CHEM-4980",
                    "CHEM-4350",
                    "CHEM-4650",
                ],
                _ => &[
                    "CHEM-3150",
                    "CHEM-3250",
                    "CHEM-3400",
                    "CHEM-3650",
                    "CHEM-4200",
                    "CHEM-3980",
                    "CHEM-4980",
                    "CHEM-4350",
                    "CHEM-4650",
                ],
            };
            let count = if program.starts_with("biochemistry") {
                1
            } else {
                2
            };
            add("advanced", pool, count, 3 * count as u32, 0, None)?;
        }
    }
    if matches!(program, "computer-science-ba" | "computer-science-bs") {
        updated.policy.facts.insert(
            "program:computer-science-major".into(),
            vec![true; updated.academic_maxima.len()],
        );
    }
    if program == "mathematics-ba" {
        updated.policy.facts.insert(
            "program:mathematics-major".into(),
            vec![true; updated.academic_maxima.len()],
        );
    }
    crate::catalog::append_elective_companions(&mut updated, codes, program)?;
    updated.validate()?;
    *p = updated;
    Ok(())
}
