# Mathematics and Computer Science: detailed requirements

[Rebuild index](../../REBUILD.md) · [Confirmed decisions](../decisions.md) · [Questions and explicit deferrals](../questions.md)

The last subsection preserves the resolved credit-minimum question and the still-open internship/review eligibility question. These are different questions.

## Detailed transcription

### Program profiles

#### Mathematics minor

Source: [Mathematics minor](https://coursecatalog.benedictine.edu/courses-instruction/mathematics-computer-science/mathematics-minor/).

- Required: MATH-1300 (4 credits), MATH-1350 (4), and one of MATH-2500 or MATH-2550 (3).
- At least 6 additional mathematics credits, at least 3 of those upper-division. Owner confirms additional-elective rules within the minor and that exceeding a credit minimum is allowed.
- The 3 upper-division credits are a subset condition within the 6 additional credits, not a separate extra 3-credit requirement.
- BC residency minimum: 25% of minor coursework. The upper-division program is planned with an advisor and approved by the department chair.
- **Owner confirmed:** if both MATH-2500 and MATH-2550 are completed, allocate one to the required alternative and the other to additional electives. Both are 2000-level courses, so the additional-elective selection must still include at least 3 upper-division credits. Each course is used only once within the minor. The owner later generalized the default to unused options in additional unspecified electives, subject to eligibility and explicit exclusions.

#### Computer Science BS

Sources: [BS requirements](https://coursecatalog.benedictine.edu/courses-instruction/mathematics-computer-science/computer-science-bs/#requirementstext), [CS course descriptions](https://coursecatalog.benedictine.edu/course-descriptions/csci/).

| Required course | Credits |
| --- | ---: |
| CSCI-1140 | 4 |
| CSCI-2150 | 4 |
| MATH-2550 | 3 |
| CSCI-2560 | 3 |
| CSCI-3100 | 4 |
| CSCI-3500 | 4 |
| CSCI-3570 | 3 |
| CSCI-3600 | 4 |
| CSCI-4200 | 4 |
| CSCI-4400 | 4 |
| CSCI-4920 | 3 |
| CSCI-4930 | 2 |
| CSCI-COMP | 0, explicitly in program table |
| MATH-1220 | 4 |
| MATH-3400 | 3 |

Fixed-course credits sum to 49. Elective wording: 6 CSCI credits at or above CSCI-2000, with 3 or more of those credits upper-division (3000/4000 level); listed program total is 55. Required CS courses are excluded by the owner's additional-elective rule.

Indexed nonrequired courses passing the published subject/level filter: CSCI-2000 (2), CSCI-2300 (3), CSCI-3800 (4), CSCI-3920 (3), CSCI-4790 (1), CSCI-4900 (1). **Candidate expansion only:** not yet a declaration that every candidate counts for the major. Internship/review applicability and any overall credit cap need confirmation. For example, 2300+3920 arithmetically provides 6 credits including 3 upper-level; prerequisites and actual availability must also hold. Owner confirms a qualifying 4+3 selection providing 7 credits also meets the 6-credit minimum; excess credits are allowed.

The page requires 40% BC residency. Its C-or-better prerequisite statement is labeled a recommendation; do not turn that recommendation into a universal hard grade restriction.

#### Computer Science minor

Source: [CS minor requirements](https://coursecatalog.benedictine.edu/courses-instruction/mathematics-computer-science/computer-science-minor/).

Fixed: CSCI-1140 (4), CSCI-2150 (4), MATH-2550 (3). Select two **distinct** courses from CSCI-2560, 3100, 3500, 3570, 3600, 3800, 4200, 4400. Choices carry 3 or 4 credits; two choices therefore yield the published 6–8 elective credits and 17–19 total credits. Do not substitute a blanket 6-credit threshold for this two-course requirement. Minimum BC residency is 25%. A CS major plus CS minor is prohibited by the owner-confirmed same-subject rule.

### Pending question from this transcription

**Resolved:** Printed elective credit amounts are minimums; eligible selections reaching or exceeding them qualify, including 7 or 8 credits for a 6-credit requirement, provided other conditions hold. **Still open:** whether internship/review courses passing a broad subject/level filter are eligible absent an explicit exclusion. No blanket inclusion policy has been invented.

## Department implementation bundle — November 28, 2026

[Normalized course records](../../catalog/2026-27/math-cs.json) contain all 46 Math/CS course-description records, preserving their source wording, fixed credits, offering designation, and named enrollment conditions. [Catalog application](../../crates/ross-core/src/catalog.rs) binds code references to an explicitly restricted candidate universe. It does not yet construct prerequisite closure or compute standing/placement facts automatically. External ENGR-2000 and EDUC-3332 references remain explicit rather than acquiring invented definitions.

Owner resolutions in this bundle:

- MATH-1020 may precede higher mathematics; higher mathematics already completed prevents later MATH-1020 credit. It is not a global exclusion.
- BUSI-2650 and MATH-1220 are mutually exclusive for credit regardless of order.
- MATH-2550 requires instructor permission, with the ordinary assumed-permission flag/toggle behavior.
- The Math BA may use valid 3-credit CSCI-2300 without a filler credit to reproduce the printed 39-credit total. A valid course-selection witness totals 38 credits.
- Unused options may count toward additional unspecified electives by default when eligible and not explicitly excluded. The required selection still cannot also fill its own program's elective requirement.

Added Math BA course selection: MATH-1300, 1350, 2300, 2500, 2550, 3200, 3600, 4930, COMP; one of 3610/4700/4800; six additional upper-division Math credits; CSCI-1140 or CSCI-2300. Added CS BA course selection: CSCI-1140, 2150, 2560, 3100, 3500, 4200, 4400, 4920, 4930, COMP; MATH-2550; MATH-1220 or MATH-1300. These are course-selection slices, not complete administrative/degree audits.

MATH-COMP and CSCI-COMP zero credits are sourced from the program requirements tables, not inferred from NULL descriptions. CSCI-2000 repeat eligibility requires a different programming language; the loader currently refuses repeated instances until the topic metadata is supplied. It does not invent a repeat cap.

Department-wide admission/GPA, placement workflow, advisor approval, and the combined Math/Secondary Education program still need integration. MATH-4930 retains its junior-or-senior Math-major AND chair-permission condition; research overload exemption does not waive it. Program GPA is not verified using nonexistent student grades. Residency questions remain deferred.

## Latest eligibility decision (earlier confirmation)

The owner provisionally allows internships and comprehensive-exam-review courses to count toward qualifying elective pools. Research courses receive the same treatment. Earlier pending eligibility wording above is preserved as research history and is superseded by [the latest decisions](../decisions.md#confirmations-received-during-the-documentation-split). Follow-up is [D4](../questions.md#questions-explicitly-deferred-by-the-owner).

CSCI-4900 is a 1-credit spring review course, separate from the comprehensive exam, with CSCI-COMP as its corequisite. [Course description](https://coursecatalog.benedictine.edu/course-descriptions/csci/).
