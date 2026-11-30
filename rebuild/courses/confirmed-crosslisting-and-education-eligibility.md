# Confirmed cross-listing and Education eligibility

Owner clarification resolves six pending course records; THEO-3260's existing prerequisite is also reconfirmed. Current undergraduate counts: 39 needs-review, 416 no-condition-cue-found, 404 reviewed-source-batch, 158 reviewed-owner, 12 owner-provisional, 489 reviewed-explicit-clauses, 46 reviewed-existing. Totals remain 1564 undergraduate records and 530 gened memberships.

## EXSC-3365: all matching majors or instructor permission

Owner directs use of all majors matching Health and Physical Education, Coaching, Secondary Education, Elementary Education, Teaching Physical Education, or Education. Instructor permission waives the entire major restriction. Matching the saved catalog program titles identifies these sixteen profiles:

| Major / specialization | Eligibility identity |
| --- | --- |
| Exercise Science BA, Health and Physical Education specialization | `exercise-science-ba-teaching-physical-education-health-specialization` |
| Exercise Science BA, Coaching specialization | `exercise-science-ba-coaching-specialization` |
| Elementary Education BA | `elementary-education-ba` |
| Secondary Education BA | `secondary-education-ba` |
| Special Education BA | `special-education-ba` |
| Art Education BA | `art-education-ba` |
| Music Education BME | `music-education-bme` |
| Biology BA and Secondary Education BA | `biology-educ-ba` |
| Chemistry BA and Secondary Education BA | `chemistry-educ-ba` |
| English BA and Secondary Education BA | `english-secondary-education-ba` |
| Social Science BA and Secondary Education BA | `social-science-ba` |
| Mathematics BA and Secondary Education BA | `mathematics-education-ba` |
| Physics BA and Secondary Education BA | `physics-teaching-grades-6-12-certificate-ba` |
| Theology BA, Secondary Education specialization | `theology-secondary-ed-specialization` |
| French BA and Secondary Education BA | `french-secondary-education-ba` |
| Spanish BA and Secondary Education BA | `spanish-secondary-education-ba` |

Evidence is the actual titles in the saved [program-source folder](../programs/source-records/), not a broad string match against arbitrary student inputs. These identities do not implement deferred Secondary Education curricula. Unsupported profile identities remain explicit QA context facts until their profiles are implemented. Education/Teaching Physical Education minors alone do not satisfy a majors-only restriction. The nonteaching Social Science profile does not match the teaching profile.

The course condition is ANY of those major facts OR instructor permission. Permission is a full alternative; it is not an additional mandatory approval for an otherwise eligible student.

## ENTR-2241, ENTR-3241 and ENTR-4241

Owner explicitly confirms all three: advisor initiation of credit and agreed project assignment are internal administration. Each is a normal one-credit course for ROSS, with no solver entry condition or action flag for that administration. The six-credit graduation applicability cap remains source evidence and a separate future aggregate-credit implementation question; ignoring credit-assignment administration does not erase it.

## CRIM-4780: provisional instructor permission

Owner does not know whether the Business wording is erroneous and explicitly asks to pin it for later. Current rule is **instructor permission only**, with zero credits as previously interpreted from literal NULL. Do not require Business-major status, Business-faculty recommendation, or extra Business approval.

The copied-looking description remains in internal review. Follow-up is explicitly deferred as D16 in the [single deferral register](../questions.md).

## ECON-3260 and THEO-3260

Owner confirms:

- Both codes require prior THEO-1100.
- They are the same course. Taking or receiving credit under both codes is prohibited, including accepted history plus future enrollment or two accepted-history entries.
- Every other cross-listed pair must be checked with the owner before adding equivalent identity/exclusion semantics. Do not infer a confirmed group automatically from cross-listing prose.

Both course records now own the matching prior prerequisite, reciprocal credit exclusion, reciprocal `cross_listed_with` evidence, and confirmed `same_course_group` identity. The generic QA identity-group exclusion is always applied, including isolated tests that disable course rules/geneds. Existing ordinary exclusion handling deduplicates the constraint. This is metadata-driven, with no hard-coded solver branch for these course codes.

This change enforces duplicate enrollment/credit. Automatic substitution of one code into every code-specific or prefix-specific program elective pool remains a separate identity/allocation connection to implement and test; no unverified program-pool rewrite was added here. Both current gened memberships remain Faith.

A scan for explicit cross-listed wording in current undergraduate course descriptions found these two reciprocal records only. That is a narrow source scan, not proof that no other dual-code identities exist.

## Validation

Rust workspace tests and WASM build pass. All **63 QA/WASM/HiGHS tests pass**, including all sixteen EXSC major contexts, full permission waiver, exclusion of minor-only contexts, all three one-credit ENTR courses without action flags, provisional CRIM permission, identical prior requirements on both cross-listed codes, and duplicate prevention for planned/accepted histories with course rules both enabled and disabled. Editor diagnostics pass. No new visual browser interaction was performed.
