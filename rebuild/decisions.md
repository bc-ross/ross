# Confirmed decisions and project scope

[Rebuild index](../REBUILD.md) · [Confirmed decisions](./decisions.md) · [Questions and explicit deferrals](./questions.md)

This is the authoritative record of owner-confirmed rules. Catalog statements, design proposals, and unanswered questions in other documents do not silently override it.

## Project rules and current scope

Latest course clarifications: GPA requirements are verification flags without collecting GPA. ART-3090's department-major group is Art BA, Art Education BA, Graphic Design BA and Art BA with Art Therapy specialization. CHEM-4903 course completion fulfills OC/VC without a separate presentation flag or evidence. See the correction log in [REBUILD.md](../REBUILD.md).

BIOL-2242/2243 career-interest wording is internal review only, with no solver restriction or student-facing message for now. FINC-4920 requires Finance/Accounting major status and junior-or-higher standing alongside its two listed course prerequisites. These are owner-confirmed current implementation directions.

Business clarifications: MGMT-3660/4660 use MGMT-2250 AND (BUSI-2650 OR MATH-1220). School of Business majors are Accounting, Finance (including Banking specialization), International Business, Management and Marketing, all BA. Faculty recommendations in that school follow instructor-permission handling. These are owner-confirmed; Economics is not part of that major group.

Chemistry/Engineering clarifications: CHEM-1210 requires prior CHEM-1200 and CHEM-1201, minimum C in both; CHEM-3510's CHEM-3511 corequisite applies to Chemistry/Biochemistry majors. CENG-4850 and CENG-4870 each require CSCI-2300 or ENGR-2000, plus their other listed prerequisites in conjunction. Exact expressions are logged in [REBUILD.md](../REBUILD.md).

Engineering continuation: the Engineering major group means Chemical, Civil, Electrical and Mechanical Engineering. ENGR-2310 requires ENGR-2300 AND (ENGR-2000 OR CIVL-2000); ENGR-3600 requires (ENGR-3300 OR CENG-3300) AND (ENGR-3250 OR CENG-3250). ENGR-1001 requires prior MATH-1020 OR any MATH course strictly above MATH-1120, with no inferred placement-only route.

Latest prerequisite clarification: MENG-3180 requires prior ENGR-1520; ENGL-4140/4200's junior/senior-level wording imposes no standing restriction. The confirmed mixed Philosophy clause means PHIL-2010 AND (PHIL-2100 OR PHIL-2310). PHIL-3820 requires PHIL-2100 OR PHIL-2310, with PHIL-2010 arising recursively only on the PHIL-2310 branch. PHIL-3810 was an incidental code slip and stays unchanged.

Implementation/review workflow: collect department questions and confirmations in bundles, then implement and validate once per bundle. Do not rebuild for every individual answer; owner explicitly requested this workflow.

- **Ask whenever a rule is uncertain. Never invent a workaround, silently resolve a conflict, or treat missing information as permission.** This is the project owner's chief rule.
- First build an accurate, expressive catalog and student-data model. Optimize only after its semantics are established.
- Cover every major, minor, specialization, course, prerequisite, corequisite, and general education requirement in the target edition.
- **Undergraduate scope only. Graduate programs are excluded**, per the owner. Indexed graduate course entries do not imply graduate-program coverage. A graduate-numbered course explicitly listed as an undergraduate program option remains a source reference to review, not authorization to model its graduate program.
- Programs of distinction, Fellows, and Honors program requirements are **deferred**, pending faculty clarification. Preserve room for later extension. Great Books program-completion requirements are also pending scope clarification. Their individual courses can still appear in majors, minors, or gened eligibility lists.
- A student chooses their planning horizon: six, eight, nine, or another number of semesters. Suggested eight-semester plans are not graduation requirements or a fixed solver horizon.
- Students may arrive with any courses already fulfilled. Preserve the source and nature of fulfillment, rather than representing everything as an indistinguishable course in semester zero.
- Every applicable gened requirement must be satisfied. Conditional substitutions and exemptions must be explicitly supported by a confirmed policy or individual approval.
- Eventual target: a single browser webapp with a WASM engine. HiGHS WASM is the current tested candidate in the QA prototype; a final production optimizer commitment remains open.

## Decisions confirmed by the project owner

Language placement clarification: accepted 1000P/1020P records carry zero credits, substitute for corresponding 1000/1020 prerequisites and fulfill the corresponding Core language level. 1000P followed by ordinary 1020 suffices for the sequence. Supply them only when the student reports already receiving placement. Automatic future placement exam handling is a later extension. Collect native languages through a multiselect at the start and use them for explicit native-speaker restrictions; do not infer an ESL waiver from native-language data alone.

These decisions supersede earlier tentative discussion. They must remain distinguishable from statements found on the website.

| Topic | Confirmed rule |
| --- | --- |
| Catalog | Use 2026–2027 for the first complete dataset. |
| Physical Fitness | One approved fitness class is a separate Core requirement, additional to Wellness for Life. |
| Transfer fitness | Physical Fitness also applies to the reduced transfer gened pathway. |
| Natural World discipline | Distinguish disciplines by course prefix. The Natural World detail page independently confirms this. |
| Electives within one major | A course may satisfy only one elective requirement within that major. |
| Electives across majors | One course may satisfy an elective in each of two different majors. |
| Required courses versus electives | Within a major, electives are always additional to its required courses. A required course in one major may satisfy an elective in another major. |
| Core versus Foundations | Core courses cannot also satisfy Foundations, owner confirmed. Preserve this allocation restriction explicitly. PHIL-2100 and PHIL-2310 are not Foundation-eligible in the current category inventory; neither should acquire Philosophical Inquiry eligibility merely because its prefix is PHIL. |
| Philosophy of Nature credit exclusion | PHIL-2100 and PHIL-2310 cannot both be taken for credit, confirmed by owner and both course descriptions. This is a credit exclusion, not merely an alternative for Core fulfillment. |
| Philosophy substitution | PHIL-2310 can always replace PHIL-2100, owner confirmed, including the reduced transfer pathway. The reduced table's omission does not forbid the substitution. |
| Language progression | Accepted first-semester transfer credit carries forward; a full-pathway student then needs only the second-semester course in that language. First-semester credits in two different languages do not combine to meet second-semester competence: the student must finish one language through the required level. |
| Minor electives | Same internal rules as majors: additional to required courses, with each course filling only one elective requirement within that minor. |
| Mathematics minor alternatives | If both MATH-2500 and MATH-2550 are completed, one satisfies the required alternative and the unused option may count toward additional electives. The later general default below supersedes the earlier Math-only scope. |
| Unused required options — latest general default | Unused options may count toward additional unspecified electives by default when eligible for that pool, unless explicitly excluded. The option actually allocated to the required choice cannot also fill that program's elective. |
| MATH-1020 restriction | Order-dependent: a student may receive credit for MATH-1020 first, then take higher mathematics later. Prior completed mathematics above MATH-1120 prevents later MATH-1020 credit. Do not encode as a global mutual exclusion. |
| Statistics credit exclusion | Students can receive credit for only one of BUSI-2650 and MATH-1220, independent of order. |
| MATH-2550 approval | Instructor permission, using the confirmed default permission assumption, required-action flag, and exclusion toggle. |
| Mathematics BA programming alternative | An eligible CSCI-2300 selection is valid at its actual 3 credits; no filler credit is required to match the printed total assuming 4-credit CSCI-1140. |
| Elective credit thresholds | Stated elective credit amounts are minimums; exceeding them is allowed. Eligible courses and all distribution requirements still apply. |
| Prerequisite timing | Must be completed previously; same-semester enrollment does not satisfy a prerequisite. |
| Corequisite timing | May be completed previously or taken in the same semester. |
| Incoming equivalencies | A separate future ROSS component will determine equivalencies. At this planning stage, incoming courses are already accepted and supplied under the proper BC equivalent code, tagged with origin mechanism such as college-earned, AP, IB, or CLEP. Do not implement equivalency matching here. |
| Uncertain offerings | Include discretionary/infrequent offerings by default, flag them in the UI, and provide a toggle to remove them from planning. Inclusion is a planning assumption, not a confirmed offering. |
| Instructor/chair permission | Include courses assuming needed permission will be granted, flag the outstanding action and its reason in the UI, and provide a toggle to remove reliance on unconfirmed permission. Do not record actual permission as granted merely because planning assumes it. |
| Conditional permission | Preserve and evaluate the exact condition. If permission is unnecessary once a student has junior standing, require/flag it only when the student does not meet that alternative at the planned term. This example illustrates the owner's instruction, not a newly assigned rule for any specific course. |
| Standing alternative at planned term | For chair permission OR junior standing, a course planned when the student has senior standing needs no permission flag. Evaluate the satisfied alternative at the planned term; do not flag merely because the student is currently below junior standing. |
| Student grades | Do not collect or record student grades in the current planner. Preserve catalog minimum-grade requirements and show the required grade as a UI note/flag on the relevant prerequisite relationship. Do not claim a grade was verified or fabricate a grade. |
| Course load | 12 total credits is a full-time status threshold to flag, not an enforced planning minimum. Default maximum 18 non-exempt ("academic") credits remains enforced. Exempt credits may always be added above that maximum without enabling overload. |
| Research overload exemption | All Psychology, Mathematics, and science research courses are overload-exempt, owner confirmed. This includes all 13 identified courses in the [research inventory](./science-research.md). Exempt credits still count toward total credits and the full-time minimum. |
| Per-semester overload maximum | When overload is enabled for a semester, the student chooses its maximum academic credits. ROSS imposes no additional upper cap. Exempt credits may still be added above the chosen academic maximum. This planning choice does not establish institutional approval. |
| Summer | Explicitly deferred by the owner; see D3 in the deferred-questions section. |
| Sharing across programs | Courses may count toward different programs, excluding the program itself / its associated major and subject to explicit program-specific prohibitions. Owner confirmed this general sharing permission; do not remove published exceptions. |
| Major/minor combinations | A student cannot earn both a major and a minor in the same subject. |
| BA/BS combinations | A student cannot earn both a BA and a BS in the same subject. This does not resolve combinations of related but differently named subjects. |
| Elective and gened | A course may satisfy both an elective and an eligible gened requirement. Gened allocation limits still apply. |
| Reduced transfer geneds | Apply automatically when the student transferred to BC from another college AND has **at least 60** qualifying college-earned transfer credits. |
| Credit sources excluded from that 60 | AP, IB, CLEP, and placement credit. Keep these sources distinguishable from college-earned transfer credit. |
| Associate's degree | **Irrelevant to pathway selection.** An associate's checkbox alone must not trigger reduced geneds. This is the owner's final correction, replacing earlier messages. |
| Reduced pathway perspective | Global Perspective OR Foreign Language is the correct alternative. |
| Reduced pathway language | Foreign Language requires only first-semester proficiency, not the full pathway's second-semester proficiency. |
| Reduced pathway Natural World | A single eligible 3–4-credit course suffices. No lab or two-prefix requirement. |
| Distinction programs | Defer their requirements until the owner has spoken with faculty. |
| Graduate programs | Exclude from the rebuild's current scope. |

The catalog also describes an associate-degree eligibility route. The owner's final instruction above deliberately defines the application's route without it. Preserve this discrepancy as provenance, not an accidental omission.

## Compact plans, audit warnings, and UI flexibility

Latest owner clarification supersedes any earlier enforced 12-credit floor or degree-credit minimum in planning proposals.

- Optimize for the fewest additional credits needed to fulfill the selected programs and applicable geneds, leaving space for students to choose their own extra courses. Do not insert filler to reach 128 total credits, 12 credits each semester, or 40 upper-division credits.
- Retain those institutional thresholds in the audit and flag shortfalls. A compact plan is not automatically a graduation-complete plan.
- Rearranging planned courses is allowed. Spread courses across semesters to make loads even where possible, after minimizing needed credits; do not add credits merely to balance loads. Balance academic/non-exempt credits only; exempt credits do not affect the balancing objective. The exact mathematical measure of unevenness is not yet selected.
- Upper-division completion capacity must consider valid rearrangements, not only gaps in the displayed arrangement. A less even arrangement is allowed when it makes room for the additional upper-division electives. Prerequisites, corequisites, offerings, and chosen semester maxima still apply.
- An upper-division credit shortfall alone is a warning. Raise an error only if there is insufficient room to add the missing 3000+ elective credits within each semester's chosen academic maximum (18 by default, student-selected when overload is enabled). Owner explicitly confirmed using the chosen maximum. Preserve the separately unresolved catalog transfer exception to the upper-division threshold.
- UI colors must express optimization flexibility, separately from catalog required/elective labels. A course is credit-essential in the owner's UI sense if excluding it increases the minimum needed credits. Distinguish courses with alternative choices that preserve that minimum. Evaluate across the whole selected plan, including prerequisite chains and permitted sharing, rather than comparing isolated course credit values.
- Students may choose a higher-credit alternative even when a displayed course preserves the optimum; communicate the credit consequence rather than prohibit the choice.
- No equal-credit replacement and no feasible replacement are different outcomes. Do not present a course with no feasible replacement as merely costing extra credits. Exact UI names/colors remain design work.

## Confirmations received during the documentation split (earlier rules)

These are the latest owner decisions and supersede earlier unresolved wording in the preserved research.

| Topic | Owner-confirmed rule |
| --- | --- |
| Reduced geneds and course conditions | Course-specific prerequisite, corequisite, and gened-completion rules still apply. “No lab required” removes the reduced pathway's general lab requirement; it does not waive an individual course's lab condition. |
| Associated major / subject | “Associated major” means the same name/subject, not merely related disciplines or shared coursework. BA Physics, BS Physics, and Physics minor are mutually exclusive. Chemistry plus Biochemistry is still the separately unanswered combination question. |
| Provisional elective eligibility | Internships, comprehensive-exam-review courses, and research courses may count provisionally when they satisfy the program's elective-pool criteria. Keep a follow-up flag for this group. |
| Existing allocation restrictions still apply | Provisional course-type eligibility does not permit reusing a required course as an elective within the same major/minor, filling two elective requirements with one course within that program, or ignoring an explicit program exclusion. |

Examples discussed: CSCI-4790 (internship), CSCI-4900 (exam review), and PHYS-4910 (Physics & Astronomy Research). These examples do not imply that every program accepts every listed course. Exact subject/level, credit, approval, and program-specific rules still apply.

## Already-earned AP scope

- **Subsequently deferred as D6:** AP exam conversion and Transferology/TES integration are extensions for later. The earlier AP request was for already-earned pre-college credit, not future exams. Current planning continues to consume already-accepted BC equivalents with source tags.
- Defer CLEP and other non-AP exam-equivalency expansion as D5. Existing accepted-equivalent inputs and their origin tags remain supported.
- Transferology integration is an investigation request, not confirmation of access or a change to the accepted-equivalency boundary. See [AP and equivalency research](./ap-and-equivalency.md).

## Applied music and ensemble progression

- Progress through each instrument's sequence independently of class standing: a junior beginning flute starts at MUSC-1401.
- Non-majors always take 1 credit of applied music.
- Ensembles function like lessons, each ensemble as its own instrument/sequence; progress is tracked separately for each instrument and ensemble.
- Ignore practice hours for planning; they are outside scope. See the [music research](./programs/music.md) for catalog evidence and remaining exceptional-case uncertainties.

## Special Topics identity and planning horizon (confirmed rules)

- Every Special Topics enrollment is a separate course instance, even when enrollments share a catalog code. Distinct eligible enrollments may fill separate elective selections; retain topic/attempt identity instead of deduplicating by course code. Published repeat-enrollment conditions and explicit program restrictions remain applicable.
- A selected six/eight/nine-semester horizon is the **total number of semesters at BC**, not additional future semesters and not semesters spent at a previous institution. A current BC student supplies their existing BC coursework, including freshman-year history, as part of that total. Preserve term history so completed BC terms consume the selected horizon.

## Journalism, Chemical Engineering, and Secondary Education

- Journalism BA requires any two eligible practicums, including two one-credit Yearbook courses. No separate three-credit minimum; do not add filler to match the printed totals. The 15-credit elective requirement and maximum of one outside elective remain separate.
- Chemical Engineering BS has no additional CENG elective requirement. Retain the listed fixed courses and the three-credit advanced Chemistry elective using unused CHEM-3000+ courses.
- Secondary Education is entirely shelved by owner instruction; see D10 in [explicit deferrals](./questions.md). Preserve source evidence, but do not enable the unresolved program or assume placement rules.

## Latest catalog corrections and pool confirmations

- **NULL credits and zero credits are interchangeable**, owner confirmed. Literal NULL is zero in operative normalization. This supersedes earlier NULL-credit uncertainty. Absent, malformed, variable, or unrepresentable values remain distinct and must not silently become zero.
- **MKTG-3100 Principles of Marketing means MKTG-2100** everywhere in operative rules and input normalization. Owner authorized the correction and requested future follow-up D9. Published snapshots/transcriptions retain the typo as provenance.
- **MTKG means MKTG**, owner confirmed; normalize the prefix in operative rules and input metadata.
- **Electrical Engineering Math/Science elective:** one class for the PHYS alternative, not combined smaller classes. The explicitly listed CHEM-1210+1211 sequence remains one complete alternative alongside MATH-2550.
- **EVCA elective:** any listed EVCA course of three or more credits, or THEO-3960 American Catholic History. Selected required courses cannot be reused within the program.
- **Psychology preparation:** all eight PSYC-4901 through PSYC-4908 sessions are eligible; any four required. The prose's “seven” is superseded.

## Art studio pool

- Owner confirmed: other ART classes count as studio courses, excluding **ART-2410**, **ART-3210**, art history, seminars, art therapy, and art education courses. Preserve these exclusions explicitly rather than equating studio eligibility with the ART prefix alone.
- This is a studio-pool decision; the separately listed required art-history choice remains required and eligible for that requirement.
- Source sharing restriction awaiting owner discussion: the [Art minor catalog page](https://coursecatalog.benedictine.edu/courses-instruction/art-design/art-minor/) states: “At least 50% of the credit hours for the minor must come from courses that are not fulfilling a student’s major requirements.”

## Physics BA additional electives and English seminar repeats

- Owner confirmed Physics BA additional electives may use any **unused PHYS course numbered 3000 or above**, or the approved substitutions. Do not infer ASTR eligibility for this selection from earlier catalog prose; owner specifically said PHYS.
- Owner confirmed additional ENGL-4910 enrollments count toward English BA additional electives. Keep each enrollment as a separate instance. The enrollment assigned to the required seminar cannot also satisfy the additional-elective pool.

## Physics minor provisional scope

- The two additional upper-level departmental courses currently use **PHYS main lecture courses only**. Research and standalone labs do not count toward these two selections. This does not remove the minor's explicitly required laboratory courses or change research eligibility elsewhere.
- Whether ASTR courses qualify is explicitly deferred as D7 in the [question register](./questions.md). Do not infer permanent ASTR ineligibility from the current provisional PHYS-only scope.

## Chemistry course corrections

- CHEM-3511 (Biochemistry II Lab) requires prior completion of **CHEM-3500 (Biochemistry I) AND CHEM-3501 (Biochemistry I Lab)**. Retain the catalog's C-or-better requirement for both as a grade note/flag; student grades are not collected.
- **CHEM-4980 is allowed in Chemistry BS's advanced elective pool.** The owner identified its omission as a catalog typo. Preserve the published omission as source history, not as an operative exclusion.

## Physics lab-code correction (owner confirmed)

Owner confirms the catalog contains Physics lab typos. Correct all project text directly: PHYS-2000 pairs with PHYS-2101, and PHYS-2010 pairs with PHYS-2111. No legacy alias handling or user-facing discrepancy warning. The PHYS-2000 QA block is removed; this question is resolved.

## Honors eligibility and Florence scope

Florence is explicitly deferred (D11). Keep its implementation questions in the single deferral register; no internal Florence availability warning is needed in the UI.

Honors-restricted courses should be unlocked internally by selection of Honors Program once non-major program support is added. Do not expose internal Honors-context exclusion messages or add a separate eligibility checkbox. This does not resume the deferred Honors curriculum research (D2) or fabricate an Honors declaration now.

## Course-owned gened data

Owner directs that courses declare their gened fulfillments instead of maintaining a separate authoritative list of courses for each gened. Course records now own gened memberships; the Rust build generates reverse indexes from those records. Global category requirements and sharing limits stay separate. Source snapshots remain evidence, not a second independently edited operative membership database. Additions to the course records update the reverse index on rebuild.

## Standing and ACCT-4200

Owner confirms junior standing at 60 credits for transfer students. Published ordinary thresholds are sophomore 30, junior 62, senior 94. Standing is separate from the reduced-gened pathway trigger.

ACCT-4200 provisionally requires senior standing for all eligible Accounting majors and Finance majors/minors, plus its listed prior courses ACCT-2090 and FINC-3100. Revisit the source wording as explicitly deferred D12. Do not treat the provisional interpretation as a permanent institutional clarification.
# Owner course corrections — November 28, 2026

- BIOL-3312 requires prior CHEM-1210, BIOL-1121 and BIOL-1122. Minimum C applies only to the two Biology prerequisites.
- BIOL-3345 requires BIOL-1121 in place of the published BIOL-2212 typo. Minimum C applies only to CHEM-1210, not the Biology prerequisites (subsequent owner clarification).
- Keep every confusing catalog instance marked for later internal review, including wording whose operative interpretation the owner has resolved. The course coverage register retains unresolved clauses; the supplementary internal review register flags multi-course minimum-grade scope candidates without inventing their interpretation.
- Remove ARCH-3100 and ARCH-3101 entirely: owner identifies both as retired, unavailable relics. ARCH-3101 was already absent from the saved inventory; ARCH-3100 has been removed from both the normalized inventory and saved extraction.

## General solver improvements only (owner, 2026-11-28)

The owner explicitly requires general solver architecture and formulation improvements informed by concrete test cases. Do not add program-combination-specific solver branches, hardcoded schedules, or case-specific workarounds. Academic differences must come from the documented catalog/owner rules. Performance benefits may vary across cases; do not claim a universal speedup from one benchmark.

## Psychology prerequisite clarification (owner, 2026-11-28)

- PSYC-4012: (PSYC-2731 OR PSYC-3901) AND ((Psychology major AND junior-or-higher standing) OR instructor permission). Instructor permission can waive major and standing only; it does not waive the prior-course requirement.
- PSYC-4820: (PSYC-1000 OR SOCI-1000) AND junior-or-higher standing. Standing applies to both alternatives.
- Yearbook practicum senior-year timing is explicitly deferred as D14 in the single question register. No provisional interpretation was authorized.

PSYC-3152 owner clarification: PSYC-2010 AND (PSYC-3901 OR instructor permission). Permission waives PSYC-3901 only; prior PSYC-2010 is mandatory. Authored course record updated; ambiguous source wording retained for internal review.

## Music / Exercise Science / permission scope clarifications

- Audition is permission with extra steps: use the existing permission assumption, action flag and toggle; identify the audition in the reason.
- EXSC-3366 and EXSC-3380: (BIOL-2242 AND BIOL-2243) OR EXSC-2240, prior-only.
- MUSC-1011 and MUSC-2010 Music-major concurrent-study recommendations belong in Markdown only, outside the solver; explicit catalog prerequisites/corequisites still apply. See [Music notes](programs/music.md).
- DANC-2020: DANC-1010 AND (DANC-2055 OR instructor permission). Permission waives only DANC-2055.
- CHEM-3150: CHEM-1210 AND MATH-1350 AND (PHYS-2110 OR instructor permission). Permission waives only PHYS-2110.
- THTR-2210: THTR-1150 AND (THTR-2800 OR instructor permission). Permission waives only THTR-2800; the missing THTR-2800 catalog record is a separate unresolved data question.

## Latest activity and conducting clarifications

- EXSC-1111 future planning requires explicit `varsitySport: true` from the student toggle. No permission assumption or generic context-fact override may substitute for that report. Accepted history remains accepted. Overload exemption is provisionally true, deferred D15. The catalog once-in-college statement remains; duplicate course codes are already rejected in the current QA boundary.
- DANC-3010: ignore competency-testing/observation prose for planning; retain the listed course prerequisites.
- MUSC-4200 and MUSC-4201 ensemble pools are confirmed in [Music notes](programs/music.md#conducting-ensemble-pools-owner-confirmed). Instrumental Conducting uses normal prior-or-same timing; Choral Conducting requires a same-semester choir.
- Theatre prerequisite-code typo corrected literally throughout the project. All affected records now use THTR-2800; no alias layer.

## Language placement and graduation-calendar clarification

- Owner generalizes placement records: any language prerequisite explicitly replaceable by placement gets a zero-credit, incoming-only P equivalent. The audit adds FREN-2010P, SPAN-2010P and LATN-1030P; existing ten awards remain. Accepted P satisfies any prerequisite reference to its associated code. No automatic lower-level awards, speculative exams or earned credits. Whether FREN-2010P/SPAN-2010P independently satisfy Core is still an explicit question. LATN-1030P follows the existing LATN-1030 Core classification.
- SPAN-4710 and SPAN-4720: Spanish, Foreign Language, International Studies or International Business majors OR minors. The full group supersedes the narrower prose.
- GRDN-3900 latest rule: must take in spring, never the final planned semester. This supersedes all earlier no-seniors wording. A fall-start 7- or 8-term plan permits semester 6; a 9-term plan permits semester 6 or 8, with earlier eligible springs also allowed. Earned-credit standing is irrelevant.
- Calendar facts derive from the chosen future horizon and first future term (Fall/Spring), not user-entered boolean facts. This is a general context mechanism; there is no program-specific solver branch. Continuing-student total-BC-history/horizon integration remains outside the prototype boundary.

### Accepted placement award progression (owner confirmed)

QA selecting an accepted higher P award automatically includes lower catalog-declared P awards in that language: 1020P includes 1000P, and 2010P includes both. These remain zero-credit accepted placement records, never future enrollments. Ordinary courses do not imply P awards. Lower awards supply Core fulfillment. This applies to the placement picker, candidate JSON and imported QA cases; normalization is idempotent. Implementation: [placement helper](../qa-web/placement.mjs).

### GNST and Theatre owner clarification

GNST-3110 requires junior standing AND instructor permission; permission does not waive standing. THTR-3110/3120/4110/4120 lead production assignment is internal stage-play administration: no solver condition or action flag. Preserve the separate six-hour Production Arts program obligation. Five pending records resolved; undergraduate needs-review queue now 81, reviewed-owner 144. This supersedes pending-question wording in earlier checkpoints.

## Resolved owner clarifications: course review batch

- **RESOLVED:** MENG-4830 only requires MENG-3240 prior/same OR instructor permission; no major/field restriction.
- **RESOLVED:** Applicable obsolete Great Books subject prefixes are corrected to GRBK throughout the project. GRBK-3750 requires any one of prior GRBK-1750, GRBK-2750, GRBK-2850.
- **RESOLVED:** BIOL-3370 and BIOL-4476 require minimum C in BOTH BIOL-1121 and BIOL-1122, not in CHEM-2200. Other Biology grade scopes remain separate questions.
- **RESOLVED:** ART-4901 requires senior credit standing AND prior ART-4900. MUSC-4997 requires senior credit standing.
- **RESOLVED:** NURS-1100 minimum age 16 is Markdown-only information; solver ignores it, without a verification flag.

Details and Education concurrency/admission findings: [batch notes](./courses/education-and-owner-clarifications.md).

### Biology exclusion and provisional grade scope

## Manual audit and provisional Biology decisions
Owner confirms BIOL-1107 excludes Biology BS, Biology Education, Molecular and Cell Biology, Biochemistry BA/BS, Athletic Health Care, Nursing, all Exercise Science BA specializations and Strength and Conditioning. Psychology remains eligible; the restriction is on majors, not minors alone.

Owner explicitly marks the nine Chemistry-only minimum-C Biology interpretations as provisional: BIOL-3347/3353/3355, BIOL-3354/3380, BIOL-3360/4410/4475/4484. The associated Biology prerequisites remain mandatory without an inferred minimum grade. Other unresolved Biology clauses are not generalized. See [full manual audit](./courses/manual-audit-first-subjects.md).

### Confirmed eligibility, internal administration and cross-listing

EXSC-3365 accepts all sixteen matching saved Education/Coaching/Health-PE major profiles OR full instructor permission waiver. ENTR-2241/3241/4241 are normal one-credit classes; advisor credit assignment is internal, without condition/action flag. CRIM-4780 provisionally requires instructor permission only; Business wording explicitly deferred as D16. ECON-3260 and THEO-3260 both require prior THEO-1100 and cannot both be taken/credited, including accepted history. Each further cross-listed pair must be confirmed with the owner; no automatic inference from prose.

[Full major list and implementation limits](./courses/confirmed-crosslisting-and-education-eligibility.md).

### Owner follow-up: Art and remaining Biology grade scope

- ART-3900: junior standing is NOT mandatory; junior-year language is descriptive.
- ART-4457: Art Education major status AND permission are mandatory; permission does not waive the major restriction.
- BIOL-3313: minimum C in all three prior prerequisites, BIOL-1121, CHEM-1210 and BIOL-1122.
- BIOL-3346: minimum C only in CHEM-1210; BIOL-3310 remains required.
- BIOL-4482: minimum C only in CHEM-2200; BIOL-3305 remains required.

These five answers are confirmed, distinct from the nine previously provisional Biology interpretations. Confusing source wording remains in internal review; no student grades are collected. Five pending records resolved: undergraduate needs-review is now 34; no-cue remains 416. WASM rebuild and both focused actual WASM/HiGHS regressions pass. The suite now contains 65 tests; the full 63-test run was the preceding batch and was not repeated for this targeted follow-up.

### General Studies, History and language-related manual review

Read 100 remaining no-cue descriptions: 72 source-reviewed, eight missed/context clauses exposed, twenty bare or deferred records retained as unverified. Owner confirms HIST-2000 History major/minor OR permission; LATN-4590/4600 prior LATN-1020 AND permission; FREN-3500 one credit, subsequently locked with Florence (D11). GRBK-1550/1750 may both earn credit; GNST-1800 OC is not inherited by its subsequent codes. GRBK-2850 inline/structured gened discrepancy retained without changing memberships.

[Detailed review](./courses/manual-audit-general-studies-history-languages.md).

### Final owner follow-up and verification

FREN-3500 is one credit and deferred with Florence (D11), with future enrollment locked. GNST-3000 and introductory ITAL-1000/1020 are likewise future-locked under D11; GNST-3200 is future-locked under Summer deferral D3. Accepted credit remains usable. GNST-4795 requires instructor permission only and retains zero credits. JOUR-3399 is deleted from catalog and saved extraction at owner direction. No new approval authority, course replacement or Summer/Florence planning behavior was invented.

Current inventory: 1,658 records, including 1,563 undergraduate records (1,550 source descriptions plus 13 incoming placement awards) and 95 graduate evidence records. Saved extraction contains 1,646 courses. Undergraduate review queues: 34 needs-review, 336 no-condition-cue; gened memberships remain 530. Earlier checkpoint counts are historical.

Verification: WASM build, Rust workspace tests and all 69 QA tests pass (including actual Rust WASM/HiGHS regressions). The removed placeholder required updating both inventory assertions. No browser visual verification was performed.

### Remaining undergraduate source pass completed

Read the remaining 336 scan-only descriptions and 34 existing review records, and separately checked all remaining category-condition evidence. Undergraduate scan-only count is now zero. Every one of 327 gened-bearing undergraduate records has a separate condition-review disposition; 530 memberships remain unchanged pending five source discrepancies. New and owner-confirmed rules cover 40 ensemble permission variants, Hebrew/Organ prerequisites, Education major/admission/concurrency boundaries, an Athletic Health Care corequisite, ESL Director alternatives and Theatre administration. Blank Music lessons are intentional, owner confirmed. Twelve normalized Marketing references corrected under the existing MKTG-2100 decision.

Current undergraduate statuses: 693 source-reviewed, 472 explicit-clause reviewed, 227 owner-reviewed, 12 provisional, 46 existing-reviewed, 113 needs-review. The 113 now explicitly include 62 insufficient/administrative-only descriptions and 51 source questions, deferrals or implementation/reference gaps; they are no longer hidden in the scan-only queue. Fourteen distinct absent prerequisite codes affect nineteen records and await owner identification. Do not invent replacements. Graduate evidence is excluded.

All 75 QA tests, Rust workspace tests and the WASM build pass. [Full source-pass ledger, exact remaining issues and gened discrepancies](./courses/remaining-source-pass.md). Earlier counts are historical.

### Missing prerequisite codes: owner chunk 1

Owner confirms the following normalized prerequisite corrections. Original source prose remains evidence; no alias courses or global equivalencies introduced.

| Course | Old reference | Correct prerequisite | Status |
| --- | --- | --- | --- |
| ECON-4130 | MATH-2110 | MATH-1220 | Confirmed |
| ECON-4140 | ECON-2110 | ECON-2100 | Confirmed |
| FINC-3300 | ECON-2900 | ECON-2090 | PROVISIONAL; revisit |
| MGMT-2550 | BUSI-1550 | MGMT-1550 | Confirmed |
| MGMT-4730 | BUSI-4500 | MGMT-4500 | Confirmed |
| ENGL-3260 | ENGL-1030 | HONR-1030 | Confirmed |

ECON-4130 retains ECON-3100 AND (BUSI-2650 OR MATH-1220) AND senior standing. ECON-4140 retains ECON-2090 AND ECON-2100. FINC-3300 retains FINC-3100 AND provisionally ECON-2090. ENGL-3260 retains ENGL-1010 OR HONR-1030. All are prior-only. FINC-3300 is an active provisional review item, not an explicitly deferred question.

Six missing-reference records resolved: thirteen records still reference eight distinct absent codes. Undergraduate needs-review now 107; owner-reviewed 232; provisional 13. Source-reviewed 693, explicit-clause reviewed 472, existing-reviewed 46 unchanged. Earlier ledger counts are historical.

Verification for chunk 1: WASM rebuild and all eight course-record tests pass. Full QA was not repeated for these six data corrections.

### Missing prerequisite codes: owner chunk 2

- ATHC-3361 and ATHC-3362: replace prior EXSC-2210 with prior EXSC-2211 (First Aid & Basic Life Support). All other prerequisites remain.
- EENG-4210: remove obsolete EENG-3090 corequisite entirely, no replacement. Only prior EENG-3210 remains. No EENG-3090 course record exists or is created.
- ENTR-4900: replace prior ENTR-4110 with prior ENTR-4100 (Social Entrepreneurship); retain ENTR-3100, ENTR-3110 and ENTR-3120.

These are owner-confirmed, not provisional. Original source wording remains evidence. Four missing-reference records resolved: nine records still reference five distinct absent codes. Undergraduate needs-review now 103; owner-reviewed 236; provisional 13 (including FINC-3300); source-reviewed 693, explicit-clause reviewed 472 and existing-reviewed 46 unchanged. Earlier ledger counts are historical.

### Missing prerequisites: chunk 3 and MILS correction

- LATN-3190 requires prior LATN-1020, replacing absent LATN-3000; owner confirmed.
- MGMT-4450 requires prior MGMT-4440, replacing MGMT-3450; owner confirmed. MGMT-4440 itself is absent from both course records and saved extraction. Its title, credits, offering and enrollment conditions still need evidence. No fabricated record or fallback substituted.
- Owner RETRACTS the proposed MILS-3480 to MILS-3440 replacement. MILS-4040 keeps prior MILS-3480 and its existing MILS-1000 prior-or-same corequisite.
- Added MILS-3480 Leading People II from owner screenshot: 3 credits, every Spring, University of Kansas location. Prior MILS-3440 mandatory. Appropriate leadership lab mandatory in the SAME semester; lab code is not identified, remains unresolved. No extra junior/senior standing inferred from descriptive audience wording.
- Thus the recursive chain is MILS-4040 -> prior MILS-3480 -> prior MILS-3440. Missing lab identity on the new course remains a coverage gap, not a waiver or an invented lab-code pool.

Evidence: owner-supplied screenshot codex-clipboard-a61cbbf5-ea58-4974-8fdb-d77c2d9b3bf9.png; title, description, requisite text, offering and location transcribed into the course record with attachment provenance. No source URL was supplied. Saved extraction remains unchanged: this is supplemental owner evidence, not a claim that the old extraction contained the course. Inventory now 1,659 records, 1,564 undergraduate (1,550 catalog descriptions, one supplemental screenshot course, thirteen incoming placement awards), 95 graduate evidence. Gened memberships unchanged at 530.

Seven records still reference three absent codes: MGMT-4440, MUSC-1000 and MUSC-1001. MILS-3480 no longer counts as an absent course; its explicit lab requirement remains unresolved. Earlier counts are historical.

### Leadership Laboratory deferral and MGMT-4440 provenance

Owner explicitly defers Military Science Leadership Laboratory requirements: D17 in the single deferral register. Affected course records: MILS-1440, MILS-1480, MILS-2840, MILS-2880, MILS-3440, MILS-3480, MILS-4040, MILS-4080. Former normalized lab companion conditions and unresolved lab wording are retained in deferred_conditions, outside active solver requirements/action flags. MILS-1480 keeps prior MILS-1440; MILS-4040 keeps prior MILS-3480; MILS-4080 keeps prior MILS-4040. MILS-3480 keeps prior MILS-3440. The distinct Army Leadership Practicum reciprocal conditions are unchanged. Leadership Laboratory course records remain catalog evidence; no deletion or invented replacement. This supersedes the earlier unresolved-lab question and previous lab-coverage-gap test expectation.

MGMT-4440 originated in the owner's correction of MGMT-3450 for MGMT-4450. It was not found in either authoritative course records or saved catalog extraction. The owner-corrected prerequisite is retained, with the missing target record explicitly unresolved. No claim was made that a catalog page supplied MGMT-4440.

### MGMT-4450 excluded by owner

Owner directs dropping MGMT-4450 Business Plan Development from future solver enrollment, suspecting it is a relic. This is an owner exclusion, not independent confirmation of retirement and not a new institutional rule. The existing course-owned availability guard blocks it even when course-rule/gened switches are disabled. Already-earned credit remains accepted. No program slice currently references this course.

Retain its source information: 3 credits, offered at department discretion, published MGMT-3450 prerequisite, owner correction to MGMT-4440 (missing). MGMT-4440 is now archived prerequisite evidence for an excluded course, not an active request to create a course. Do not fabricate its title, credits or conditions. Course record and saved extraction retained; only future solver eligibility removed.

Only MUSC-1000 and MUSC-1001 remain absent prerequisite codes affecting potentially enrollable courses (six records). Existing broader source gaps and explicit deferrals remain.

### Historical Music codes supplied by owner

Owner quotes an old catalog (edition not supplied): MUSC-1001 Music Theory and Aural Skills I, 3 credits; MUSC-1002 Music Theory and Aural Skills II, 3 credits. These are historical combined courses, not nonexistent inventions. Do not add them as future 2026-27 offerings or assume a one-to-one equivalency.

Current saved records split Theory I (MUSC-1010, 3 credits) from Aural Skills I (MUSC-1020, 1 credit), and Theory II (MUSC-1011, 3 credits) from Aural Skills II (MUSC-1021, 1 credit). Owner has not yet confirmed whether the stale Composition prerequisite MUSC-1001 should become MUSC-1010 alone or the pair MUSC-1010 AND MUSC-1020. Retain its existing alternative MUSC-1011. No change to solver prerequisites or credits from this historical quotation alone. MUSC-1000 in Woodwind Methods remains a separate unidentified reference.

### Historical Music fundamentals code identified

Owner additionally quotes the old catalog: MUSC-1000 Fundamentals of Music Theory and Aural Skills, 2 credits. This identifies Woodwind Methods MUSC-2211's historical MUSC-1000 OR MUSC-1010 prerequisite branch. It is distinct from historical MUSC-1001 (combined Theory/Aural I, 3 credits) and MUSC-1002 (combined Theory/Aural II, 3 credits). Old catalog edition is unspecified.

All three historical titles/credit amounts are owner-supplied evidence. No historical code is added as a future 2026-27 course, mapped automatically to a modern course, or discarded as an assumed typo. Current Composition replacement (1010 alone versus 1010 AND 1020, preserving OR 1011) and Woodwind Methods replacement remain unconfirmed. Earlier references to unidentified MUSC-1000 are superseded as to its historical identity, but not its current solver treatment.

### Modern Music alternative named by owner

Owner states the modern requirement is Music Theory I OR Fundamentals I. Music Theory I is MUSC-1010 in current records. No current course titled Fundamentals I was found in the saved course records, so its current code remains to be identified. Do not invent a code or infer that the historical 2-credit MUSC-1000 is automatically a modern offering. The immediate discussion concerns Woodwind Methods; do not also rewrite the five Composition requirements without confirming their scope. No solver condition changed by this statement while the Fundamentals target code is unresolved.

### Woodwind Methods modern prerequisite resolved

Owner clarifies: use Aural Skills I for the alternative previously described as Fundamentals I. MUSC-2211 Woodwind Methods now requires prior MUSC-1010 (Music Theory I) OR prior MUSC-1020 (Aural Skills I). Either suffices; neither can be taken only concurrently. No extra aural/theory combination, minimum grade, historical equivalency or invented Fundamentals course added. Original MUSC-1000 source wording remains historical evidence.

This resolves Woodwind Methods only. Five Composition records still contain historical MUSC-1001 OR MUSC-1011 and await their current requirement; do not silently apply this Woodwind clarification to them. MGMT-4440 remains archived evidence for the owner-excluded MGMT-4450.

### Composition prerequisite resolved: Aural Skills I OR Music Theory II

Owner confirms MUSC-2002, MUSC-3001, MUSC-3002, MUSC-4001 and MUSC-4002 require prior MUSC-1020 (Aural Skills I) OR prior MUSC-1011 (Music Theory II). Either course independently satisfies the direct prerequisite. No new minimum grade or extra conjunct imposed. Music Theory II retains its own recursive prerequisites (prior MUSC-1010 AND MUSC-1020, C- or better); accepted completed courses remain upstream accepted evidence. MUSC-2001's separately published Music Theory II-only prerequisite is unchanged. Woodwind Methods retains its distinct prior MUSC-1010 OR MUSC-1020 rule.

Historical MUSC-1001 combined-course prose remains as source evidence, not a future course/alias or current prerequisite. All normalized undergraduate enrollment-condition course references now resolve to existing records for courses eligible for future enrollment. The sole remaining absent normalized target is MGMT-4440 on owner-excluded MGMT-4450, retained as archived evidence. This statement covers enrollment-condition references only, not complete program/offerings/graduation-policy enforcement.

### Gened discrepancies: first owner answers

- BIOL-1050 Microbial World: owner confirms NW and SM. Add NW membership; existing SM remains. Whether it supplies the full-pathway lab component is a separate question asked because the saved description does not identify a lab. Do not infer lab status from four credits alone.
- GRBK-2850 Great Books Renaissance World: owner confirms PI, WC and WP. Existing tags are correct; no PC eligibility. Mark both internal discrepancy entries resolved while retaining original conflicting prose.

These confirmations supersede earlier pending membership questions; lab status is not yet answered. Remaining gened discrepancies are GRBK-3750, GRDN-4400 and POLS-2010.

### BIOL-1050 lab confirmation and gened update completed

Owner confirms BIOL-1050 Microbial World includes a lab. It now owns NW AND SM eligibility and natural_world_lab=true. Its integrated lab can satisfy the full Natural World lab component; no separate companion course invented. The full pathway still needs its overall seven-credit/two-prefix distribution; this single four-credit course alone does not complete full-pathway Natural World. Reduced pathway remains one eligible course.

GRBK-2850 PI/WC/WP confirmation is already recorded. Both courses' internal source discrepancies are marked owner-resolved, with original conflicting wording retained. Gened memberships increase from 530 to 531, across the same 327 gened-bearing undergraduate records. Earlier 530 counts are historical.

### Remaining gened discrepancies resolved by owner

- GRBK-3750 Great Books Modern World: PC and WC. No HI membership.
- GRDN-4400 Design for Social Good: PC. Added the missing membership; existing Graphic Design-major/senior entry rules unchanged.
- POLS-2010 Comparative World Government and Politics: PC only. No GP membership.

These answers complete the five identified inline/category-list discrepancy questions, together with BIOL-1050 NW/SM with lab and GRBK-2850 PI/WC/WP. Original conflicting source prose remains evidence; internal review statuses are owner-resolved rather than pending. Memberships now total 532 across 328 gened-bearing undergraduate records; GRDN-4400 gained its first membership. Source extraction remains unchanged as evidence. Earlier counts/questions are historical.

### 2026-11-29: prerequisite pools and explicit PHIL deferral

Owner confirms CIVL-4600 uses the Civil Engineering major's technical-elective pool; this is not any two arbitrary CIVL courses. Saved program source lists CIVL-3550/4140/4160/4210/4320/4440/4510/4530, then appends (or any CIVL-3000+ course) beside the final item. Follow-up asks whether that broadens the entire pool or only the final option. Do not invent its scope. Group design reports/presentations are coursework, not added prerequisites.

PHIL-4800 final literature/fine-arts interpretation is explicitly deferred under D18. Owner provisionally authorizes AE gened courses: prior (PHIL-2100 OR PHIL-2310) AND two distinct prior AE-eligible courses. Eligibility is derived from each course's AE tag, not from whether that course happens to be allocated to AE in the final schedule. No extra AE allocation demanded. The shared generic gened_category selector is materialized before recursive prerequisite closure/binding so new AE-tagged courses enter the pool automatically. Course prerequisites and eligibility conditions still apply to future enrollment. This is an owner-authorized provisional rule, not a catalog conclusion.

### 2026-11-29: Civil technical-elective scope resolved

Owner confirms the any CIVL-3000+ wording broadens the WHOLE technical-elective pool, not only the CIVL-4530 option. CIVL-4600 requires two distinct eligible courses completed beforehand. Pool uses a generic prefix/minimum-number filter over undergraduate course records, excluding the Civil major's fixed required CIVL courses under the previously confirmed rule that electives are additional within a major. No new research/lab exclusion invented. Current eligible pool: CIVL-3550, CIVL-4140, CIVL-4160, CIVL-4210, CIVL-4320, CIVL-4440, CIVL-4510, CIVL-4530.

Excluded fixed required CIVL 3000+ courses from the saved Civil Engineering BS requirements: CIVL-3010, CIVL-3020, CIVL-3120, CIVL-3230, CIVL-3310, CIVL-3510, CIVL-4600, CIVL-4700. In particular the capstone cannot satisfy its own prerequisite. Future CIVL 3000+ courses enter the pool automatically unless recorded as excluded requirements. This connects the capstone prerequisite; Civil Engineering's full program normalization remains separate pending work. Source: saved Civil Engineering program requirements. The prior ambiguity is now resolved; do not re-ask it.

### 2026-11-29: Thesis and Junior Recital standing confirmed

Owner confirms PHIL-4920 Senior Thesis requires Philosophy major AND senior credit standing AND department permission. These are three independent mandatory conjuncts: permission cannot waive major status or standing. Junior-year application prose creates no extra term-relative scheduling gate. Department approval follows normal assumed-permission/action-flag handling.

Owner confirms MUSC-3997 Junior Recital requires junior-or-higher credit standing (including the established transfer junior threshold). Keep its zero-credit amount. No added permission, optionality-based waiver or calendar junior-year rule. Both prior source questions are resolved.


### 2026-11-30: International status and swimming proficiency

Owner confirmed adding an international-student checkbox. ESLG-2930 fulfills language Core when the student reports international status AND a nonempty native-language list excluding English. Missing status/language evidence does not grant fulfillment. This applies to full language Core and the reduced language alternative. Its OC membership and prior ESLG-2040 OR ESL Director permission enrollment condition remain unchanged. The course owns its conditional Core eligibility metadata; it is not a restriction on enrolling in ESLG-2930. QA import/export preserves the checkbox; older cases default false.

Owner confirms EXSC-SWMP is Fitness fulfillment at zero credits. Provisionally accept it only as an already-earned swimming proficiency award, never future enrollment. The QA accepted-award picker includes it with source proficiency, distinct from language placement. Incoming awards cannot be assigned positive credits or future terms; they do not create college-earned transfer credits. Revisit the incoming-only restriction later: this is provisional owner policy, not a catalog conclusion. Original source prose remains recorded. Existing lower-language-placement expansion remains limited to numeric P awards.


### 2026-11-30: Study abroad deferred; comprehensive exam policy checked

Owner explicitly defers SPAN-3500 with all other study abroad. D11 now includes Spanish study-abroad context alongside existing Florence/French deferrals. SPAN-3500 future enrollment is blocked through the existing generic guard even with normalized course rules disabled; accepted one-credit GP remains usable. No approved-study-abroad checkbox is added.

Comprehensive exams: the 2026-27 college-wide policy requires a comprehensive exam OR a department-designated senior project for each major, including each major in a multiple-major plan. It says usually eighth semester, not a mandatory eight-term horizon. [Courses of Instruction](https://coursecatalog.benedictine.edu/courses-instruction/) and [Academic Regulations](https://coursecatalog.benedictine.edu/academic-regulations-procedures/). Chemistry BA explicitly lists CHEM-COMP at zero credits. All 44 undergraduate COMP records currently have zero credits and no normalized prerequisite; their saved descriptions contain no named course prerequisites. CRIM-COMP explicitly says required for graduating seniors, so no blanket claim that every record has no standing/timing issue. Most descriptions are blank. Do not invent a prior course, force term eight, or add COMP on top of a department-designated project without checking that program. Owner's tentative no-prerequisite interpretation is being checked, not treated as blanket final policy.


### 2026-11-30: Comprehensive exam timing confirmed

Owner directs COMP enrollment in fall or spring of the final academic year. All 44 undergraduate COMP records now carry the shared calendar:final-academic-year condition, zero credits, no additional course prerequisites. Academic year is fall/spring, computed from the chosen starting season and horizon; a fall-ending horizon permits its final fall, not the preceding spring from another academic year. Accepted exams remain completed history. No fixed eighth-semester or senior-credit cutoff. The calendar fact cannot be overwritten through QA context facts. Existing program COMP requirements remain in place; mappings for programs currently missing a COMP (including programs with senior-project alternatives) still require separate reconciliation, not guessed codes.


### 2026-11-30: Art and Graphic Design comprehensive replacements

Owner confirms ART-4901 replaces the Art BA comprehensive exam and GRDN-4500 replaces the Graphic Design BA comprehensive exam. Both courses are already fixed program requirements. Recorded the replacement in program notes; no additional COMP requirement, invented course code, or new timing/prerequisite added to these capstones. Remaining five implemented major entries to reconcile: French BA, Spanish BA, non-teaching Social Science BA, and both Evangelization & Catechesis specializations. Theology already has COMP-or-thesis.


### 2026-11-30: Comprehensive reconciliation and coordinated majors

Owner confirms SOSC-COMP. Added it to the implemented non-teaching Social Science BA. Also connected source-confirmed FREN-COMP, SPAN-COMP and EVCA-COMP in both EVCA specializations. Art ART-4901 and Graphic Design GRDN-4500 replacements remain their existing required courses. Theology retains its COMP-or-thesis choice.

Coordinated double majors are NOT fully implemented. The solver can combine independent program requirements and share courses, and its generic ProgramDependency supports required partner majors, but it has no implemented Social Science plus Secondary Education profile or combination-specific requirement adjustments. Current Social Science profile explicitly covers non-teaching only. Secondary Education was explicitly shelved under D10; retain that deferral until owner reopens it. Future combined-program work must represent actual pair-specific requirements, partner selection and separate exam/project requirements from sources/owner confirmation, not assume a simple union is sufficient. Merely collecting Education major context facts for course eligibility is not curriculum implementation.


### 2026-11-30: Owner resolves BME identity and Raven Regiment

Use a standalone Bachelor of Music Education (BME). Owner considers the Music/Secondary Education double-major wording outdated; do not require or award an additional Secondary Education BA for the BME pathway. Keep published BME teacher-education coursework within BME. The former Music credential question is resolved by owner direction, not a pending ambiguity.

Raven Regiment participation counts as varsity-sport participation for the existing Fitness pathway. Fitness CAN be met through that participation; it is not automatically fulfilled by selecting BME, enrolling in an unrelated ensemble, or merely having the BME activity note. The student must report varsity participation to unlock EXSC-1111 under the existing rule. Preserve its provisional overload exemption and D15 review. No new Regiment-specific course code or automatic enrollment inferred. BME foreign-language waiver remains separate.


### 2026-11-30: Optional pilot/topic/internship/co-op selection policy

Owner directs: never automatically schedule pilot, special-topic, internship or cooperative/experiential courses unless explicitly required by the selected program. Recorded required-only automatic selection on 47 undergraduate records identified by reviewed titles, plus INTB-4780 Experiential Learning from the question batch. Existing prerequisites/credits/gened evidence remain unchanged. Accepted history remains usable; an elective-pool listing alone does not make a course explicitly required. QA term locks do not bypass this policy; the dedicated substitution flow is future work. This supersedes automatic use of these optional courses under earlier provisional elective eligibility; D4 eligibility remains available for accepted history and future explicit substitutions.

Future UI: student manually substitutes a concrete special-topic offering with offering year/term, actual credits, approved gened memberships and prerequisites, and solver reoptimizes all resulting requirements. Different enrollments remain distinct instances. Do not attach a particular topic's geneds permanently to every offering of its catalog code, infer eligibility, or silently manufacture a course instance. Preserve catalog-level versus offering-level source/provenance. No such UI or arbitrary gened override implemented now.


### 2026-11-30: Engineering sequence completion and enforcement regression tests

Connected course-owned elective_companion_codes and elective_companion_programs for ENGR-3901/3902. For an engineering elective allocation of either course, the other must be credited somewhere in the plan or accepted history. Reuses generic allocation-presence MIP/audit policy; no course-pair branch in solver. Does not require simultaneous enrollment, prior completion relative to the first course, or allocation of both to one bucket. Existing Engineering-major and junior-standing enrollment conditions remain unchanged. No new elective pool membership is created. Mechanical Engineering already had an equal-allocation companion rule; replaced that stronger rule with completion-presence semantics.

Companion candidates join recursive dependency closure, including when the triggering course is accepted history. Excluded/missing companions leave elective allocation unavailable; they do not silently waive the condition. Other program uses and course enrollment alone are not constrained by an engineering-elective-only rule.

New tests exercise both sequence directions across four Engineering scopes, prior accepted companions, a later-semester companion, unavailable companion infeasibility, independent audit rejection, unrelated program/enrollment-only freedom, and actual Mechanical Engineering attachment. Browser WASM tests check catalog-owned prior prerequisites in Theology, Management and Economics against concurrent placement and corrupted solution witnesses. Further audit-corruption tests remove required Core language/Fitness and NW/WC allocations from a valid plan and require rejection. Existing suite covers nested alternatives, permission scope, native language, placement, credit exclusion, gened sharing, transfer paths and labs; these tests validate implemented rules, not unreviewed/deferred catalog policy.


### 2026-11-30: French native status, Elementary Student Teaching and Latin deferral

Owner confirms FREN-1000 and FREN-1020 unavailable for native French speakers. Existing native:french exclusion already implements this; retain FREN-1020 prior FREN-1000 and accepted-placement equivalents. This clarification does not authorize exam-credit conversions previously deferred.

EDUC-4492 now requires senior credit standing AND instructor permission, per owner. Removes the separate Student Teaching admission fact and undefined teaching-field background condition for this course. Permission cannot waive standing. Normal permission assumptions/action flags/toggle apply. No changes to EDUC-4496 or other Education courses inferred.

LATN-4990 excluded from future enrollment and deferred under D19; retain course/source evidence, actual supplied accepted credits, and original 1-4 variable credit range. No fixed credit fabricated.
