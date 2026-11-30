# Language, Physics, Graphic Design and related course review

2026-27 catalog. [Course records](../../catalog/2026-27/courses.json) remain authoritative; edits are direct, without correction-replay scripts.

## Batch result

52 previously pending undergraduate source records reviewed. Three owner-defined incoming placement records added. Inventory: 1,551 undergraduate catalog descriptions plus 13 accepted-placement records (1,564 undergraduate records), with 95 graduate evidence records outside scope. Undergraduate needs-review is 138; source-wide needs-review is 170 including graduate evidence. No-condition-cue-found remains a scan result, not reviewed unrestricted admission.

Sources checked against saved descriptions: [French](https://coursecatalog.benedictine.edu/course-descriptions/fren/), [Spanish](https://coursecatalog.benedictine.edu/course-descriptions/span/), [Latin](https://coursecatalog.benedictine.edu/course-descriptions/latn/), [Physics](https://coursecatalog.benedictine.edu/course-descriptions/phys/), [Graphic Design](https://coursecatalog.benedictine.edu/course-descriptions/grdn/), [Philosophy](https://coursecatalog.benedictine.edu/course-descriptions/phil/). Some direct requests encountered JavaScript verification; indexed official content was used where available. No bulk reimport overwrote owner edits. Older PDFs can differ from the 2026-27 HTML and were not used to silently replace current codes or conditions.

## Language placement and eligibility

Owner confirms every language course explicitly replaceable by placement gets an accepted zero-credit P equivalent. The audit of language placement clauses found seven referenced bases: FREN-1020, FREN-2010, GREK-1000, GREK-1020, LATN-1030, SPAN-1020, SPAN-2010. Four already had P equivalents; added FREN-2010P, LATN-1030P and SPAN-2010P. The existing broader ten-record introductory placement set remains.

The new awards are incoming-only, zero credits, and substitute for their associated prerequisite references. Accepted evidence bypasses re-enrollment of the replaced course and its own prerequisite chain. They never become solver-planned exams. Owner subsequently confirmed higher accepted P awards include the lower same-language P awards; QA now automatically includes those lower records. The three new awards have no Foundation/Skills memberships. LATN-1030P retains the corresponding ordinary course's Core-language classification. FREN-2010P and SPAN-2010P include 1000P/1020P; the lower awards supply Core fulfillment, without a separate advanced-P Core effect.

Thirty French, Latin and Spanish course records now connect their explicit placement/prior-course clauses. SPAN-2020 retains its native-Spanish exclusion. SPAN-3800 through SPAN-3805 proficiency-practice descriptions do not create extra admission gates or a sequence between those six codes. Their explicit prior SPAN-2010 requirement remains, with accepted P equivalence available. Published non-counting toward Spanish major/minor remains source evidence; this batch does not broaden elective pools.

Owner confirms SPAN-4710/4720 accept Spanish, Foreign Language, International Studies or International Business majors OR minors. Conflicting narrower prose is retained in internal review. Eligibility-group metadata does not create missing degree curricula or claim every listed declaration is already available in the prototype picker. Variable 1-3 credits remain variable; the regression explicitly chooses 1 credit for its fixture.

FREN-4710/4720 require department approval through ordinary flagged permission handling. No unlisted course prerequisites or majors-only restrictions were invented.

## GRDN-3900: final owner clarification supersedes no-seniors wording

The rule is **spring only AND not the final planned semester**. It is independent of earned-credit standing.

For fall-start plans, semester 6 is eligible in both 7- and 8-term plans. Semester 8 is additionally eligible in a 9-term plan. Earlier qualifying springs remain allowed. A final spring semester is ineligible; a final fall does not make the preceding spring ineligible.

QA now collects the first future term (Fall/Spring). `calendar:spring` and `calendar:final-term` are derived per term from that context and the chosen future horizon, protected from arbitrary QA-fact overrides. The catalog condition is a conjunction of those general facts, without a course-specific solver branch. This does not complete the still-pending total-BC-history/horizon integration. Published study-abroad timing prose remains internal-review evidence; no new study-abroad subsystem was invented.

## Other reviewed rules

- GRDN-3000: retain prior GRDN-2100 AND GRDN-2120; file management/deadlines are coursework.
- GRDN-3240: retain prior GRDN-2120 AND GRDN-3000, plus explicit Photoshop and Illustrator experience facts. No particular substitute course or permission waiver is inferred. Missing facts remain a QA coverage issue; explicit false facts fail the condition. Known mandatory courses remain enforced even when another fact is missing.
- GRDN-4400: Graphic Design major AND senior standing. Inline PC source text does not silently add an authoritative gened membership.
- INST-4790: arrange enrollment/program approval with the department chair, using permission handling. Overseas service describes course activity; no Florence-program membership is inferred.
- NASC-1100: required field trips, virtual surveys and specimen work are coursework, not entry restrictions or proof of a lab designation. Natural World membership unchanged.
- PHIL-4410: (PHIL-2100 OR PHIL-2310) AND PHIL-3250, prior-only.
- PHIL-4550: any one of PHIL-2010, PHIL-2100, PHIL-2310, prior-only. Recursive prerequisites remain attached to whichever course is used.
- PHYS-1200: no formal background required; no course prerequisite was invented. Source retains odd-year fall offering; QA's provisional all-term offering limitation remains disclosed.
- PHYS-2000/2010: algebra-based content and intended audiences do not impose majors-only eligibility. Existing corrected labs, prerequisites/corequisites and gened companion completion are preserved.
- PHYS-4900 through PHYS-4903: required Colloquium for junior/senior Physics/Astronomy majors is a program obligation, not a standing or majors-only entry gate on every record. No sequence inferred; literal NULL is zero credits.
- GNST-2600 and NASC-3100 explicitly require Honors participation. Course eligibility is represented internally by the program fact; Honors curriculum stays deferred. No student-facing special eligibility explanation was added.
- GNST-1500 being required for freshman STEM Fellows does not itself establish Fellows-only or freshman-only admission. Fellows curricula stay deferred.

PHIL-4800's literature/fine-arts pool, PHIL-4920 thesis approval/timing, ESL Director consent and special ESL Core fulfillment, plus the remaining course queue, are unresolved. Explicit deferrals stay in the [single register](../questions.md).

## Validation

Rust data regression checks that every explicit language placement reference has a zero-credit incoming P equivalent. Actual WASM/HiGHS regressions check advanced placement without re-enrollment/earned credits, Spanish minor eligibility, GRDN-3240 known prerequisites versus missing/false software facts, and GRDN-3900 across 7/8/9-term and spring-start plans. Final Rust workspace tests, WASM rebuild, all 43 QA tests, Clippy, editor diagnostics and JavaScript syntax checks pass. The unchanged 96 separate solver comparisons passed in the preceding batch and were not repeated here. No new browser visual test was performed.
