# Gened QA wiring and evidence

Core/geneds are enabled by default in the browser QA workbench. This supersedes the initial prototype's program-only scope. See [workbench boundaries](./README.md), [owner decisions](../rebuild/decisions.md), and [gened research](../rebuild/general-education.md).

## Executable coverage

- Accepted 1000P/1020P placement records fulfill the matching Core language level with zero earned credits. 1000P plus regular 1020 is valid; languages remain separate. Awards are incoming-only, never auto-planned or auto-seeded. Native-language input now controls explicit French/Spanish enrollment prohibitions. Automatic ESL proficiency fulfillment still requires separate review; native-language input alone does not establish it.

- Core: composition, introductory Theology, Wellness (with the Nursing-only substitute), Philosophy (2100 or 2310), and Fitness in both pathways. Full language requires second-semester proficiency; reduced language is an alternative to GP and requires first semester only.
- Full Foundations and Skills/Perspectives use the reviewed category pools. One Foundation per course, up to three Skills/Perspectives per course, two WC course fulfillments, and Core/Foundation exclusion remain simultaneous allocation constraints. Sharing with program requirements remains allowed.
- Full NW requires at least seven credits, two course prefixes, and one integrated/separate lab. Reduced NW uses one eligible course and no general lab/prefix requirement.
- Course-specific lecture/lab companions still apply to reduced NW. Allocation-presence checks retain this requirement for accepted lecture history as well as planned courses. Planned pair enrollment is prior-or-same term. A companion must actually be credited; it need not be allocated to the same Foundation.
- Accepted-credit sources and transfer-from-college status determine reduced eligibility automatically. At least 60 accepted college-earned transfer credits qualify. BC-earned, AP, IB, CLEP and placement credits do not qualify. An unknown source that could change the result blocks pathway selection. Associate status is not an input.
- All four reduced alternatives are compared: Faith/PI crossed with GP/first-semester language. Each returned candidate passes the Rust witness audit. Any timed-out optimization stage prevents claiming a proven overall optimum.

## Source-reviewed metadata

These classifications were read from the saved [course-description extraction](../catalog/2026-27/source-extraction.json), not inferred from credit count or neighboring course numbers.

Integrated NW labs: ASTR-1300, ASTR-1400, BIOL-1105, BIOL-1107, BIOL-1121, BIOL-1122, BIOL-2243, PHYS-1100, PHYS-1200. Each description explicitly includes weekly laboratory experiences or a laboratory period.

Separately enrolled NW labs: CHEM-1011, CHEM-1201, CHEM-1211, PHYS-2101, PHYS-2111. Their lectures do not independently fulfill the general lab requirement. Remaining NW source entries are classified as lacking an integrated lab for this distribution. Owner confirms PHYS-2000/PHYS-2101 and PHYS-2010/PHYS-2111. Catalog typos are corrected directly throughout the project; no legacy lab-code alias layer remains.

Explicit companion relationships: CHEM-1010/1011, CHEM-1200/1201, CHEM-1210/1211, PHYS-2100/2101 and PHYS-2110/2111. PHYS-2101 accepts PHYS-2000 or PHYS-2100; PHYS-2111 accepts PHYS-2010 or PHYS-2110, per each lab description. Both directions are required where the descriptions state both directions. These are completion and enrollment conditions, not permission waivers.

Introductory language metadata: FREN-1000/1020; SPAN-1000/1020; LATN-1000 or 1010 and 1020 or 1030; GREK-1000 or 1010 and 1020 or 1030; ITAL-1000/1020. The published Greek 1020 prerequisite specifically uses GREK-1000; Greek 1030 accepts 1000 or 1010. The explicit Greek/Latin credit exclusions between alternative first-semester and alternative second-semester courses are preserved. Introductory Latin/Greek progression also follows the owner's confirmed sequence policy. Accepted introductory Italian is supported; future Italian needs Florence context, which is not supplied here.

Additional explicit source conditions connected in this batch: PHYS-2100 requires MATH-1300 prior or concurrently; PHYS-2110 requires prior PHYS-2100; PSYC-4050 requires prior PSYC-2010; CHEM-1210 requires prior CHEM-1201 with a C-or-better note. The latter's reference to a second prerequisite remains unresolved; no additional prerequisite was invented. Grades are not collected.

## Explicit gaps

HONR-2400 and NASC-3100 stay locked internally until Honors eligibility is connected. Once non-major programs are supported, selecting Honors Program will unlock its restricted courses under the hood; no separate eligibility checkbox or exclusion message is required. Honors curriculum research remains deferred as D2. Florence is explicitly deferred as D11, with planned introductory Italian outside current planning scope and accepted Italian credit supported. Neither internal eligibility explanation is broadcast in the UI. Catalog eligibility evidence is preserved.

Non-course proficiency (including approved ASL/ESL alternatives), other language levels, native-speaker restrictions, many prerequisites/admission restrictions, and course offerings are not fully connected. ENGR-1001's math condition is now owner-confirmed and connected: prior MATH-1020 or any MATH course strictly above MATH-1120. Do not call this a complete enrollment or graduation audit. The existing BC semester history/total-horizon semantics and upper-division completion-capacity search also remain incomplete.

## Verification

Current verification: 12 WASM/HiGHS QA tests pass, including full Core/geneds with two program scopes, automatic transfer-source classification, all four reduced branches, Fitness, required labs for accepted lecture history, recursive prerequisite expansion, exclusions, provisional standing and corrected Physics pairs. The broader suite also passes 65 Rust integration tests and 96 solver comparisons. See the [consolidated review](../rebuild/review-2026-11-28.md).

Historical browser observation: the broad case with 435 candidates returned an independently audited 87-additional-credit feasible schedule containing 13 gened allocation rows and six Core rows. The UI reported optimality **not proven** after a solver time limit; this is not a benchmark minimum or an institutionally valid degree plan. No fresh visual browser inspection was performed during the consolidated review.
