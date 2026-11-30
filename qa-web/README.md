# ROSS browser QA workbench

Incomplete local QA/QC prototype. Catalog expansion is paused while this workbench is evaluated. This is not a student-facing degree planner or a complete graduation audit.

[Gened coverage and source-reviewed metadata](./gened-coverage.md) records the newly connected rules, QA availability gaps, and verification results.

Build with `cargo build --target wasm32-unknown-unknown --offline`, then run `node qa-web/server.mjs` from the project root. Open http://127.0.0.1:4173. The server only serves an allowlist of static assets on localhost; Rust compilation, HiGHS solving and independent witness auditing run in browser WASM, inside a cancellable worker. No solving API, external CDN or student-data upload is used.

Select multiple programs, adjust future semester count and per-semester academic maxima, mark accepted history and explicit test exemptions, exclude candidates, or lock selected courses to a future term. Export/import JSON to reproduce cases. Inputs changed during solving invalidate that result. Imported results must be solved and audited again.

Select native languages first; add other native languages as comma-separated text if needed. Native-language selections are retained in exported/imported cases and drive explicit French/Spanish course restrictions. Old API cases without this field retain unknown native-language evidence rather than silently declaring eligibility. Native English alone does not establish an ESL language waiver.

Use “Add reported placement credit” only for placement the student has already earned. Ten incoming-only 1000P/1020P records cover French, Spanish, Greek, Latin and Italian. They have zero credits, satisfy prerequisites for the corresponding course and fulfill the matching Core language level; 1000P plus ordinary 1020 completes the sequence. Rust rejects future enrollment, nonzero credits and non-placement source tags for these records. Future exam planning/automatic award creation remains deferred. Placement records are not auto-seeded as enrollable candidates.

The seed universe uses fixed whole-credit undergraduate source records, reviewed program selection pools, and Core/gened pools. Missing/variable credits are omitted rather than invented; add explicit test candidates in advanced JSON if needed. Repeated-code enrollments are currently rejected. The semester count is explicitly future terms; existing BC semester history is not modeled, unlike the intended production total-BC horizon.

Core, Foundations and Skills/Perspectives are enabled by default. Full-pathway Natural World requires seven credits, two course prefixes and an integrated or separate lab. One Foundation and at most three Skills/Perspectives per course are enforced; Core cannot also satisfy a Foundation. WC requires two distinct course instances. Language progression stays within one language. Explicit lecture/lab gened completion conditions apply even to accepted lecture credits, and reduced geneds do not waive them.

Mark whether the student transferred to BC from another college, and classify accepted courses by source: `college`, `bc`, `ap`, `ib`, `clep`, `placement`, or `unknown`. Reduced geneds apply automatically only at >=60 accepted college-earned transfer credits with the transfer checkbox checked; BC-earned and exam credits do not count. Unknown sources that could change the pathway cause an error. The worker compares all four reduced alternatives (Faith/PI crossed with GP/first-semester language), retaining the best audited objective tuple. Both pathways retain Fitness.

Reviewed course enrollment rules are enabled by default. The candidate universe recursively includes prerequisite and corequisite alternatives; explicit course exclusions survive that expansion. Accepted courses do not trigger re-enrollment of their prerequisites. Standing uses credits earned before the proposed term, including exempt credits: sophomore 30, ordinary junior 62, transfer junior 60, senior 94. ACCT-4200 provisionally requires senior standing for all eligible students (deferred question D12).

This remains a partial course-rule audit. Unsupported source clauses, missing course references and missing readiness/placement facts are reported as selected-course coverage gaps; a result is optimal only for the connected rules. Advanced context-facts JSON supplies explicit Boolean facts for QA, not institutional approval. Offerings, complete source-based overload exemptions, non-course language proficiency/placement, residency and degree completion remain incomplete. Candidates are provisionally available in future terms unless locked or explicitly unavailable. Advanced JSON permits explicit dependency/exemption inputs, which are not catalog policy.

Internal availability: Honors-restricted courses will unlock through Honors Program selection once non-major programs are supported. No internal exclusion message is shown in the UI. Florence is explicitly deferred (D11); accepted introductory Italian remains eligible language evidence. Physics pairings are PHYS-2000/PHYS-2101 and PHYS-2010/PHYS-2111. Catalog typos are corrected directly without an alias layer. Raw catalog evidence is preserved. Review other source admission, native-speaker and course conditions separately.

Objectives are additional credits, then academic peak, then the existing experimental deviation metric. The UI shows audited allocations and threshold shortfalls without filler. It does not perform upper-division completion capacity search, course-removal optimality classification or automatic replacement analysis. Tile colors identify ordinary versus explicitly exempt test input only, not required versus swappable status.

Suggested QA: two overlapping minors; same-subject major/minor rejection; accepted history; exclusion infeasibility; permission toggle; semester locking; lower chosen maxima; explicit prerequisite/corequisite JSON; import/export; cancel during solving. Never interpret a passing restricted-model audit as proof of a valid real degree schedule.

Validation on November 28, 2026: the actual browser worker loaded both WASM engines and generated/audited Accounting minor + Finance minor at 36 additional credits with a six-credit academic peak over eight future semesters. Six automated tests against the actual Rust WASM binary and HiGHS verify shared allocation, accepted history reducing the optimum to 33 credits, a future-term lock, insufficient capacity, tampered witness rejection, prerequisite/corequisite timing, incompatible declarations and missing dependency errors. Rust boundary tests also cover alias duplicates and source catalog output. Run `npm run qa:build` before `npm run qa:test` so the test binary matches source.

Known performance boundary: original profiles and unrestricted elective pools currently seed the full fixed-credit candidate universe. Larger cases can reach the 20-second limit per optimization stage; cancellation restarts the worker. A timeout is not proof of infeasibility. Candidate pruning and better diagnostic explanations remain QA work.

If a time limit yields an incumbent that passes the independent Rust audit, the UI may display it explicitly as feasible with **optimality not proven**. No timed-out result is described as a minimum-credit schedule. Imported cases from before gened support remain isolated program-only cases until the Include Core and geneds checkbox is enabled; their saved results are never trusted.


## Varsity participation and explicit concurrent enrollment

The varsity checkbox supplies `varsitySport` (boolean, default false). Future EXSC-1111 enrollment requires it; generic QA facts cannot override the toggle. Its course-owned overload exemption is provisional (D15), applied before compilation and returned in audited course metadata. Accepted history remains accepted. Import/export preserves the toggle.

MUSC-4201 uses the reusable `same` timing primitive for a qualifying choir in its exact term. Completed history or an earlier future choir does not satisfy that condition. Normal corequisites retain prior-or-same semantics. See [Music pools](../rebuild/programs/music.md#conducting-ensemble-pools-owner-confirmed).

The QA connector preserves fully connected mandatory conjuncts when another conjunct has missing evidence, and reports unresolved portions as coverage gaps. This is still incomplete-rule QA, not a complete enrollment audit. OR branches are never split into mandatory independent rules.


## Calendar context and advanced placement

The first-future-semester selector supplies `startSeason` (`fall` or `spring`, default `fall`). Alternating spring/final-term facts derive from that value and the chosen future horizon; generic QA facts cannot override them. GRDN-3900 uses spring AND not final term. This is independent of credit standing. The QA horizon remains future-only; total-BC-semester/history integration is still incomplete.

Accepted-placement choices now include FREN-2010P, SPAN-2010P and LATN-1030P (13 incoming-only zero-credit records total). These are not future enrollments. Their prerequisite equivalents are course-owned metadata. Selecting a higher P award automatically includes lower catalog-declared P awards in the same language (1020P includes 1000P; 2010P includes both). Lower awards supply Core fulfillment. Ordinary earned courses do not imply placement awards.
