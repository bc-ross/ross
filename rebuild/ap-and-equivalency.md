# Already-earned AP credit and future equivalency integration

[Index](../REBUILD.md) · [Transfer boundary](./transfer.md) · [Deferrals](./questions.md#questions-explicitly-deferred-by-the-owner)

## Owner scope

**Latest status: explicitly deferred as D6.** The owner subsequently put this extension on hold to continue core architecture research. The prior request and research below are preserved for later, not active implementation scope. Continue accepting already-approved equivalent courses with their source tags.

Owner requests AP support for already-earned pre-college credit only. Do not suggest future exams as optimization alternatives. CLEP and other non-AP exam-equivalency expansion are deferred; accepted incoming courses with source tags still remain valid planner inputs under the previously confirmed boundary. The separate future equivalency component is still responsible for college-course equivalency determination.

## AP source and model implications

The [BC AP equivalency page](https://www.benedictine.edu/resources/ap-equivalency) explicitly labels its table 2026-2027. It publishes score-dependent awards, multiple-course outputs, and generic elective awards. Preserve score eligibility in AP rules separately from the decision not to collect student course grades. Do not silently assume every reported exam qualifies; determine the exam-score/accepted-award input contract before implementation.

Examples requiring expressive structure: Calculus BC can yield two courses with a separate AB-subscore route; language awards include generic elective codes; Spanish Literature directs students to the department chair. A generic elective award is not automatically a named course, language proficiency, gened allocation, or upper-division award. An unresolved equivalency must not become a free course or zero-credit prerequisite waiver.

Proposed pipeline: already-earned exam evidence -> edition-specific award evaluation -> accepted award/equivalent-course outputs -> ordinary requirement allocation and planning. Preserve one award identity across multiple outputs so credits are not duplicated. Keep AP origin even after expanding equivalent codes; it remains excluded from the 60 college-earned transfer-credit trigger. Exact duplicate/overlapping AP awards need confirmed policy, not additive assumptions.

The published table has been inspected, not fully normalized or reconciled against all catalog course records. Unresolved cases remain questions, not executable rules.

## Transferology / TES feasibility research

CollegeSource documents institutional [TES Web Service API and export/import integration](https://collegesource.com/integrations/) for equivalencies. Its documented Transferology Student Lead API retrieves student information requests, not course-equivalency matches. [Transferology API configuration](https://transferologylab-support.collegesource.com/article/1205-configure-api-access) also describes inbound institutional extractors; these are not proof of a public equivalency lookup API for ROSS.

Recommendation: ask BC which CollegeSource products it uses, where authoritative equivalencies reside, and whether an approved API or export is available to this project. A TES integration or approved equivalency snapshot may be a better adapter than a Transferology lookup. Availability, contract scope, authentication, browser CORS support, and redistribution rights have not been established for BC. CollegeSource's [published service terms](https://collegesource.com/terms-of-use/) require checking the authorized integration route; do not design around scraping their interface.

Keep credentials out of distributed WASM/browser assets. A privileged live API would need a separate trusted integration service unless the vendor provides an appropriate public-client flow. An approved, distributable snapshot could instead preserve local-only planning. Neither route is selected; no account was accessed or vendor contacted.

## Questions to resolve before AP implementation

- Should input be exam plus score/subscore, or an already-approved award? Course grades remain out of scope; exam scores are a separate issue.
- How do overlapping exams/accepted courses avoid duplicate awards, especially English and Calculus routes?
- Which requirement uses are approved for generic AP elective codes, and how should chair-reviewed cases enter as accepted evidence?
- Which institutional CollegeSource product/access or export, if any, can ROSS use? This is a future integration question, not a prerequisite to planning with already-accepted equivalents.
