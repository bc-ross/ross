# Conversation context and decision history

[Rebuild index](../REBUILD.md) · [Confirmed decisions](./decisions.md) · [Questions and explicit deferrals](./questions.md)

## Purpose and authorization

The original instruction was to understand the existing project without editing it. The owner subsequently authorized a root Markdown research document, this split into linked documents, and then implementation and testing of the rebuild. The owner explicitly permitted replacing the old app. Current work includes a Rust planning kernel, declarative JSON catalog slices, and HiGHS WASM evaluation; these are implemented prototypes, not a completed production webapp. The target remains a ground-up rebuild around a better data structure, eventually packaged into a single WASM webapp. See the [current handoff](./handoff-2026-11-28.md) for implementation status and confidence boundaries.

The owner is the catalog expert and wants questions whenever interpretation is uncertain. Faculty/administration consultation is the owner's follow-up; no messages have been sent to them.

## Superseded discussion worth retaining

- Transfer eligibility briefly included an associate-degree checkbox. The owner's final correction was transfer from another college plus at least 60 qualifying college-earned credits; associate status is irrelevant for gened-pathway selection. Do not resurrect the superseded checkbox logic.
- “Major electives work like major electives” was a typo; the owner explicitly clarified that **minor** electives follow the major rules.
- Missing student grades were initially an open question. The final scope is no grade collection, with sourced minimum-grade notes/flags instead.
- Permission was initially discussed as possibly requiring recorded approval before planning. The final decision allows a flagged assumption by default, with a toggle to remove that reliance.
- Uncertain offering policy was initially open. The final decision allows flagged discretionary/infrequent offerings by default, with a toggle to exclude.
- Summer was initially explored as an optional planning feature. The owner explicitly deferred it; do not implement a remembered tentative design.
- A plain 12–18 credit interpretation was refined: minimum is total credits, maximum is academic/non-exempt credits. Exempt credits can be added above the default or student-chosen academic maximum.
- Internships, exam review, and research were initially unconfirmed elective types. All are now provisionally eligible when the pool permits them, with follow-up D4.

## Research boundaries and confidence

Initial research retrieved program pages and course-description blocks; that is not a complete reviewed catalog. Specific examples and exact pools are preserved in [program research](./programs/overview.md); discovery counts and remaining work are in [coverage](./coverage.md).

The gened check compared 531 structured course/category memberships in both directions across 13 category lists and 61 indexed course-description subject pages. It found agreement after normalizing the documented PC label. This does not establish that course prose, gened-completion conditions, or the website itself are correct.

Before distinction programs were deferred, catalog pages described opportunities/recommendations as well as required courses and participation. No complete faculty-verified requirement set was established. Prior examples included the Angelico beauty seminar, Constitutional recommended track, Freedom course requirements, and Maathai seminar participation. Their exact future rules belong to the deferred faculty review, not current implementation.

## Uncertainty discipline

The latest owner decisions are authoritative for this project. Source-derived observations remain evidence, and design proposals remain proposals. No uncertain recollection is promoted to a rule. Current confirmations and questions arising during the split are recorded in [decisions](./decisions.md#confirmations-received-during-the-documentation-split) and [questions](./questions.md).

A few original status statements became stale as research progressed. They are retained with superseding notes rather than silently lost: gened reconciliation is complete for structured attributes, minor allocation and timing are confirmed, broad provisional elective types are allowed, and transfer-equivalency determination is outside this component.
