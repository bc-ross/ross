# Accepted incoming credit and transfer research

[Rebuild index](../REBUILD.md) · [Confirmed decisions](./decisions.md) · [Questions and explicit deferrals](./questions.md)

Current scope: incoming courses already have accepted BC equivalents and origin tags. Broader ingestion/conversion discussion below is research for later integration, not work to implement equivalency determination now. Residency is [deferred](./questions.md#questions-explicitly-deferred-by-the-owner).

## Transfer research

### Research follow-up: transfer evidence and credit precision

Sources: [Transfer Admission Policies](https://coursecatalog.benedictine.edu/undergraduate-transfer-policies/) and [Academic Regulations](https://coursecatalog.benedictine.edu/academic-regulations-procedures/).

Verified published distinctions:

- Acceptance of transfer credits toward the degree is separate from departmental approval to use them for major/minor requirements. A subject-elective transfer award is not automatically a specific BC course equivalence or a program-elective approval.
- Transfer awards require a C– or better under the general published rule. Ordinary external grades do not enter BC GPA; Acadeum course-sharing has a stated exception. Preserve the origin mechanism and the applicable GPA treatment.
- Quarter-system credit is converted to semester credit by dividing by 1.5. Preserve the original units, accepted semester-credit amount, and conversion evidence; no unapproved rounding policy.
- Transfer ceilings are published as 64 credits from two-year institutions and 98 total. Store institution type separately from course code.
- Upper-division transfer credit requires a four-year institution and comparability to a BC upper-division course. An external course's number alone is insufficient.
- Degree residency wording conflicts across the two pages; this question is explicitly deferred as D1 above. The transfer page's gened summary also differs from the detailed gened table. Neither summary overrides owner-confirmed pathway rules.

Design implications, not additional academic rules:

1. Keep **origin mechanism** (college coursework, AP, IB, CLEP, placement) separate from the institution or transcript on which credit appears. The transcript institution alone cannot establish eligibility for the 60-credit reduced-gened threshold.
2. Represent accepted awards independently of source attempts. A registrar may grant a specific equivalent, subject-elective credit, or a block award; do not force every award into a fabricated BC course ID.
3. Track degree-credit acceptance, gened acceptance, major/minor approval, upper-division credit, residency credit, and GPA participation as distinct sourced properties. Do not infer one from another.
4. Credits need a precise representation supporting accepted fractional semester credits. The old integer-only credit shape is insufficient if accepted conversions are fractional. Choose an exact numeric representation later; count the registrar's accepted amount rather than inventing a rounding rule.
5. Store the subset eligible for the owner's reduced-gened threshold separately from total accepted degree credits. Reuse the accepted amount only once even if it has several requirement allocations.

The published 30-upper-division-credit transfer rule remains a separate unresolved policy from the owner's reduced-gened trigger. No automatic change to its associate-degree condition has been inferred.
