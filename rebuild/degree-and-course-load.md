# Degree rules and course-load accounting

[Rebuild index](../REBUILD.md) · [Confirmed decisions](./decisions.md) · [Questions and explicit deferrals](./questions.md)

Residency interpretation is explicitly [deferred as D1](./questions.md#questions-explicitly-deferred-by-the-owner). Published residency statements below are evidence, not an adopted choice between the conflicting rules. Summer is deferred as D3.

## Degree-level rules beyond geneds

**Latest owner planning policy:** The 128-total-credit and applicable upper-division-credit minimums remain audit requirements, but do not force extra courses into the optimized plan. Flag shortfalls. Likewise, semesters below 12 total credits are flagged, not rejected or filled automatically. An upper-division shortfall becomes an error only when the missing 3000+ elective credits cannot fit within each semester's chosen academic maximum (18 by default, student-selected with overload). See [compact-plan decisions](./decisions.md#compact-plans-audit-warnings-and-ui-flexibility).

Source: [Academic Regulations](https://coursecatalog.benedictine.edu/academic-regulations-procedures/). These must be represented separately from major/gened completion.

- Minimum 128 semester credits in courses numbered 1000 and above. Waivers do not reduce that minimum.
- Normally at least 40 upper-division credits; the published transfer rule reduces this to 30 for its qualifying cohort. Confirm whether the owner's revised gened eligibility trigger should also govern this separate rule before coupling them.
- Minimum 2.0 overall and in majors/minors, with stricter department rules where stated.
- Major comprehensive exam or approved senior project; these can have zero credit and remain required.
- At least 16 of the final 30 credits at BC, subject to the published exceptional approval process.
- Degree application and other administrative milestones need a place in the model.
- Published credit limitations include independent studies, internships, graduate credit applied to an undergraduate degree, and transfer ceilings. Preserve each rule's scope and exceptions during detailed policy transcription.
- Suggested eight-semester completion, or nine for specified engineering programs, is guidance. The student chooses the planning horizon; actual program constraints may make a chosen horizon infeasible.

## Undergraduate course load and overload exemption research

Source: [Academic Regulations — Course Load for Undergraduates](https://coursecatalog.benedictine.edu/academic-regulations-procedures/), with owner-confirmed accounting and controls. Full-time threshold is 12 **total** credits, reported as a warning rather than enforced as a planning floor. Default maximum is 18 **academic/non-exempt** credits, with overload enabled semester by semester. The catalog describes 15–18 as normal.

The published overload exceptions include these **categories**: music ensembles/chorus/band/orchestra/applied music; theatre productions; yearbook/news, athletic-health, and Loomings practica; Cray Entrepreneurship Lab; varsity sport credit; science research; military science. These are not permission to exempt every course in the corresponding department. Course-level membership still needs verified mapping.

It also explicitly lists these **course codes**: ART-4901; EDUC-3324, EDUC-3326; FINC-4991, FINC-4992, FINC-4993, FINC-4994; GNST-1500, GNST-1800 (all sections), GNST-3110, GNST-3333, GNST-3500, GNST-3600; HONR-4950; THEO-4950. HONR program requirements remain deferred, but an exemption rule referencing an individual course remains a catalog fact.

For ordinary overload, the page calls for Registrar/Assistant Registrar permission and gives previous-semester GPA 3.0 and cumulative GPA 2.75 thresholds, plus an appeal route and extra tuition. With no student grades collected, record these as requirements to flag rather than verified GPA eligibility. Enabling a planning toggle does not establish actual approval or waive fees. Exact exemption treatment for permission versus tuition, and credit accounting, must not be silently inferred from the single exception list.

Proposed representation: each course carries a sourced overload-exemption classification (confirmed exempt, confirmed non-exempt, or unresolved), distinct from its earned credits, program eligibility, and availability. Each semester separately records total credits, academic/non-exempt credits, exempt credits, overload enabled, and the student-selected academic maximum where enabled. Summer is deferred as D3.

Owner-confirmed load constraints:

```text
total_credits = academic_credits + exempt_credits
if total_credits < 12: flag_below_full_time  # do not add filler or reject the plan
academic_credits <= (student_max_for_this_semester if overload_enabled else 18)
```

There is no additional ROSS upper cap on the student's chosen academic maximum, and no total-credit ceiling that blocks adding exempt courses on top. Exempt classification still needs course-specific evidence; an unresolved course must not be silently classified. Enabling overload is a planning option, not proof of Registrar permission or GPA eligibility.

Examples confirmed by owner:

- 18 academic credits plus STEM seminar plus two applied-music classes: allowed without enabling overload.
- 10 academic credits plus 2 credits of applied music: 12 total, meeting the full-time minimum.
- With overload enabled and an academic maximum of 21: up to 21 academic credits, plus exempt credits on top. The number 21 is an illustration of a student choice, not a default or institutional cap.
