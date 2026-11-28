# Additional minor course-selection bundle

The [declarative profiles](../../catalog/2026-27/program-slices.json) add 14 minors:
- [accounting-minor](https://coursecatalog.benedictine.edu/courses-instruction/business/accounting-minor/)
- [entrepreneurship-minor](https://coursecatalog.benedictine.edu/courses-instruction/business/entrepreneurship-minor/)
- [sales-minor](https://coursecatalog.benedictine.edu/courses-instruction/business/sales-minor/)
- [astronomy-minor](https://coursecatalog.benedictine.edu/courses-instruction/physics-astronomy/astronomy-minor/)
- [classics-minor](https://coursecatalog.benedictine.edu/courses-instruction/classics/classics-minor/)
- [latin-minor](https://coursecatalog.benedictine.edu/courses-instruction/classics/latin-minor/)
- [criminology-minor](https://coursecatalog.benedictine.edu/courses-instruction/sociology-criminology/criminology-minor/)
- [sociology-minor](https://coursecatalog.benedictine.edu/courses-instruction/sociology-criminology/sociology-minor/)
- [economics-minor](https://coursecatalog.benedictine.edu/courses-instruction/economics/economics-minor/)
- [psychology-minor](https://coursecatalog.benedictine.edu/courses-instruction/psychological-sciences/psychology-minor/)
- [political-science-minor](https://coursecatalog.benedictine.edu/courses-instruction/political-science/political-science-minor/)
- [theology-minor](https://coursecatalog.benedictine.edu/courses-instruction/theology/theology-minor/)
- [philosophy-minor](https://coursecatalog.benedictine.edu/courses-instruction/philosophy/philosophy-minor/)
- [journalism-mass-communications-minor](https://coursecatalog.benedictine.edu/courses-instruction/journalism-mass-communications/journalism-mass-communications-minor/)

These are course-selection slices, not complete credential audits. Fixed courses, alternative pools, additional credits, course counts, and upper-division minima are modeled. Within-program allocations remain disjoint; cross-program reuse is allowed. Eligible unused alternatives may fill additional electives. Theology excludes THEO-2010; Philosophy explicitly allows PHIL-2100/2310; Political Science electives must each have three credits.

Tests use accepted-course history to isolate allocation behavior. They do not certify future enrollment or offerings. SALE fixed-course credits come from program tables because its descriptions are absent from the saved course index. Profile notes retain grade/GPA requirements without verifying grades. Residency remains deferred. Placement does not automatically waive Latin/Greek requirements.

## Second program batch

Added course-selection profiles for Physics, History, French, Spanish, and
Political Economy minors, plus Economics BA. This brings the total to 30 slices
(20 declarative profiles plus the original 10). Profiles link exact source pages.

Physics follows the owner's PHYS-only main-lecture rule, excludes research and
standalone labs, and retains the explicitly required labs. Electronics is a
single integrated four-credit course rather than a standalone lab; Teaching
Methods is explicitly described as a two-hour lecture. Its additional pool
requires at least two courses and six credits. ASTR remains deferred D7.

Economics BA requires three additional listed courses totaling at least nine
credits. Its graduate-school math recommendations remain optional. MATH-1220 is
four credits in both the program table and reviewed course definition.
ECON-COMP zero credits come
from the explicit program table, not the description's NULL value.

History minor has three separate geographic/period selections and six additional
history credits. Introductory surveys are examples rather than an exclusive
elective pool. French and Spanish require twelve additional upper-level credits;
their campus/study-abroad residency wording remains deferred under D1.

## Remaining work

## Third program batch: subset limits

Added Finance minor, Marketing minor, and Theology BA, bringing coverage to 33
course-selection slices (23 declarative plus the original 10). Marketing requires
three listed electives totaling at least nine credits, with at most one from the
listed SALE pool. Theology BA has separate Old Testament, New Testament,
Historical, Ecumenical, Christian Life, and Doctrinal choices; nine additional
credits exclude THEO-2010 and allow at most one EVCA course. It requires either
THEO-COMP or THEO-4950, preserving the zero-credit exam option. Finance minor has
two independent required alternatives. Exact source URLs and notes are in the
[program data](../../catalog/2026-27/program-slices.json).

The kernel now supports an explicit maximum allocated course count from a subset
of a requirement's eligible pool. This is enforced in the independent auditor and
MIP compiler, and checked against the exhaustive oracle. It limits allocations,
not enrollment or sharing with a different program. Three solver fixtures cover
a forced alternative, insufficient eligible alternatives, and a zero subset cap.
Profile tests also check attaching caps after other programs and invalid references.

THEO-3680's PHIL-3670 prerequisite remains a source-backed note pending course-rule
normalization; this addition is not a complete enrollment audit. Grades/GPA and
residency limitations remain as described above. Latest validation: 50 Rust tests,
84 HiGHS WASM comparisons, clippy warnings denied, and Rust WASM build.

## Still pending

- Business Administration minor excludes School of Business majors; model that restriction before enabling it.
- Art studio pool resolved by owner: other ART classes qualify except ART-2410, ART-3210, art history, seminars, art therapy, and art education. The catalog's 50% non-major-sharing restriction is explicitly deferred as D8 in the [question register](../questions.md). Saved source examples: Architecture requires ART-1000/1010; Graphic Design requires multiple ART courses; Classics lists ART-3411 as an option. These examples do not settle the restriction's interpretation.
- Biology minor needs an explicitly reviewed upper-level laboratory pool.
- Physics minor: owner confirmed PHYS main lectures only for the two additional upper-level courses; research and standalone labs excluded. ASTR eligibility is explicitly deferred as D7 in the [question register](../questions.md).
- English minor needs a reviewed literature pool and overlapping subset requirements.
- Marketing minor's at-most-one Sales elective constraint is now implemented; course prerequisites and offerings still need normalization.
- Education needs advisor/chair approval conditions; Writing needs approved writing-intensive special-topic instances.
- Theatre/Dance/Music have existing table/prose or progression questions.

Chemistry course questions remain pending: CHEM-1210's “both” prerequisites; permission grouping in CHEM-3150; major-dependent lab pairing for CHEM-3500/3510; CHEM-3401 enrollment rules; colloquium ordering, senior standing, presentation approval, and overload exemption. No speculative repairs are included.

