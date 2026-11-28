# Music: applied-course numbering research

Sources: [Music department policies](https://coursecatalog.benedictine.edu/courses-instruction/music/) and [MUSC course descriptions](https://coursecatalog.benedictine.edu/course-descriptions/musc/), consulted for the 2026-2027 research. This is a partial music profile, not a complete degree transcription.

## Verified observations

The descriptions contain 20 instrument/voice titles with 1-2-credit offerings: Flute, Oboe, Bassoon, Clarinet, Saxophone, Trumpet, French Horn, Trombone, Euphonium, Tuba, Percussion, Guitar, Harp, Violin, Viola, Violoncello, String Bass, Piano, Organ, and Voice.

Many codes represent successive study in the same instrument. The complete published flute prerequisite chain is:

`MUSC-1401 -> MUSC-1411 -> MUSC-2401 -> MUSC-2411 -> MUSC-3401 -> MUSC-3411 -> MUSC-4401 -> MUSC-4411`

Each arrow means the next course explicitly requires the previous course. All eight are titled Flute, carry 1-2 credits, and are offered both Fall and Spring. They are not fixed Fall/Spring course codes. The first description contains NULL rather than substantive prose; that is missing description data, not an academic rule.

Piano similarly begins MUSC-1801 followed by MUSC-1811, whose published prerequisite is MUSC-1801. Other instruments' prerequisite chains must be checked individually before encoding them; do not generate prerequisite rules solely from number patterns. The apparent Bassoon grid has no MUSC-4451 entry in the fetched descriptions; do not invent that course.

Department policy states:

- BA Music students take 1-2 applied credits per semester on their primary instrument; secondary instrument study may be 1 credit.
- Bachelor of Music Education students take 2 applied credits per semester on their primary instrument; secondary instrument study may be 1 credit per semester.
- Applied students have end-of-semester assessment: recital participation for non-majors, jury examination for majors.

Ensembles are separate records. For example, MUSC-1300, MUSC-1301, and MUSC-2300 are all titled Schola Corvorum, each 1 credit, both Fall and Spring; the fetched descriptions give the same SATB-choir description and do not explain advancement between these codes. Do not transfer the applied flute prerequisite chain to ensembles.

## Owner-confirmed progression and credits

- Students progress through the course sequence independently of class standing. A junior beginning flute starts at MUSC-1401.
- Non-majors always take 1 credit of applied music.
- Ensembles progress the same way as lessons; each ensemble functions as its own instrument/sequence. Track progress separately for each ensemble and instrument. This owner confirmation supplies progression semantics that the ensemble descriptions omit; do not fabricate explicit catalog prerequisite statements.
- Practice hours and lesson-duration details are outside this planner's scope. Do not model practice-hour requirements.
- Same-code repeatability, advancement after an unsuccessful enrollment, and any placement exceptions have not been established by this clarification; do not invent policies for those cases.

## Data-model implications, not new academic rules

Keep the individual catalog code, instrument/voice or ensemble identity, sequence position, credit options, prerequisite expression, and offering evidence. Track each sequence independently of student class standing. Preserve actual selected credits on each enrollment and enforce the confirmed 1-credit rule for non-majors' applied study. Link to the [confirmed load rules](../decisions.md); never mark the entire MUSC prefix overload-exempt merely because applied music and ensembles are exempt categories.
