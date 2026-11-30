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


## Concurrent-study recommendations: documentation only

Owner explicitly directs these recommendations to remain outside the solver:

- MUSC-1011 (Music Theory II): intended Music majors should also take MUSC-1004 (Keyboard II) and MUSC-1021 (Aural Skills II) concurrently. This recommendation does not add corequisites to MUSC-1011. Its explicit prerequisites remain MUSC-1010 AND MUSC-1020, minimum C- in both.
- MUSC-2010 (Music Theory III): Music majors should also enroll in MUSC-2020 (Aural Skills III). This recommendation does not add a corequisite to MUSC-2010. Its explicit prerequisite remains MUSC-1011, minimum C-.

MUSC-1004 separately and explicitly lists MUSC-1011 as a corequisite; that published rule remains operative. The one-way recommendation must not be used to invent the reverse requirement. Minimum grades are verification flags, not collected grades.

## Audition handling

Owner confirms auditions follow instructor-permission planning: assume by default, flag the audition/instructor action, and disallow the assumption when the permission toggle is off. This is connected on 28 Chamber Singers, Harmonia Florentes, Jazz Band and Opera Workshop records across their published levels. It does not fabricate an audition result. No additional gender-classification input or universal sequence rule is inferred from ensemble prose.


## Conducting ensemble pools (owner confirmed)

- MUSC-4200 requires prior MUSC-3201 plus a normal prior-or-same-term ensemble corequisite. Qualifying titles are Wind Ensemble, Symphonic Band, Jazz Band, Chamber Ensemble - Brass, Chamber Ensemble - Woodwinds, Chamber Ensemble - Mixed, Percussion Ensemble, and Orchestra. The owner confirms all five queried additional types; the Brass and Woodwinds chamber titles are the intended brass-band/chamber-winds counterparts. All 64 current course codes for those eight titles are included. No other ensemble title is inferred.
- MUSC-4201 requires prior MUSC-4200 plus a qualifying choir in the exact same semester. Prior or accepted choir credit alone does not suffice. Qualifying titles are Schola Corvorum, Harmonia Florentes, Chamber Singers, St Benedict Singers, St. Scholastica Singers, and Liturgical Choir (48 current codes). The reusable timing primitive `same` expresses this explicit restriction; ordinary corequisites still allow prior or same term.


### 2026-11-30: BME wording correction and Core exceptions

Education overview names Music among Secondary Education content double-major areas; it does NOT explicitly name BME as earning a second Secondary Education BA. Earlier wording that Education calls BME itself a double major overstated the evidence. Do not infer a separate BA declaration/award from that sentence. Music Education remains the published BME credential pending clarification.

The BME program explicitly waives the foreign-language requirement for students seeking certification through that degree. It also states that its activity requirement can be met through Raven Regiment participation. Source: [BME requirements](https://coursecatalog.benedictine.edu/courses-instruction/music/music-education-bme/). These are program-specific Core exceptions to preserve when implementing BME; do not apply the language waiver to all Music BA programs or treat all music ensembles as Fitness. No exact Raven Regiment course-code mapping inferred here. This is documented source policy, not yet connected to the solver because BME is not implemented.


### 2026-11-30: Owner resolves BME identity and Raven Regiment

Use a standalone Bachelor of Music Education (BME). Owner considers the Music/Secondary Education double-major wording outdated; do not require or award an additional Secondary Education BA for the BME pathway. Keep published BME teacher-education coursework within BME. The former Music credential question is resolved by owner direction, not a pending ambiguity.

Raven Regiment participation counts as varsity-sport participation for the existing Fitness pathway. Fitness CAN be met through that participation; it is not automatically fulfilled by selecting BME, enrolling in an unrelated ensemble, or merely having the BME activity note. The student must report varsity participation to unlock EXSC-1111 under the existing rule. Preserve its provisional overload exemption and D15 review. No new Regiment-specific course code or automatic enrollment inferred. BME foreign-language waiver remains separate.
