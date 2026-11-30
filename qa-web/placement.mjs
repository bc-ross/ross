// Accepted higher placement awards include the lower awards in that language.
// Only catalog-declared incoming placement records participate; ordinary courses do not.
export function includeLowerPlacementAwards(rows, catalogCourses) {
  const awards = catalogCourses.filter(c => c.incomingOnly && /^[A-Z]+-\d+P$/.test(c.code));
  const result = rows.map(c => ({...c}));
  const present = new Set(result.map(c => c.code));
  for (const row of rows) {
    if (!row.completed || !awards.some(c => c.code === row.code)) continue;
    const [prefix, level] = row.code.split('-');
    for (const award of awards) {
      const [otherPrefix, otherLevel] = award.code.split('-');
      if (otherPrefix !== prefix || parseInt(otherLevel) >= parseInt(level)) continue;
      if (present.has(award.code)) {
        const existing = result.find(c => c.code === award.code);
        Object.assign(existing, {credits:0, completed:true, source:'placement'});
        delete existing.term;
        continue;
      }
      result.push({code:award.code, credits:0, completed:true, source:'placement', exempt:false});
      present.add(award.code);
    }
  }
  return result;
}
