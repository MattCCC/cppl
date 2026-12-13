export function rankSearch(entries,query){
  const tokens=query.toLowerCase().trim().split(/\s+/).filter(Boolean);if(!tokens.length)return [];
  return entries.map(d=>({d,score:tokens.every(t=>d.heading.includes(t)||d.body.includes(t))?tokens.reduce((n,t)=>n+(d.heading.includes(t)?10:1),0):0})).filter(r=>r.score>0).sort((a,b)=>b.score-a.score);
}
