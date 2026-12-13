// Pure helpers: no HTML generation, DOM or network access.
const lower=value=>String(value??'').toLowerCase();
const compact=value=>lower(value).trim().replace(/\s+/g,' ');
export function rankSearch(entries,query,kind='all'){
  const phrase=compact(query), tokens=phrase.split(' ').filter(Boolean);
  if(!tokens.length)return [];
  return entries.filter(d=>kind==='all'||d.kind===kind).map(d=>{
    const title=compact(d.title??d.heading),heading=compact(d.heading??`${d.title} ${d.path}`),body=lower(d.body??d.text),keywords=compact((d.keywords??[]).join(' '));
    if(!tokens.every(t=>heading.includes(t)||keywords.includes(t)||body.includes(t)))return {d,score:0};
    const words=title.split(/[^\p{L}\p{N}@_+]+/u);
    let score=title===phrase?100:title.startsWith(phrase)?45:title.includes(phrase)?20:0;
    score+=tokens.reduce((n,t)=>n+(words.includes(t)?16:heading.includes(t)?8:keywords.includes(t)?6:1),0);
    if(d.kind==='language')score+=4;else if(d.kind==='learning')score+=2;
    return {d,score};
  }).filter(r=>r.score>0).sort((a,b)=>b.score-a.score);
}
export function searchExcerpt(entry,query,max=180){
  const text=String(entry.text??entry.description??'').replace(/```[^\n]*\n?/g,' ').replace(/\s+/g,' ').trim();
  if(!text)return '';
  const token=compact(query).split(' ').find(t=>t&&lower(text).includes(t));
  const index=token?lower(text).indexOf(token):0;
  let start=Math.max(0,index-45);if(start){const next=text.indexOf(' ',start);if(next>=0&&next<index)start=next+1;}
  const end=Math.min(text.length,start+max);
  return (start?'…':'')+text.slice(start,end)+(end<text.length?'…':'');
}
