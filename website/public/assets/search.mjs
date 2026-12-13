import {rankSearch} from './search-core.mjs';
const input=document.querySelector('#search'),status=document.querySelector('#search-status'),results=document.querySelector('#search-results');
const element=(tag,text,className)=>{const x=document.createElement(tag);if(text!=null)x.textContent=text;if(className)x.className=className;return x;};
try {
  const response=await fetch('/search-index.json');if(!response.ok)throw Error('Search index unavailable');
  const entries=await response.json();if(!Array.isArray(entries))throw Error('Invalid index');
  // Index is generated from the same commit as the pages. Only local document URLs allowed.
  const data=entries.filter(d=>typeof d.url==='string'&&/^\/(?:docs|guides)\/[a-z0-9._%/-]+\/$/i.test(d.url)&&!d.url.includes('..')).map(d=>({...d,heading:(d.title+' '+d.path).toLowerCase(),body:d.text.toLowerCase()}));
  function show(){
    const query=input.value.trim(),ranked=rankSearch(data,query);results.replaceChildren();
    status.textContent=query?`${ranked.length} results${ranked.length>50?' (first 50 shown)':''}`:`${data.length} documents indexed. Enter a search term.`;
    const fragment=document.createDocumentFragment();
    for(const {d} of ranked.slice(0,50)){
      const link=element('a',null,'rfcrow');link.href=d.url;
      const div=element('div');div.append(element('strong',d.title),element('small',d.path),element('p',d.description));link.append(div,element('span','→'));fragment.append(link);
    }
    results.append(fragment);
  }
  input.disabled=false;input.addEventListener('input',show);show();
} catch {status.textContent='Search unavailable. Browse the documentation instead.';}
