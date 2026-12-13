import {rankSearch,searchExcerpt} from './search-core.mjs';
const input=document.querySelector('#search'),status=document.querySelector('#search-status'),results=document.querySelector('#search-results'),scope=document.querySelector('#search-scope'),clear=document.querySelector('#search-clear');
const element=(tag,text,className)=>{const x=document.createElement(tag);if(text!=null)x.textContent=text;if(className)x.className=className;return x;};
const kinds={language:'Language handbook',learning:'Learning & guides',reference:'Reference',rfc:'RFC'};
const params=new URLSearchParams(location.search);
input.value=(params.get('q')??'').slice(0,200);
if(Object.hasOwn(kinds,params.get('scope')))scope.value=params.get('scope');
function remember(){const q=new URLSearchParams();if(input.value.trim())q.set('q',input.value.trim());if(scope.value!=='all')q.set('scope',scope.value);history.replaceState(null,'',location.pathname+(q.size?'?'+q:''));}
try {
  const response=await fetch('/search-index.json');if(!response.ok)throw Error('Search index unavailable');
  const entries=await response.json();if(!Array.isArray(entries))throw Error('Invalid index');
  const data=entries.filter(d=>typeof d.url==='string'&&/^\/(?:docs|guides|learn)\/[a-z0-9._%/-]+\/$/i.test(d.url)&&!d.url.includes('..')&&typeof d.title==='string'&&typeof d.text==='string').map(d=>({...d,heading:d.title+' '+d.path,body:d.text.toLowerCase()}));
  function show(){
    const query=input.value.trim(),ranked=rankSearch(data,query,scope.value);results.replaceChildren();clear.disabled=!query;
    status.textContent=query?`${ranked.length} result${ranked.length===1?'':'s'}${ranked.length>50?' (first 50 shown)':''}`:`${data.length} documents indexed. Choose a suggestion or enter a search term.`;
    const fragment=document.createDocumentFragment();
    for(const {d} of ranked.slice(0,50)){
      const link=element('a',null,'search-result');link.href=d.url;
      const div=element('div');div.append(element('small',kinds[d.kind]??d.path,'result-kind'),element('strong',d.title),element('p',d.description),element('p',searchExcerpt(d,query),'result-excerpt'));link.append(div,element('span','↗','result-arrow'));fragment.append(link);
    }
    if(query&&!ranked.length){const empty=element('div',null,'search-empty');empty.append(element('h2','No matching results'),element('p','Try fewer words, a language keyword, or the All documentation filter.'));fragment.append(empty);}
    results.append(fragment);
  }
  const update=()=>{remember();show();};
  input.disabled=false;scope.disabled=false;input.addEventListener('input',update);scope.addEventListener('change',update);clear.addEventListener('click',()=>{input.value='';update();input.focus();});
  for(const button of document.querySelectorAll('[data-query]')){button.disabled=false;button.addEventListener('click',()=>{input.value=button.dataset.query;scope.value='all';update();input.focus();});}
  document.addEventListener('keydown',event=>{
    if(event.key==='Escape'&&document.activeElement===input){input.value='';update();return;}
    if(event.key!=='ArrowDown'&&event.key!=='ArrowUp')return;
    const links=[...results.querySelectorAll('a.search-result')],i=links.indexOf(document.activeElement);
    if(document.activeElement===input&&event.key==='ArrowDown'&&links.length){event.preventDefault();links[0].focus();}
    else if(i>=0){event.preventDefault();if(event.key==='ArrowUp'&&i===0)input.focus();else links[Math.max(0,Math.min(links.length-1,i+(event.key==='ArrowDown'?1:-1)))].focus();}
  });
  show();
} catch {status.textContent='Search unavailable. Browse the documentation instead.';}
