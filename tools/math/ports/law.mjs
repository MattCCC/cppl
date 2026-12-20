// Lossless declaration lowering. All references are local postorder indices.
// A semantic tag describes a source operation. It never authorizes emitting
// a target operator without checking its carrier, instance and totality.
const tags=new Map();
for(const [kind,names] of Object.entries({
  eq:['Eq','Corelib.Init.Logic.eq:0'], ne:['Ne','Corelib.Init.Logic.not_eq'],
  and:['And','Corelib.Init.Logic.and:0'], or:['Or','Corelib.Init.Logic.or:0'],
  not:['Not','Corelib.Init.Logic.not'], iff:['Iff','Corelib.Init.Logic.iff'],
  exists:['Exists','Corelib.Init.Logic.ex:0'], conditional:['ite','dite'],
  lt:['LT.lt','Corelib.Init.Peano.lt'], le:['LE.le','Corelib.Init.Peano.le:0'],
  gt:['GT.gt'], ge:['GE.ge'], membership:['Membership.mem'], subset:['HasSubset.Subset'],
  add:['HAdd.hAdd','Nat.add','Int.add','mathcomp.boot.ssrnat.addn'],
  sub:['HSub.hSub','Nat.sub','Int.sub','mathcomp.boot.ssrnat.subn'],
  mul:['HMul.hMul','Nat.mul','Int.mul','mathcomp.boot.ssrnat.muln'],
  div:['HDiv.hDiv','Nat.div','Int.ediv'], mod:['HMod.hMod','Nat.mod','Int.emod'],
  tdiv:['Int.tdiv'], tmod:['Int.tmod'], pow:['HPow.hPow'], neg:['Neg.neg'],
  bitAnd:['HAnd.hAnd'], bitOr:['HOr.hOr'], xor:['HXor.hXor'], complement:['Complement.complement'],
  cast:['Nat.cast','Int.cast'], numeral:['OfNat.ofNat'], length:['List.length','Array.size'],
  concat:['HAppend.hAppend','List.append'], index:['GetElem.getElem'], reverse:['List.reverse'],
  union:['Union.union'], inter:['Inter.inter'], sum:['Finset.sum'], product:['Finset.prod'],
  permutation:['List.Perm'], sorted:['List.Sorted'], wellFounded:['WellFounded'],
  natural:['Nat','Corelib.Init.Datatypes.nat:0'], integer:['Int','Corelib.Numbers.BinNums.Z:0'],
  boolean:['Bool','Corelib.Init.Datatypes.bool:0'], predicate:['Prop'],
  list:['List','Corelib.Init.Datatypes.list:0'], set:['Set'], finiteSet:['Finset'],
  array:['Array'], vector:['Vector'], option:['Option'], pair:['Prod'], map:['Std.HashMap','Std.TreeMap']
})) for(const name of names) tags.set(name,kind);
for(const base of ['Stdlib.Arith.PeanoNat.Nat','Stdlib.ZArith.BinInt.Z'])
  for(const kind of ['add','mul','sub','div','modulo','le','lt','ge','gt','pow'])
    tags.set(base+'.'+kind,kind==='modulo'?'mod':kind);


const forms={p:'explicit',h:'implicit',s:'strict',j:'instance',l:'lambda',d:'let',r:'project',
  a:'apply',v:'ref',i:'inductive',k:'constructor',c:'symbol',n:'number',u:'sort',x:'opaque'};
const arities={p:2,h:2,s:2,j:2,l:2,d:3,r:1};
const products=new Set(['explicit','implicit','strict','instance']);
const numeric=s=>{
  if(!/^(0|[1-9][0-9]*)$/.test(s)||!Number.isSafeInteger(+s))throw Error('invalid D1 index');
  return +s;
};
export function bare(s){
  const at=s.lastIndexOf('@[');
  return at<0?s:s.slice(0,at);
}
const roleNames={h:'expects',p:'proposition',t:'type',i:'instance',f:'function',v:'parameter'};
export function lower(syntax,source,origin,roles,sort){
  if(!/^[hptifv]*$/.test(roles)||!['prop','data'].includes(sort))throw Error('unknown binder roles');
  const tokens=syntax.split(' '), nodes=[], stack=[], gaps=new Set();
  const ids=new Map();
  // Intern identical subterms within the same declaration only. Relative
  // references stay relative even when two occurrences share a node.
  for(let i=tokens.length-1;i>=0;i--){
    const t=tokens[i], f=t[0], atom=t.slice(2);
    const kind=t==='unsupported'?'opaque':forms[f];
    if(!kind || (t!=='unsupported' && t[1]!==':'))throw Error('invalid D1 token '+t);
    let count=arities[f]??0;
    if(f==='a')count=1+numeric(atom);
    if(f==='x' && atom.startsWith('unsupported:'))count=numeric(atom.slice(12));
    if(f==='v')numeric(atom);
    if(f==='n' && !/^[0-9]+$/.test(atom))throw Error('invalid numeral');
    if(count>stack.length)throw Error('short D1 tree');
    const parts=[];
    for(let j=0;j<count;j++)parts.push(stack.pop());
    const key=count?t+' '+parts.join(' '):t;
    let id=ids.get(key);
    if(id===undefined){
      let tag='-';
      if(kind==='apply')tag=nodes[parts[0]][2];
      if(f==='i'||f==='k'||f==='c')tag=tags.get(bare(atom))??'foreign';
      if(kind==='opaque')gaps.add(t==='unsupported'?'unsupported':atom.split(':')[0]);
      if(kind==='instance')gaps.add('instance');
      if(kind==='lambda'||kind==='project'||kind==='let')gaps.add(kind);
      if(kind==='sort')gaps.add('universe');
      if(kind==='apply' && nodes[parts[0]][0]==='ref')gaps.add('higher-order');
      id=nodes.length;
      nodes.push([kind,t,tag,...parts]);
      ids.set(key,id);
    }
    stack.push(id);
  }
  if(stack.length!==1)throw Error('trailing D1 syntax');
  const root=stack[0], binders=[];
  let result=root;
  while(products.has(nodes[result][0])){
    const [visibility,token,,domain,next]=nodes[result];

    const role=roleNames[roles[binders.length]];

    binders.push([role,token,domain]);
    result=next;
  }
  if(source!=='lean' && origin==='external')gaps.add('external');
  if(binders.length!==roles.length)throw Error('binder count');
  if(sort==='data')gaps.add('data');
  // Opaque Rocq terms may introduce unencoded local binders. Never guess
  // their scope. Compare the exact syntax on re-emission instead.
  const walk=[[root,0]];
  let index=0;
  while(walk.length){
    const [id,depth]=walk.pop(), node=nodes[id];
    if(node[1]!==tokens[index++])throw Error('round trip');
    if(node[0]==='ref' && +node[1].slice(2)>=depth){
      if(!gaps.has('unsupported'))throw Error('dangling D1 variable');
      gaps.add('opaque-scope');
    }
    const binds=products.has(node[0])||node[0]==='lambda'||node[0]==='let';
    for(let j=node.length-1;j>=3;j--)walk.push([node[j],depth+Number(binds && j===node.length-1)]);
  }
  if(index!==tokens.length)throw Error('incomplete D1 round trip');
  return {root,binders,result,sort,nodes,gaps:[...gaps].sort()};
}
