// Typed translation of port-1 products. Binder positions always refer to
// the source telescope. A failed operation invalidates the entire record.
import {bare} from './law.mjs';

const prop='@Prop',nat='@N',integer='@Z';
const carriers=new Map([['c:Int',integer],['c:Nat',nat],['c:Bool','bool'],
  ['i:Corelib.Init.Datatypes.nat:0',nat],['i:Corelib.Numbers.BinNums.Z:0',integer],
  ['i:Corelib.Init.Datatypes.bool:0','bool']]);
const constants=new Map([['c:True',['true',prop]],['c:False',['false',prop]],
  ['i:Corelib.Init.Logic.True:0',['true',prop]],['i:Corelib.Init.Logic.False:0',['false',prop]],
  ['k:Corelib.Init.Datatypes.nat:0:1',['@N(0)',nat]],['k:Corelib.Numbers.BinNums.Z:0:1',['@Z(0)',integer]]]);
const logic=new Map([['c:And','&&'],['c:Or','||'],['c:Iff','<->'],
  ['i:Corelib.Init.Logic.and:0','&&'],['i:Corelib.Init.Logic.or:0','||'],['c:Corelib.Init.Logic.iff','<->']]);
const eq=new Set(['c:Eq','c:Ne','i:Corelib.Init.Logic.eq:0']);
const products=new Set(['explicit','implicit','strict','instance']);
const structures=new Map([['c:LE',['LE','le',prop]],['c:LT',['LT','lt',prop]],
  ['c:Add',['Add','add']],['c:Mul',['Mul','mul']],['c:Sub',['Sub','sub']]]);
const block=(why,id)=>{throw {stage:'translation',why,id}};
const model=(why,id)=>{throw {stage:'model',why,id}};
const sequence=t=>'@Seq<'+t+'>';
const orderTags=new Map([['c:Ordering.lt','Smaller'],['c:Ordering.eq','Same'],['c:Ordering.gt','Greater']]);
const ordering='MathOrdering';
const enumDecl='@inductive MathOrdering { Smaller; Same; Greater; }';
const token=t=>bare(t).slice(2);

export function schema(record,phase){
  const {law:{nodes,binders,result},source,name}=record;
  const env=[],params=[],guards=[],actual=[],prefix=new Set(),features=new Set(),levels=new Map();
  let budget=12000,depth=0,open=false,dynamic=false;
  const raw=i=>nodes[i]?.[1]??'';
  const base=i=>bare(raw(i));
  const resolve=i=>{
    const ref=env.at(-1-Number(raw(i).slice(2)));
    if(!ref)block('scope',i);
    return ref;
  };
  const guard=(i,fn)=>{
    if(--budget<0||++depth>64)throw {stage:'limit',why:'depth-or-size',id:i};
    const out=fn();
    depth--;
    return out;
  };
  function local(binding,fn){
    env.push(binding);
    const out=fn();
    env.pop();
    return out;
  }
  function type(i){
    return guard(i,()=>{
      const [kind,t,,head,a,...rest]=nodes[i];
      if(kind==='ref'){
        const v=resolve(i);
        if(v.role==='type')return v.id;
        block('dependent-type',i);
      }
      if(carriers.has(t))return carriers.get(t);
      if(phase>=1&&t==='c:Ordering'){
        features.add('enum');
        prefix.add(enumDecl);
        return ordering;
      }
      if(phase>=1&&kind==='apply'&&nodes[head][0]==='ref'&&!rest.length){
        const family=resolve(head);
        if(family.index){
          const index=family.index===nat?render(a,nat):type(a);
          return family.id+'('+index+')';
        }
      }
      if(t==='u:0'||t==='u:Prop')return prop;
      if(kind==='apply'&&!rest.length&&['c:List','i:Corelib.Init.Datatypes.list:0'].includes(base(head)))
        return sequence(type(a));
      if(products.has(kind)){
        const domain=type(head),codomain=local({role:'local',ty:domain},()=>type(a));
        return '@Fn<'+domain+','+codomain+'>';
      }
      model(kind==='apply'?'domain-'+token(raw(head)):'domain-'+token(t),i);
    });
  }
  function fn(i){
    const inputs=[];
    const visit=j=>guard(j,()=>{
      const [k,,,arg,body]=nodes[j];
      if(!products.has(k))return type(j);
      const ty=type(arg);
      inputs.push(ty);
      return local({role:'local',ty},()=>visit(body));
    });
    const output=visit(i);
    if(!inputs.length)block('not-function',i);
    return {inputs,output,ty:'@Fn<'+[...inputs,output].join(',')+'>'};
  }
  function render(i,wanted){
    return guard(i,()=>{
      const [kind,t,,head,...args]=nodes[i];
      const [a,b,c,d]=args;
      const demand=(text,ty)=>{
        if(ty!==wanted)block('type-mismatch',i);
        return text;
      };
      const binary=(l,op,r,ty,out=prop)=>demand('('+render(l,ty)+' '+op+' '+render(r,ty)+')',out);
      if(kind==='ref'){
        const v=resolve(i);
        if(v.role==='expects')block('evidence-use',i);
        return demand(v.value??v.id,v.ty);
      }
      if(constants.has(t))return demand(...constants.get(t));
      if(phase>=1&&orderTags.has(t)){
        prefix.add(enumDecl);
        features.add('enum');
        return demand(orderTags.get(t),ordering);
      }
      if(phase>=1&&kind==='let'){
        const ty=type(head),value=render(a,ty);
        features.add('let');
        return local({value,ty},()=>render(b,wanted));
      }
      if(products.has(kind)){
        if(wanted!==prop)block('unsaturated-product',i);
        const id='x'+env.length;
        const domain=nodes[head];
        const premise=(domain[0]==='ref'&&resolve(head).ty===prop)||
          constants.get(domain[1])?.[1]===prop||
          (domain[0]==='apply'&&(logic.has(base(domain[3]))||eq.has(base(domain[3]))||
            base(domain[3])==='c:Not'||(nodes[domain[3]][0]==='ref'&&resolve(domain[3]).output===prop)));
        if(premise){
          const p=render(head,prop);
          return '('+p+' -> '+local({role:'expects'},()=>render(a,prop))+')';
        }
        const ty=type(head);
        return '(forall ('+ty+' '+id+') { '+local({ty,id},()=>render(a,prop))+' })';
      }
      if(kind!=='apply')model(kind+'-'+token(t),i);
      if(nodes[head][0]==='ref'){
        const v=resolve(head);
        if(v.inputs?.length!==args.length)block('variable-arity',i);
        return demand(v.id+'('+args.map((x,j)=>render(x,v.inputs[j])).join(', ')+')',v.output);
      }
      const op=base(head);
      if(phase>=1&&op==='c:id'&&args.length===2){
        prefix.add('@def identity(@Type A,A x) : A = x;');
        features.add('definition');
        const ty=type(a);
        return demand('identity('+ty+', '+render(b,ty)+')',ty);
      }
      if(phase>=1&&op==='c:Ordering.swap'&&args.length===1){
        prefix.add(enumDecl);
        prefix.add('@def reverseOrder(MathOrdering x) : MathOrdering = match (x){ Smaller => Greater, Same => Same, Greater => Smaller };');
        features.add('match');
        return demand('reverseOrder('+render(a,ordering)+')',ordering);
      }
      if(eq.has(op)&&args.length===3){
        const ty=type(a);
        if(ty===prop||ty.startsWith('@Fn<'))block('extensional-equality',i);
        return binary(b,op==='c:Ne'?'!=':'==',c,ty);
      }
      if(logic.has(op)&&args.length===2)return binary(a,logic.get(op),b,prop);
      if(['c:Not','c:Corelib.Init.Logic.not'].includes(op)&&args.length===1)
        return demand('(!'+render(a,prop)+')',prop);
      if(['c:Exists','i:Corelib.Init.Logic.ex:0'].includes(op)&&args.length===2&&nodes[b][0]==='lambda'&&nodes[b][3]===a){
        const ty=type(a),id='x'+env.length;
        return demand('(exists ('+ty+' '+id+') { '+local({ty,id},()=>render(nodes[b][4],prop))+' })',prop);
      }
      if(['c:List.length','c:Corelib.Init.Datatypes.length'].includes(op)&&args.length===2)
        return demand('size('+render(b,sequence(type(a)))+')',nat);
      if(['c:Nat.succ','k:Corelib.Init.Datatypes.nat:0:2'].includes(op)&&args.length===1)
        return demand('('+render(a,nat)+' + @N(1))',nat);
      if(args.length===4&&nodes[b][0]==='ref'){
        const v=resolve(b);
        if(v.projection===op&&type(a)===v.carrier)
          return demand(v.id+'.'+v.field+'('+render(c,v.carrier)+', '+render(d,v.carrier)+')',v.output);
      }
      if(args.length===4&&['c:LE.le','c:LT.lt','c:GE.ge','c:GT.gt'].includes(op)){
        const ty=type(a),cls=op.slice(2,4);
        const instance=ty===nat?'c:inst'+cls+'Nat':ty===integer?'c:Int.inst'+cls+'Int':'';
        if(instance&&raw(b)===instance)return binary(c,({LE:'<=',LT:'<',GT:'>',GE:'>='})[cls],d,ty);
      }
      model('operation-'+token(raw(head)),i);
    });
  }
  function universe(i){
    const level=raw(i).slice(2);
    if(raw(i)==='x:sort')block('rocq-sort',i);
    if(level==='1')return;
    if(nodes[i][0]!=='sort'||!/^[_A-Za-z][_A-Za-z0-9]*(?:\+1)?$/.test(level))block('level-expression',i);
    const [key,increment]=level.split('+');
    const chosen=increment?0:1;
    if(levels.has(key)&&levels.get(key)!==chosen)block('universe-constraint',i);
    levels.set(key,chosen);
  }
  for(const [role,,i] of binders){
    const id='x'+env.length;
    const value={role,id};
    if(role==='expects'){
      guards.push(id+' : '+render(i,prop));
    }else{
      if(role==='type'){
        universe(i);
        value.ty='@Type';
        actual.push(integer);
      }else if(role==='function'){
        const [k,,,arg,body]=nodes[i];
        if(phase>=1&&products.has(k)&&nodes[body][0]==='sort'&&raw(body)!=='u:0'&&raw(body)!=='u:Prop'){
          universe(body);
          if(nodes[arg][0]==='sort'){
            universe(arg);
            value.index='@Type';
          }else if(type(arg)===nat)value.index=nat;
          else block('family-index',arg);
          features.add('family');
          value.ty='@Family<'+value.index+'>';
        }else Object.assign(value,fn(i));
        open=true;
      }else if(role==='proposition'){
        value.ty=prop;
        open=true;
      }else if(role==='instance'){
        const [k,,,head,a,...rest]=nodes[i],entry=structures.get(base(head));
        if(k!=='apply'||!entry||rest.length)model('instance-'+token(raw(head)),i);
        const [cls,field,output]=entry,carrier=type(a);
        const structure='Dictionary'+cls;
        prefix.add('@structure '+structure+'(@Type T) { @Fn<T,T,'+(output??'T')+'> '+field+'; }');
        Object.assign(value,{field,carrier,output:output??carrier,projection:'c:'+cls+'.'+field,
          ty:'@Instance<'+structure+'<'+carrier+'>>'});
        open=true;
      }else if(role==='parameter'){
        value.ty=type(i);
        dynamic=true;
      }else block('unknown-role',i);
      if(role!=='parameter'&&dynamic)block('interleaved-static',i);
      params.push(value.ty+' '+id);
    }
    env.push(value);
    features.add(role);
  }
  const goal=render(result,prop);
  // A numeric suffix encodes each UTF-8 byte. No source name can inject
  // tokens into a Law, even when it contains C++ punctuation or a keyword.
  const key=source+'_'+Buffer.from(name).toString('hex');
  const id='scope'+key;
  const statement=[...prefix,'law '+id+'('+params.join(', ')+')'+
    (guards.length?' expects ('+guards.join(', ')+')':'')+' proves ('+goal+');'].join(' ');
  const application=open?'':' @instantiate '+id+'('+actual.join(', ')+') as math_schema_'+key+';';
  if(statement.length+application.length>65536)throw {stage:'limit',why:'schema-size',id:result};
  return {text:statement+application,form:open?'open':actual.length?'specialization':'concrete',
    levels:[...levels].map(pair=>pair.join('=')).join(','),features:[...features].sort().join(',')};
}
