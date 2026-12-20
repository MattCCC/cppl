// Emit a direct C++L statement or a non-compilable template. A hole always
// refers to the exact original subterm, including all implicit arguments.
// Never replace a stuck term by a new Law parameter or drop a premise.
const N='@N', Z='@Z', B='bool', P='Prop';
const carriers=new Map([
  ['c:Nat',N],['c:Int',Z],['c:Bool',B],
  ['i:Corelib.Init.Datatypes.nat:0',N],['i:Corelib.Numbers.BinNums.Z:0',Z],
  ['i:Corelib.Init.Datatypes.bool:0',B]
]);
const binary=new Map([
  ['c:Iff','<->'],['c:Corelib.Init.Logic.iff','<->'],
  ['c:And','&&'],['c:Or','||'],['i:Corelib.Init.Logic.and:0','&&'],['i:Corelib.Init.Logic.or:0','||']
]);
const symbols=new Map([
  ['c:True',['true',P]],['c:False',['false',P]],['c:Bool.true',['true',B]],['c:Bool.false',['false',B]],
  ['i:Corelib.Init.Logic.True:0',['true',P]],['i:Corelib.Init.Logic.False:0',['false',P]],
  ['k:Corelib.Init.Datatypes.bool:0:1',['true',B]],['k:Corelib.Init.Datatypes.bool:0:2',['false',B]],
  ['k:Corelib.Init.Datatypes.nat:0:1',['@N(0)',N]],['k:Corelib.Numbers.BinNums.Z:0:1',['@Z(0)',Z]]
]);
const boolean=new Map([
  ['c:Bool.and','&&'],['c:Bool.or','||'],['c:Bool.xor','!='],
  ['c:Corelib.Init.Datatypes.andb','&&'],['c:Corelib.Init.Datatypes.orb','||'],
  ['c:Corelib.Init.Datatypes.xorb','!=']
]);
const native=new Map();
for(const [prefix,type] of [['Stdlib.Arith.PeanoNat.Nat',N],['Stdlib.ZArith.BinInt.Z',Z],
    ['Nat',N],['Int',Z]]){
  for(const [name,op] of [['add','+'],['mul','*'],['sub','-'],['le','<='],['lt','<'],['ge','>='],['gt','>']]){
    if(name==='sub' && type===N)continue;
    native.set('c:'+prefix+'.'+name,[op,type,op.length===2||op==='<'||op==='>'?P:type]);
  }
}
native.set('i:Corelib.Init.Peano.le:0',['<=',N,P]);
native.set('c:Corelib.Init.Peano.lt',['<',N,P]);
const logic=new Set(['eq','ne','and','or','not','iff','exists','lt','le','gt','ge',
  'membership','subset','permutation','sorted','wellFounded']);
function escaped(s){
  return Array.from(Buffer.from(s),b=>(b>=48&&b<=57)||(b>=65&&b<=90)||(b>=97&&b<=122)
    ?String.fromCharCode(b):'_'+b.toString(16).padStart(2,'0')).join('');
}
export function emit(law,source,name,origin){
  const {nodes,binders,result}=law;
  const missing=new Set(),env=[],params=[],guards=[];
  const raw=i=>nodes[i]?.[1];
  const type=i=>{
    const term=nodes[i];
    if(term?.[1]==='a:1' && ['c:List@[0]','i:Corelib.Init.Datatypes.list:0'].includes(raw(term[3]))){
      const el=carriers.get(raw(term[4]));
      if(el)return '@Seq<'+el+'>';
    }
    return carriers.get(raw(i));
  };
  function nonzero(text,ty){
    const zero=ty+'(0)';
    return (text.startsWith(ty+'(')&&/^[1-9][0-9]*\)$/.test(text.slice(3)))||
      guards.includes('('+text+' != '+zero+')')||guards.includes('('+zero+' != '+text+')')||
      guards.includes('('+zero+' < '+text+')')||guards.includes('('+text+' < '+zero+')');
  }

  const placeholder=(i,why)=>{
    missing.add(why);
    return '{{'+i+'}}';
  };
  function render(i,wanted,depth=0){
    const node=nodes[i], [kind,t,tag,h,...args]=node;
    const sub=(id,ty)=>render(id,ty,depth+1);
    // Expand unresolved calls in the template. Holes retain the exact D1
    // operator, universe and typeclass instantiation in the side table.
    const stuck=why=>{
      if(kind!=='apply'||depth>100)return placeholder(i,why);
      missing.add(why);
      const slot=j=>symbolic(j,depth+1);


      if((tag==='eq'||tag==='ne') && args.length===3)
        return '('+slot(args[1])+' {{'+tag+':'+i+'}} '+slot(args[2])+')';
      return slot(h)+'('+args.map(slot).join(', ')+')';
    };
    if(depth>100)return stuck('depth');
    if(kind==='ref'){
      const binding=env[env.length-1-Number(t.slice(2))];
      return binding?.type===wanted&&wanted?binding.id:stuck('dependent-reference');
    }
    const value=symbols.get(t);
    if(value && value[1]===wanted)return value[0];
    if(kind==='explicit'||kind==='implicit'||kind==='strict'||kind==='instance'){
      const domain=type(h);
      const id='x'+env.length;
      const premise=!domain && (logic.has(nodes[h][2]) || symbols.get(raw(h))?.[1]===P);
      const left=premise?sub(h,P):null;
      env.push({type:domain,id});
      const right=sub(args[0],P);
      env.pop();
      if(wanted!==P)return stuck('function-type');
      if(premise)return '('+left+' -> '+right+')';
      return '(forall ('+(domain??placeholder(h,'binder-domain'))+' '+id+') { '+right+' })';
    }
    if(kind!=='apply')return stuck(kind==='opaque'?'extraction':kind);
    const f=raw(h),[a,b,c,d,e,g]=args;
    if(wanted===P){
      if((f==='c:Exists@[1]'||f==='i:Corelib.Init.Logic.ex:0')&&args.length===2&&
          type(a)&&nodes[b][0]==='lambda'&&nodes[b][3]===a){
        const id='x'+env.length;
        env.push({type:type(a),id});
        const body=sub(nodes[b][4],P);
        env.pop();
        return '(exists ('+type(a)+' '+id+') { '+body+' })';
      }
      if(binary.has(f)&&args.length===2)return '('+sub(a,P)+' '+binary.get(f)+' '+sub(b,P)+')';
      if((f==='c:Not'||f==='c:Corelib.Init.Logic.not')&&args.length===1)return '(!'+sub(a,P)+')';
      if(['c:Eq@[1]','c:Ne@[1]','i:Corelib.Init.Logic.eq:0'].includes(f)&&args.length===3&&type(a)){
        return '('+sub(b,type(a))+(tag==='ne'?' != ':' == ')+sub(c,type(a))+')';
      }
      if(args.length===4 && (type(a)===N||type(a)===Z)){
        const ty=type(a), inst=ty===N?'inst':'Int.inst';
        for(const [cls,op] of [['LE','<='],['LT','<'],['GE','>='],['GT','>']]){
          if(f==='c:'+cls+'.'+cls.toLowerCase()+'@[0]' && raw(b)==='c:'+inst+cls+raw(a).slice(2))
            return '('+sub(c,ty)+' '+op+' '+sub(d,ty)+')';
        }
      }
    }
    if(wanted===B){
      if(boolean.has(f)&&args.length===2)return '('+sub(a,B)+' '+boolean.get(f)+' '+sub(b,B)+')';
      if(['c:Bool.not','c:Corelib.Init.Datatypes.negb'].includes(f)&&args.length===1)return '(!'+sub(a,B)+')';
    }
    if(args.length===2 && native.has(f)){
      const [op,ty,out]=native.get(f);
      if(out===wanted)return '('+sub(a,ty)+' '+op+' '+sub(b,ty)+')';
    }
    if(wanted===N){
      if(['c:Nat.succ','k:Corelib.Init.Datatypes.nat:0:2'].includes(f)&&args.length===1)
        return '('+sub(a,N)+' + @N(1))';
      if(['c:List.length@[0]','c:Corelib.Init.Datatypes.length'].includes(f)
          &&args.length===2&&carriers.has(raw(a)))return 'size('+sub(b,'@Seq<'+type(a)+'>')+')';
    }
    if(wanted===Z){
      if(f==='c:Neg.neg@[0]'&&args.length===3&&type(a)===Z&&raw(b)==='c:Int.instNegInt')
        return '(-'+sub(c,Z)+')';
      if(f==='c:Stdlib.ZArith.BinInt.Z.opp'&&args.length===1)return '(-'+sub(a,Z)+')';
      if(f==='c:Stdlib.ZArith.BinInt.Z.of_nat'&&args.length===1)return '@Z('+sub(a,N)+')';
      if((f==='c:Int.tdiv'||f==='c:Int.tmod')&&args.length===2){
        const rhs=sub(b,Z);
        if(!nonzero(rhs,Z))return stuck('definedness-'+tag);
        return '('+sub(a,Z)+(f==='c:Int.tdiv'?' / ':' % ')+rhs+')';
      }
    }
    if(wanted===N||wanted===Z){
      if(f==='c:OfNat.ofNat@[0]' && args.length===3 && type(a)===wanted && nodes[b][0]==='number'
        && raw(c)==='a:1' && raw(nodes[c][3])===(wanted===N?'c:instOfNatNat':'c:instOfNat')
        && nodes[c][4]===b)return wanted+'('+raw(b).slice(2)+')';
      if(args.length===6 && type(a)===wanted && a===b && b===c && raw(d)==='a:2'){
        const [,,,inst,carrier,dict]=nodes[d];
        for(const [op,sign] of [['Add','+'],['Mul','*'],['Sub','-'],['Div','/'],['Mod','%']]){
          if(f!=='c:H'+op+'.h'+op+'@[0%2C%200%2C%200]')continue;
          const division=op==='Div'||op==='Mod';
          const natDict=division?'c:Nat.inst'+op:'c:inst'+op+'Nat';
          if(raw(inst)!=='c:instH'+op+'@[0]'||carrier!==a||
             raw(dict)!==(wanted===N?natDict:'c:Int.inst'+op))return stuck('instance');
          const lhs=sub(e,wanted),rhs=sub(g,wanted);
          if(op==='Sub'&&wanted===N&&!guards.includes('('+rhs+' <= '+lhs+')')&&
              !guards.includes('('+rhs+' < '+lhs+')')&&rhs!=='@N(0)')return stuck('natural-subtraction');
          // Int.ediv and emod use Euclidean division. Never substitute
          // C++L truncation even if the divisor is known to be nonzero.
          if(division&&(wanted!==N||!nonzero(rhs,N)))return stuck('definedness-'+tag);
          return '('+lhs+' '+sign+' '+rhs+')';
        }
      }
      if(f==='c:Nat.cast@[0]' && wanted===Z && args.length===3 && type(a)===Z
          && raw(b)==='c:instNatCastInt')return '@Z('+sub(c,N)+')';
    }
    if(['div','mod','tdiv','tmod','sub','index'].includes(tag))return stuck('definedness-'+tag);
    return stuck(tag==='foreign'||tag==='-'?'application':tag);
  }
  // No type erasure or substitution on this path. Render every argument
  // of an unresolved application, including dictionaries and coercions.
  function symbolic(i,depth=0){
    const [kind,t,tag,h,...args]=nodes[i];
    if(depth>100)return placeholder(i,'depth');
    if(kind==='ref'){
      const ref=env[env.length-1-Number(t.slice(2))];
      return ref?.id??placeholder(i,'dependent-reference');
    }
    if(kind==='number')return t.slice(2);
    if(type(i))return type(i);
    if(symbols.has(t))return symbols.get(t)[0];
    if(kind!=='apply')return '{{'+i+'}}';
    const slot=j=>symbolic(j,depth+1);
    if(['add','mul','sub','div','mod','lt','le','ge','gt','eq','ne','pow','membership'].includes(tag)
        && args.length>=2)
      return '('+slot(args.at(-2))+' {{'+tag+':'+i+'}} '+slot(args.at(-1))+')';
    return slot(h)+'('+args.map(slot).join(', ')+')';
  }
  for(const [role,,domain] of binders){
    const id='x'+env.length,ty=type(domain);
    if(role==='expects')guards.push(render(domain,P));
    else params.push((ty??placeholder(domain,role==='parameter'?'binder-domain':role))+' '+id);
    env.push({type:ty,id:role==='expects'?null:id});
  }
  if(source!=='lean'&&origin==='external')missing.add('external');
  const goal=render(result,P);
  const lawName='math_port_'+source+'_'+escaped(name);
  const text='law '+lawName+'('+params.join(', ')+')'+
    (guards.length?' expects ('+guards.join(' && ')+')':'')+' proves ('+goal+');';
  return {text,missing:[...missing].sort()};
}
