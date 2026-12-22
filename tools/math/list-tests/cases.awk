# Synthetic D1 terms test translation only. No upstream proof is imported.
# SPEC: CXXTYPE-006 CXXTYPE-012 CXXTYPE-015 CXXTYPE-016 FORALL-001 EXISTS-001
function record(id,tree){
    print "D1","lean","List." id,"Test",env tree,"-","-"
}
function accept(id,tree,goal,extra,hyp){
    record(id,tree)
    print "List." id,"law math_List_" id "(" args extra ")" \
        (hyp?" expects (" hyp ")":"") " proves (" goal ");" > expected
}
function reject(id,tree,reason){
    record(id,tree)
    print "List." id " " reason > refusals
}
function mutate(id,tree,pattern,replacement,reason){
    if(!sub(pattern,replacement,tree))exit 2
    reject(id,tree,reason)
}
# Compare to a second sequence so both the length and the index are observable.
function sequence(id,term,len,body,   guard){
    guard="((item < " len ") && (item < size(s3)))"
    accept(id,eq term " v:3","((" len " == size(s3)) && (" guard \
           " ==> (" body " == at(s3, item))))",", @N item")
    if(!sub("v:5","v:4",term))exit 2
    reject(id "_carrier",eq term " v:3","type-or-instance")
}
BEGIN{
    OFS="\t";expected=dir "/expected";refusals=dir "/refusals"
    list="a:1 c:List@[u] "
    env="h:A u:u+1 p:s " list "v:0 p:t " list "v:1 p:i c:Nat p:k c:Nat p:x v:4 "
    args="@Seq<@Z> s2, @Seq<@Z> s3, @N n4, @N n5, @Z e6"
    eq="a:3 c:Eq@[u+1] " list "v:5 "
    elem="a:3 c:Eq@[u+1] v:5 "
    one="((size(s2) < @N(1)) ? @N(0) : (size(s2) - @N(1)))"
    rem="((size(s2) < n4) ? @N(0) : (size(s2) - n4))"
    sequence("tail","a:2 c:List.tail@[u] v:5 v:4",one,"at(s2, (@N(1) + item))")
    sequence("init","a:2 c:List.dropLast@[u] v:5 v:4",one,"at(s2, item)")
    sequence("snoc","a:3 c:List.concat@[u] v:5 v:4 v:0","(size(s2) + @N(1))",
             "((item == size(s2)) ? e6 : at(s2, item))")
    sequence("replace","a:4 c:List.set@[u] v:5 v:4 v:2 v:0","size(s2)",
             "((item == n4) ? e6 : at(s2, item))")
    sequence("erase","a:3 c:List.eraseIdx@[u] v:5 v:4 v:2",
             "((n4 < size(s2)) ? (size(s2) - @N(1)) : size(s2))",
             "at(s2, ((item < n4) ? item : (item + @N(1))))")
    sequence("insert","a:4 c:List.insertIdx@[u] v:5 v:4 v:2 v:0",
             "((n4 <= size(s2)) ? (size(s2) + @N(1)) : size(s2))",
             "((item < n4) ? at(s2, item) : ((item == n4) ? e6 : at(s2, (item - @N(1)))))")
    sequence("rightDrop","a:3 c:List.rdrop@[u] v:5 v:4 v:2",rem,"at(s2, item)")
    sequence("rightTake","a:3 c:List.rtake@[u] v:5 v:4 v:2",
             "((n4 < size(s2)) ? n4 : size(s2))","at(s2, (" rem " + item))")
    sequence("padded","a:4 c:List.takeD@[u] v:5 v:2 v:4 v:0","n4",
             "((item < size(s2)) ? at(s2, item) : e6)")
    sequence("slice","a:4 c:List.dropSlice@[u] v:5 v:2 v:1 v:4",
             "(((n4 < size(s2)) ? n4 : size(s2)) + ((size(s2) < (n4 + n5)) ? @N(0) : (size(s2) - (n4 + n5))))",
             "at(s2, ((item < n4) ? item : (item + n5)))")
    sequence("reverseAcc","a:3 c:List.reverseAux@[u] v:5 v:4 v:3","(size(s2) + size(s3))",
             "((item < size(s2)) ? at(s2, ((size(s2) - 1) - item)) : at(s3, (item - size(s2))))")
    sequence("tailFallback","a:3 c:List.tailD@[u] v:5 v:4 v:3",
             "((size(s2) == @N(0)) ? size(s3) : (size(s2) - @N(1)))",
             "((size(s2) == @N(0)) ? at(s3, item) : at(s2, (@N(1) + item)))")
    sequence("rotate","a:3 c:List.rotate@[u] v:5 v:4 v:2","size(s2)",
             "at(s2, ((size(s2) == @N(0)) ? (item + n4) : ((item + n4) % size(s2))))")
    mod="a:6 c:HMod.hMod@[0%2C%200%2C%200] c:Nat c:Nat c:Nat a:2 c:instHMod@[0] c:Nat c:Nat.instMod "
    natEq="a:3 c:Eq@[1] c:Nat "
    accept("mod",natEq mod "v:2 v:1 v:2","(((n5 == @N(0)) ? n4 : (n4 % n5)) == n4)")
    mutate("modInstance",natEq mod "v:2 v:1 v:2","Nat.instMod","Int.instMod","type-or-instance")
    minNat="a:4 c:Min.min@[0] c:Nat c:instMinNat v:2 v:1 "
    accept("minimum",natEq minNat "v:2","(((n4 < n5) ? n4 : n5) == n4)")
    mutate("minimumInstance",natEq minNat "v:2","instMinNat","instMaxNat","type-or-instance")
    accept("infix","a:3 c:List.IsInfix@[u] v:5 v:4 v:3",
           "(exists (@N offset) { (((offset + size(s2)) <= size(s3)) && (forall (@N j) { ((j < size(s2)) ==> (at(s2, j) == at(s3, (offset + j)))) })) })")
    rotated="at(s2, ((size(s2) == @N(0)) ? (j + offset) : ((j + offset) % size(s2))))"
    accept("rotation","a:3 c:List.IsRotated@[u] v:5 v:4 v:3",
           "(exists (@N offset) { ((size(s2) == size(s3)) && (forall (@N j) { (((j < size(s2)) && (j < size(s3))) ==> (" rotated " == at(s3, j))) })) })")
    mapping="(forall (@N i) { ((i < size(s2)) ==> ((at(positions, i) < size(s3)) && (at(s2, i) == at(s3, at(positions, i))))) })"
    sizes="(size(positions) == size(s2))"
    for(i=1;i<=3;i++){
        name=i==1?"Sublist":(i==2?"Subperm":"Perm")
        order=i==1?"<":"!="
        indices="(forall (@N i, @N j) { (((i < j) && (j < size(s2))) ==> (at(positions, i) " order " at(positions, j))) })"
        count=i==3?"(" sizes " && (size(s2) == size(s3)))":sizes
        relation="a:3 c:List." name "@[u] v:5 v:4 v:3"
        accept(name,relation,"(exists (@Seq<@N> positions) { (" count " && (" mapping " && " indices ")) })")
        mutate(name "_type",relation,"v:5","v:3","type-or-instance")
    }

    mem="a:5 c:Membership.mem@[u%2C%20u] v:5 " list "v:5 a:1 c:List.instMembership@[u] v:5 v:4 v:0"
    accept("mem",mem,"(exists (@N j) { ((j < size(s2)) && (at(s2, j) == e6)) })")
    mutate("instance",mem,"List.instMembership","Other.instMembership","type-or-instance")
    mutate("universe",mem,"20u","20v","proposition")
    mutate("order",mem,"v:4 v:0$","v:0 v:4","variable")
    mutate("overflow",mem,"v:0$","v:99999999999999999999999","variable")
    mutate("leadingZero",mem,"v:0$","v:00","variable")
    reject("trailing",mem " v:0","trailing")
    reject("truncated",substr(mem,1,length(mem)-4),"truncated")
    reject("instanceBinder","j:eq a:1 c:BEq@[u] v:5 " mem,"equality-instance")
    inst="j:b a:1 c:BEq@[u] v:5 j:l a:2 c:LawfulBEq@[u] v:6 v:0 "
    truth="a:3 c:Eq@[1] c:Bool "
    test=inst truth "a:4 c:List.contains@[u] v:7 v:1 v:6 v:2 c:Bool.true"
    accept("contains",test,"(exists (@N j) { ((j < size(s2)) && (at(s2, j) == e6)) })")
    mutate("otherBEq",test,"v:7 v:1","v:7 v:0","variable")
    mutate("notLawful",test,"LawfulBEq","ReflBEq","instance")
    mutate("notThisInstance",test,"v:6 v:0","v:6 v:1","variable")
    accept("empty",truth "a:2 c:List.isEmpty@[u] v:5 v:4 c:Bool.false","(!(size(s2) == @N(0)))")
    dec="j:d a:1 c:DecidableEq@[u+1] v:5 "
    derived="a:2 c:instBEqOfDecidableEq@[u] v:6 v:0 "
    test=dec truth "a:4 c:List.elem@[u] v:6 " derived "v:1 v:5 c:Bool.true"
    accept("elem",test,"(exists (@N j) { ((j < size(s2)) && (at(s2, j) == e6)) })")
    mutate("wrongDecision",test,"instBEqOfDecidableEq","instBEqOfOrd","type-or-instance")
    mutate("wrongDecisionType",test,"DecidableEq@.u[+]1","DecidableEq@[u","instance")
    indexOf="a:4 c:List.idxOf@[u] v:7 v:1 v:2 v:6"
    first="((aux1 <= size(s2)) && (((aux1 < size(s2)) ==> (at(s2, aux1) == e6)) && (forall (@N j) { ((j < aux1) ==> (at(s2, j) != e6)) })))"
    accept("search",inst "a:1 c:Not " natEq indexOf " v:4",
           "(!(forall (@N aux1) { (" first " ==> (aux1 == n4)) }))")
    prefix="((size(aux1) == (size(s2) + @N(1))) && ((at(aux1, @N(0)) == @N(0)) && (forall (@N j) { ((j < size(s2)) ==> (at(aux1, (j + @N(1))) == (at(aux1, j) + ((at(s2, j) == e6) ? @N(1) : @N(0))))) })))"
    accept("count",inst natEq "a:4 c:List.count@[u] v:7 v:1 v:2 v:6 v:4",
           "(forall (@Seq<@N> aux1) { (" prefix " ==> (at(aux1, size(s2)) == n4)) })")
    lengthEq=inst natEq "a:2 c:List.length@[u] v:7 "
    accept("eraseFirst",lengthEq "a:4 c:List.erase@[u] v:7 v:1 v:6 v:2 v:4",
           "(forall (@N aux1) { (" first " ==> (((aux1 < size(s2)) ? (size(s2) - @N(1)) : size(s2)) == n4)) })")
    accept("insertIfAbsent",lengthEq "a:4 c:List.insert@[u] v:7 v:1 v:2 v:6 v:4",
           "(forall (@N aux1) { (" first " ==> (((aux1 < size(s2)) ? size(s2) : (@N(1) + size(s2))) == n4)) })")
    replace=inst "a:3 c:Eq@[u+1] v:7 a:4 c:List.getD@[u] v:7 a:5 c:List.replace@[u] v:7 v:1 v:6 v:2 v:2 v:4 v:2 v:2"
    accept("replaceFirst",replace,
           "(forall (@N aux1) { (" first " ==> (((n4 < size(s2)) ? ((n4 == aux1) ? e6 : at(s2, n4)) : e6) == e6)) })")
    mutate("replaceProof",replace,"v:1 v:6 v:2 v:2","v:0 v:6 v:2 v:2","variable")
    subset="a:4 c:HasSubset.Subset@[u] " list "v:5 a:1 c:List.instHasSubset@[u] v:5 v:4 v:3"
    left="(exists (@N j) { ((j < size(s2)) && (at(s2, j) == z)) })"
    right="(exists (@N j) { ((j < size(s3)) && (at(s3, j) == z)) })"
    accept("subset",subset,"(" left " ==> " right ")",", @Z z")
    mutate("subsetInst",subset,"instHasSubset","instMembership","type-or-instance")
    accept("disjoint","a:1 c:Not a:3 c:List.Disjoint@[u] v:5 v:4 v:3",
           "(!(forall (@Z z) { (" left " ==> (!" right ")) }))")
    accept("unique","a:2 c:List.Nodup@[u] v:5 v:4",
           "(((first < second) && (second < size(s2))) ==> (at(s2, first) != at(s2, second)))",
           ", @N first, @N second")
    accept("repeat","a:1 c:Not a:2 c:List.Nodup@[u] v:5 v:4",
           "(!(forall (@N i, @N j) { (((i < j) && (j < size(s2))) ==> (at(s2, i) != at(s2, j))) }))")
    accept("prefix","a:3 c:List.IsPrefix@[u] v:5 v:4 v:3",
           "((size(s2) <= size(s3)) && ((item < size(s2)) ==> (at(s2, item) == at(s3, item))))",", @N item")
    accept("suffix","a:1 c:Not a:3 c:List.IsSuffix@[u] v:5 v:4 v:3",
           "(!((size(s2) <= size(s3)) && (forall (@N j) { ((j < size(s2)) ==> (at(s2, j) == at(s3, ((size(s3) - size(s2)) + j)))) })))")
    ne="a:3 c:Ne@[u+1] " list "v:5 v:4 "
    accept("ne",ne "v:3",
           "(!((size(s2) == size(s3)) && (forall (@N j) { (((j < size(s2)) && (j < size(s3))) ==> (at(s2, j) == at(s3, j))) })))")
    accept("neIndex","a:3 c:Ne@[1] c:Nat v:2 v:1","(n4 != n5)")
    accept("neElement","a:3 c:Ne@[u+1] v:5 v:0 v:0","(e6 != e6)")

    accept("default",elem "a:4 c:List.getD@[u] v:5 v:4 v:2 v:0 v:0",
           "(((n4 < size(s2)) ? at(s2, n4) : e6) == e6)")
    accept("headDefault",elem "a:3 c:List.headD@[u] v:5 v:4 v:0 v:0",
           "(((@N(0) < size(s2)) ? at(s2, @N(0)) : e6) == e6)")
    accept("lastDefault",elem "a:3 c:List.getLastD@[u] v:5 v:4 v:0 v:0",
           "(((@N(0) < size(s2)) ? at(s2, (size(s2) - @N(1))) : e6) == e6)")
    nonempty="p:h " ne "a:1 c:List.nil@[u] v:5 a:3 c:Eq@[u+1] v:6 "
    head=nonempty "a:3 c:List.head@[u] v:6 v:5 v:0 v:1"
    accept("head",head,"(at(s2, @N(0)) == e6)","","(size(s2) != @N(0))")
    accept("last",nonempty "a:3 c:List.getLast@[u] v:6 v:5 v:0 v:1",
           "(at(s2, (size(s2) - @N(1))) == e6)","","(size(s2) != @N(0))")
    mutate("wrongList",head,"v:5 v:0 v:1$","v:4 v:0 v:1","nonempty-proof")
    mutate("staleProof",head,"c:Ne","c:Eq","nonempty-proof")

    lt="a:4 c:LT.lt@[0] c:Nat c:instLTNat "
    bound="p:h " lt "v:2 a:2 c:List.length@[u] v:5 v:4 "
    get=bound "a:3 c:Eq@[u+1] v:6 a:8 c:GetElem.getElem@[u%2C%200%2C%20u] " list "v:6 c:Nat v:6 " \
        "l:s " list "v:6 l:i c:Nat " lt "v:0 a:2 c:List.length@[u] v:8 v:1 " \
        "a:1 c:List.instGetElemNatLtLength@[u] v:6 v:5 v:3 v:0 v:1"
    accept("get",get,"(at(s2, n4) == e6)","","(n4 < size(s2))")
    mutate("indexProof",get,"v:3 v:0 v:1$","v:2 v:0 v:1","bound-proof")
    mutate("listProof",get,"v:5 v:3 v:0 v:1$","v:4 v:3 v:0 v:1","bound-proof")
    # Equal computed lengths are insufficient to reuse a proof argument.
    mutate("sameLengthList",get,"v:5 v:3 v:0 v:1$","a:2 c:List.reverse@[u] v:6 v:5 v:3 v:0 v:1","bound-proof")
    mutate("sameLengthHead",head,"v:5 v:0 v:1$","a:2 c:List.reverse@[u] v:6 v:5 v:0 v:1","nonempty-proof")
    composite=head
    sub("v:4 a:1 c:List.nil","a:2 c:List.reverse@[u] v:5 v:4 a:1 c:List.nil",composite)
    sub("v:5 v:0 v:1$","a:2 c:List.reverse@[u] v:6 v:5 v:0 v:1",composite)
    accept("compositeHead",composite,"(at(s2, ((size(s2) - 1) - @N(0))) == e6)","","(size(s2) != @N(0))")
    mutate("proofRole",get,"v:0 v:1$","v:1 v:1","variable")
    mutate("lambdaIndex",get,"v:0 a:2","v:1 a:2","type-or-instance")
    mutate("lambdaCarrier",get,"v:8","v:7","type-or-instance")
    mutate("getInstance",get,"instGetElemNatLtLength","instGetElem","type-or-instance")
    mutate("getArity",get,"a:8","a:7","element-operation")
    weak=get
    sub("LT.lt","LE.le",weak)
    mutate("weakBound",weak,"instLTNat","instLENat","bound-proof")
    pred="p:pred p:_ v:5 c:Bool "
    extra=", @Set<@Z> q7"
    any=pred truth "a:3 c:List.any@[u] v:6 v:5 v:0 c:Bool.true"
    accept("any",any,"(exists (@N j) { ((j < size(s2)) && contains(q7, at(s2, j))) })",extra)
    mutate("predicateType",any,"p:_ v:5","p:_ v:4","proposition")
    mutate("predicateArgument",any,"v:5 v:0 c:Bool.true","v:5 v:1 c:Bool.true","variable")
    accept("all",pred truth "a:3 c:List.all@[u] v:6 v:5 v:0 c:Bool.true",
           "(forall (@N j) { ((j < size(s2)) ==> contains(q7, at(s2, j))) })",extra)
    accept("application",pred truth "a:1 v:0 v:1 c:Bool.true","contains(q7, e6)",extra)
    searchRule="((aux1 <= size(s2)) && (((aux1 < size(s2)) ==> contains(q7, at(s2, aux1))) && (forall (@N j) { ((j < aux1) ==> (!contains(q7, at(s2, j)))) })))"
    accept("find",pred natEq "a:3 c:List.findIdx@[u] v:6 v:0 v:5 v:3",
           "(forall (@N aux1) { (" searchRule " ==> (aux1 == n4)) })",extra)
    predLen=pred natEq "a:2 c:List.length@[u] v:6 "
    accept("eraseP",predLen "a:3 c:List.eraseP@[u] v:6 v:0 v:5 v:3",
           "(forall (@N aux1) { (" searchRule " ==> (((aux1 < size(s2)) ? (size(s2) - @N(1)) : size(s2)) == n4)) })",extra)
    untilRule="((aux1 <= size(s2)) && (((aux1 < size(s2)) ==> (!contains(q7, at(s2, aux1)))) && (forall (@N j) { ((j < aux1) ==> (!(!contains(q7, at(s2, j))))) })))"
    accept("until",predLen "a:3 c:List.takeWhile@[u] v:6 v:0 v:5 v:3",
           "(forall (@N aux1) { (" untilRule " ==> (aux1 == n4)) })",extra)
    if(!sub(/\(at\(s2, j\) == e6\)/,"contains(q7, at(s2, j))",prefix))exit 2
    accept("countP",pred natEq "a:3 c:List.countP@[u] v:6 v:0 v:5 v:3",
           "(forall (@Seq<@N> aux1) { (" prefix " ==> (at(aux1, size(s2)) == n4)) })",extra)
    kept="((size(aux2) == at(aux1, size(s2))) && (forall (@N j) { (((j < size(s2)) && contains(q7, at(s2, j))) ==> (at(aux2, at(aux1, j)) == at(s2, j))) }))"
    accept("filter",predLen "a:3 c:List.filter@[u] v:6 v:0 v:5 v:3",
           "(forall (@Seq<@N> aux1) { (" prefix " ==> (forall (@Seq<@Z> aux2) { (" kept " ==> (size(aux2) == n4)) })) })",extra)
    mapArgs="h:B u:v+1 p:f p:_ v:6 v:1 p:t a:1 c:List@[v] v:1 "
    mapped=mapArgs "a:3 c:Eq@[v+1] a:1 c:List@[v] v:2 a:4 c:List.map@[u%2C%20v] v:8 v:2 v:1 v:7 v:0"
    extra=", @Map<@Z,@Z> m8, @Seq<@Z> s9, @N item"
    mappedEq="((size(s2) == size(s9)) && (((item < size(s2)) && (item < size(s9))) ==> " \
             "((contains(m8, at(s2, item)) ? at(m8, at(s2, item)) : @Z(0)) == at(s9, item))))"
    accept("map",mapped,mappedEq,extra)
    mutate("mapUniverse",mapped,"%20v","%20u","map-type")
    mutate("mapDomain",mapped,"p:_ v:6","p:_ v:0","map-type")
    mutate("mapCodomain",mapped,"v:6 v:1","v:6 v:7","variable-type")
    mutate("mapBinder",mapped,"v:6 v:1","v:6 v:0","proposition")
    mutate("mapSource",mapped,"v:7 v:0$","v:0 v:0","variable-type")
    mutate("mapFunction",mapped,"v:1 v:7","v:3 v:7","variable")
    # Distinct carriers need not have distinct universe levels.
    same=mapped
    sub(/u:v/,"u:u",same);gsub(/@\[v/,"@[u",same);sub(/%20v/,"%20u",same)
    accept("sameUniverse",same,mappedEq,extra)
    mutate("sameUniverseInput",same,"v:7 v:0$","v:0 v:0","variable-type")
    mutate("sameUniverseOutput",same,"v:7 v:0$","v:7 v:7","variable-type")
    accept("applyMap",mapArgs "a:3 c:Eq@[v+1] v:2 a:1 v:1 v:3 a:1 v:1 v:3",
           "((contains(m8, e6) ? at(m8, e6) : @Z(0)) == (contains(m8, e6) ? at(m8, e6) : @Z(0)))",
           ", @Map<@Z,@Z> m8, @Seq<@Z> s9")
    modifyEq="p:f p:_ v:5 v:6 a:3 c:Eq@[u+1] " list "v:6 "
    changed="((size(s2) == size(s3)) && (((item < size(s2)) && (item < size(s3))) ==> " \
            "(((item == n4) ? (contains(m7, at(s2, item)) ? at(m7, at(s2, item)) : @Z(0)) : at(s2, item)) == at(s3, item))))"
    extra=", @Map<@Z,@Z> m7, @N item"
    modify=modifyEq "a:4 c:List.modify@[u] v:6 v:5 v:3 v:0 v:4"
    accept("modify",modify,changed,extra)
    mutate("modifyIndex",modify,"v:3 v:0","v:1 v:0","variable")
    mutate("modifyFunction",modify,"v:0 v:4$","v:1 v:4","variable")
    sub("n4","@N(0)",changed)
    accept("modifyHead",modifyEq "a:3 c:List.modifyHead@[u] v:6 v:0 v:5 v:4",changed,extra)
    reject("modifyDomain",mapArgs "a:3 c:Eq@[v+1] a:1 c:List@[v] v:2 a:3 c:List.modifyHead@[v] v:2 v:1 v:0 v:0","map-type")
    rel="p:r p:_ v:5 p:_ v:6 u:0 "
    extra=", @Map<@Z,@Set<@Z>> r7"
    pair=rel "a:3 c:List.Pairwise@[u] v:6 v:0 v:5"
    ordered="(((first < second) && (second < size(s2))) ==> " \
            "(contains(r7, at(s2, first)) && contains(at(r7, at(s2, first)), at(s2, second))))"
    accept("pairwise",pair,ordered,extra ", @N first, @N second")
    accept("sorted",rel "a:3 c:List.Sorted@[u] v:6 v:0 v:5",ordered,extra ", @N first, @N second")
    accept("adjacent",rel "a:3 c:List.IsChain@[u] v:6 v:0 v:5",
           "(((first + @N(1)) < size(s2)) ==> (contains(r7, at(s2, first)) && contains(at(r7, at(s2, first)), at(s2, (first + @N(1))))))",
           extra ", @N first")
    accept("relation",rel "a:2 v:0 v:1 v:1","(contains(r7, e6) && contains(at(r7, e6), e6))",extra)
    mutate("relationCarrier",pair,"v:6 u:0","v:5 u:0","proposition")
    mutate("relationSort",pair,"u:0","c:Bool","proposition")
    mutate("relationVariable",pair,"v:0 v:5$","v:1 v:5","variable")
    mutate("relationList",pair,"v:0 v:5$","v:0 v:1","variable")
    witness="a:2 c:Exists@[u+1] v:5 l:y v:5 a:3 c:Eq@[u+1] v:6 v:0 v:1"
    accept("witness",witness,"(exists (@Z e7) { (e7 == e6) })")
    accept("negativeWitness","a:1 c:Not " witness,"(!(exists (@Z e7) { (e7 == e6) }))")
    mutate("witnessLevel",witness,"Exists@\\[u","Exists@[v","quantifier-type")
    mutate("witnessDomain",witness,"l:y v:5","l:y v:4","type-or-instance")
    mutate("witnessLambda",witness,"l:y","p:y","quantifier-lambda")
    mutate("witnessEscape",witness,"v:0 v:1$","v:0 v:7","variable")
    reject("escapedSibling","a:2 c:And " witness " " elem "v:0 v:6","variable")
    listWitness="a:2 c:Exists@[u+1] " list "v:5 l:t " list "v:5 "
    accept("listWitness",listWitness natEq "a:2 c:List.length@[u] v:6 v:0 v:3",
           "(exists (@Seq<@Z> s7) { (size(s7) == n4) })")
    accept("naturalWitness","a:2 c:Exists@[1] c:Nat l:i c:Nat " natEq "v:0 v:3",
           "(exists (@N n7) { (n7 == n4) })")
    nested="a:1 c:Not p:y v:5 p:h a:3 c:Eq@[u+1] v:6 v:0 v:1 a:3 c:Eq@[u+1] v:7 v:2 v:1"
    accept("scopedImplication",nested,"(!(forall (@Z e7) { ((e7 == e6) ==> (e6 == e7)) }))")
    mutate("proofAsElement",nested,"v:2 v:1$","v:2 v:0","variable")
    accept("afterPremise","p:h " elem "v:0 v:0 p:y v:6 a:3 c:Eq@[u+1] v:7 v:0 v:2",
           "(e8 == e6)",", @Z e8","(e6 == e6)")
    reject("unboundedPredicate",pred "a:2 c:Exists@[u+1] v:6 l:y v:6 a:3 c:Eq@[1] c:Bool a:1 v:1 v:0 c:Bool.true","quantifier-function")
    for(i=0;i<24;i++)mem="a:1 c:Not " mem
    reject("depth",mem,"depth")
    oversized="x"
    while(length(oversized)<=16384)oversized=oversized oversized
    reject("size",substr(oversized,1,17000),"size")
    env="p:n c:Nat p:k c:Nat "
    args="@N n1, @N n2"
    range="a:1 c:List.range v:1"
    pairRange="a:3 c:List.Pairwise@[0] c:Nat l:x c:Nat l:y c:Nat " lt "v:1 v:0 " range
    accept("pairRange",pairRange,"(((first < second) && (second < n1)) ==> (first < second))",", @N first, @N second")
    mutate("reverseRelation",pairRange,"v:1 v:0","v:0 v:1","type-or-instance")
    mutate("otherOrder",pairRange,"instLTNat","instLENat","type-or-instance")
    accept("rangeMembership","a:5 c:Membership.mem@[0%2C%200] c:Nat a:1 c:List@[0] c:Nat a:1 c:List.instMembership@[0] c:Nat " range " v:0",
           "(exists (@N j) { ((j < n1) && (j == n2)) })")
    accept("rangeSteps","a:3 c:Eq@[1] a:1 c:List@[0] c:Nat a:3 c:List.range' v:0 v:1 v:0 " range,
           "((item < n1) ==> ((n2 + (n2 * item)) == item))",", @N item")
    decisionEq=natEq "a:5 c:ite@[1] c:Nat " lt "v:1 v:0 a:2 c:Nat.decLt v:1 v:0 v:1 v:0 v:1"
    accept("decideLt",decisionEq,"(((n1 < n2) ? n1 : n2) == n1)")
    mutate("decisionMismatch",decisionEq,"decLt v:1 v:0","decLt v:0 v:1","type-or-instance")
    mutate("decisionInstance",decisionEq,"decLt","decLe","type-or-instance")
    env="p:s a:1 c:List@[0] c:Nat "
    args="@Seq<@N> s1"
    accept("natSequence",natEq "a:2 c:List.length@[0] c:Nat v:0 a:1 c:Nat.succ a:2 c:List.length@[0] c:Nat v:0",
           "(size(s1) == (size(s1) + @N(1)))")
}
