From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrScope
  NativeUnrTableLogic NativeUnrTableSearch NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection
  NativeUnrTableClientPath NativeUnrTableRouting NativeUnrTableOrigin NativeUnrTableAlive
  NativeUnrTableReceivers NativeUnrTableOwnership NativeUnrTableRevisit NativeUnrTableBuilderFrame
  NativeUnrTableRowAccess NativeUnrTableSumRequest NativeUnrTableSumCalls NativeUnrTableBufferFrame
  NativeUnrTableSorted NativeUnrTableRequests NativeUnrTableBuildProposition NativeUnrTableBuildEqualityInputs
  NativeUnrTableBuildLinks NativeUnrTableBuildFactOperands NativeUnrTableBuildPrefix NativeUnrTableValueLookup
  NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixFlow NativeUnrTableBirth NativeUnrTableCache
  NativeUnrTablePathStep NativeUnrTableRegistrationConstrain NativeUnrTableBuildFacts NativeUnrTableBuildEntry
  NativeUnrTableInput NativeUnrTableAgreement NativeUnrTableStored NativeUnrTableRegistrationInput
  NativeUnrTableCompared NativeUnrTablePathConvertText NativeUnrTableRegistrationBound
  NativeUnrTableBuildRequest NativeUnrTableBuildSystem NativeUnrTableBuildNormalPair
  NativeUnrTableBuildNormalized NativeUnrTableBuildNormalCompare NativeUnrTableBuildTruthTests
  NativeUnrTableBuildTruthCall NativeUnrTableBuildTruth NativeUnrTableBuildTruthEntry NativeUnrTableBuildTruthNegation
  NativeUnrTableBuildTruthComparison NativeUnrTableBuildRepresentable NativeUnrTableBuildTruthDispatch
  NativeUnrTableBuildTruthLiteral NativeUnrTableArguments
  NativeUnrTableRangeSteps NativeUnrTableIndexGuard.
From CppL Require NativeCxxLogic NativeKernelTrees NativeKernelLinear NativeKernelLinearValues
  NativeUnrTableBuilder
  NativeUnrSource NativeUnrRun NativeUnrBufferHost NativeUnrBufferEndpoint NativeUnrTableStack
  NativeUnrBufferSource Linear Syntax.
From CppL Require Import NativeUnrTableCheckRoot NativeUnrTableCheckLifetime NativeUnrTableFirstLookup.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation runs := (walk NativeUnrTableRouting.point event NativeUnrTableRouting.stepP).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation on_client y p := (exists site, snd (A.active (fst (snd y))) = AtClient site p).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).
Local Abbreviation cache_field a := (NativeCxxValue.member (at_cell a) F_values_).

Definition literal_continuation i init es z a :=
  exists front origin start arm st route replies mid post tau own h K c L g,
    let here := at_host i tau own h c K in
    es = front ++ route ++ post /\ runs (initial i init) front origin /\
    snd origin = (A.Point (arm,AtClient st start) start [] replies,0) /\
    NativeUnrTableRouting.clock origin <= a /\ runs origin route mid /\ runs mid post z /\
    host_walk start route here /\ on_client mid here /\
    client_at i here (tau,Running c K (State L g)) /\ a < g /\
    ((exists env places ret rest, c = request_done a env places (fun u => Leave (ret u)) /\
       K = Automatic a::rest) \/
     (exists k ds limits G, c = impossible_call a k /\
       NativeKernelLinear.builder_at L a ds limits G fuel_bound Linear.empty)).

Lemma truth_request : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall r b site u rho cmd J held mem,
  let dest := at_host i rho held mem cmd J in
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  declaration_path i init es z (src held mem) a -> In a (map fst (memory (src held mem))) ->
  asking_truth i init es z a ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/
    previous_lookup i init es z a \/ literal_continuation i init es z a.
Proof.
  intros * Ready Ow Fit Earlier. intros * End Table Path Live
    (front & origin & start & arm & st & route & replies & mid & post & tau & own & h & K & k & env &
      places & ret & ds & limits & G & M & q & f & lhs & d & rhs & j & source & term & t & holds & cb &
      Split & Begin & Here & Time & Skip & Tail & Moves & On & At & Before & Later & Last &
      Model & _ & Empty & Input & Away & Size & Reply & Answer).
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct (truth_before_table i tau own h (Automatic a::K) k cb env places ret a M (S a) q f lhs d rhs j source
    ds limits G term t holds Ow Fit At (Nat.lt_succ_diag_r a) Before Later Last Model Empty Input Away Size Reply Answer)
    as [(events & picks & out & L & key & x & w & s & frames & resume & Walk & Seen & Cache & Valid & Key & _)|
        [(events & picks & out & clock & answer & Walk & Seen & Lesser & _)|
        [(events & out & g & Walk & Seen & Lesser)|
         (events & out & g & cont & frames & L & Walk & Seen & Current & Lesser)]]].
  - destruct (lookup_in_run i init es z a Ready Ow Fit Earlier front origin (route ++ events)
      start arm st replies picks own out frames resume key w s x L r b site u rho cmd J held mem
      Begin Here Time (walks_together _ _ _ Moves _ _ Walk)
      (ex_intro _ (route ++ post) (conj Split (routed_join _ _ _ _ _ Skip Tail)))
      Seen Cache Valid Key End Table Path) as [Done|Previous];[now left|right;now left].
  - exfalso. refine (builder_left i init es z a Ready Ow Fit Earlier (front ++ route) post mid _ events
      picks own out K ret clock answer M r b site u rho cmd J held mem _ (routed_join _ _ _ _ _ Begin Skip)
      Tail On Walk Seen Lesser End Table Live). now rewrite Split,app_assoc.
  - right. right. destruct (to_next_call _ _ _ Walk _ _ _ _ Tail On Call)
      as (pt & rest & Parts & Head & After & AtNext).
    exists front,origin,start,arm,st,(route ++ events),replies,pt,rest,tau,own,out,(Automatic a::K),
      (request_done a env places (fun u => Leave (ret u))),M,g.
    split;[now rewrite Split,Parts,!app_assoc|]. split;[exact Begin|]. split;[exact Here|].
    split;[exact Time|]. split;[exact (routed_join _ _ _ _ _ Skip Head)|]. split;[exact After|].
    split;[exact (walks_together _ _ _ Moves _ _ Walk)|]. split;[exact AtNext|].
    split;[exact Seen|]. split;[lia|]. left. now exists env,places,ret,K.
  - right. right. destruct (to_next_call _ _ _ Walk _ _ _ _ Tail On Call)
      as (pt & rest & Parts & Head & After & AtNext).
    exists front,origin,start,arm,st,(route ++ events),replies,pt,rest,tau,own,out,frames,
      (impossible_call a cont),L,g.
    split;[now rewrite Split,Parts,!app_assoc|]. split;[exact Begin|]. split;[exact Here|].
    split;[exact Time|]. split;[exact (routed_join _ _ _ _ _ Skip Head)|]. split;[exact After|].
    split;[exact (walks_together _ _ _ Moves _ _ Walk)|]. split;[exact AtNext|].
    split;[exact Seen|]. split;[lia|]. right. now exists cont,ds,limits,G.
Qed.

Definition after_truth i init es z held mem cmd :=
  builder_at_request i init es z held mem cmd /\
  exists a, declaration_path i init es z (src held mem) a /\
    (~ In a (map fst (memory (src held mem))) \/ previous_lookup i init es z a \/
      literal_continuation i init es z a).

Lemma truth_arithmetic_request : forall i init es z R cmd held mem,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  live_arithmetic i init es z R cmd held mem -> pending_lookup i init es z held mem cmd ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/ after_truth i init es z held mem cmd.
Proof.
  intros * Ready Ow Fit Earlier
    (prefix & post & previous & armed & entry & replies & sigma & own & h & k & ret & K & env &
      pc & a & goal & pl & l & U & V & W & X & Y & ds & limits & G & assumptions & facts & proof & P &
      t & ty & A & ar & p & r & b & site & u & rho & J & _ & _ & _ & End & Table & _) (Active & addr & Path & Cases).
  destruct Cases as [Gone|[Prior|Ask]].
  - right. split;[exact Active|]. exists addr. split;[exact Path|now left].
  - right. split;[exact Active|]. exists addr. split;[exact Path|right;now left].
  - destruct (in_dec Nat.eq_dec addr (map fst (memory (src held mem)))) as [Live|Gone].
    2: { right. split;[exact Active|]. exists addr. split;[exact Path|now left]. }
    subst z. destruct (truth_request _ _ _ _ _ Ready Ow Fit Earlier r b site u rho cmd J held mem
      eq_refl Table Path Live Ask) as [Done|Next];[now left|].
    right. split;[exact Active|]. exists addr. split;[exact Path|now right].
Qed.
