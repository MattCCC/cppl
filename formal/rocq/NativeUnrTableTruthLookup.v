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
    ds limits G Linear.empty term t holds Ow Fit At (Nat.lt_succ_diag_r a) Before Later Last Model Empty Input Away Size Reply Answer)
    as [(events & picks & out & L & key & x & w & s & frames & resume & Walk & Seen & Cache & Valid & Key & _)|
        [(events & picks & out & clock & answer & Walk & Seen & Lesser & _)|
        [(events & out & g & Walk & Seen & Lesser)|
         (events & out & g & cont & frames & L & Walk & Seen & Current & Lesser & _)]]].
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

From CppL Require Import NativeUnrTableInitialBuilder.
Definition initial_builder i init es z held mem cmd :=
  builder_at_request i init es z held mem cmd /\
  exists a, declaration_path i init es z (src held mem) a /\
    (~ In a (map fst (memory (src held mem))) \/ next_request i init es z a).

Theorem initial_arithmetic : forall i init es z R cmd held mem,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  live_arithmetic i init es z R cmd held mem ->
  after_truth i init es z held mem cmd -> before_dispatch (initial i init) es ->
  row_origin i init (List.length es) R cmd (src held mem) \/ initial_builder i init es z held mem cmd.
Proof.
  intros * Ready Ow Fit Earlier Prior Live Cases Quiet.
  pose proof Live as (prefix & post & prev & armed & entry & replies & sigma & own & h & k & ret & K & env &
      pc & a & goal & pl & l & U & V & W & X & Y & ds & limits & G & assumptions & facts & proof & P &
      t & ty & A & ar & p & r & b & site & u & rho & J & _ & _ & _ & End & Table & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & -> & _).
  destruct Cases as (Active & addr & Path & [Gone|[Lookup|Literal]]).
  - right. split;[exact Active|]. exists addr. split;[exact Path|now left].
  - destruct Lookup as (pre & x & rest & tau & old & h0 & frames & cb & key & w & sign & value & heap &
      Short & Cut & Run & _ & Calling & _).
    destruct rest as [|e tail].
    + rewrite app_nil_r in Cut. subst es. lia.
    + exfalso. rewrite (Quiet pre x e tail Cut Run) in Calling. discriminate.
  - destruct Literal as (front & y & start & arm & st & route & us & mid & rest & tau & old & h0 & frames &
      c & L & g & Split & Begin & _ & _ & Skip & Tail & _ & On & At & Time & [(gamma & places & exit & F & -> & ->)|
      (cb & decls & bound & locals & -> & Current)]).
    + right. split;[exact Active|]. exists addr. split;[exact Path|]. right.
      exists old,exit,F,gamma,places,L,(front ++ route),mid,rest,tau,h0,g.
      split;[now rewrite Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Begin Skip)|].
      exact (conj Tail (conj On (conj At Time))).
    + left. refine (impossible_first i init es z addr Ready Ow Fit Earlier Prior Quiet
        (front ++ route) mid rest tau old h0 frames cb L g r b site u rho cmd J held mem _
        (routed_join _ _ _ _ _ Begin Skip) On Tail At End Table). now rewrite Split,app_assoc.
Qed.

Local Abbreviation past_to i init pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i init) d).

(* An earlier cache read is impossible at first dispatch. The literal
   failure branch reaches the registered empty temporary. *)
Theorem table_with_initial_builder :
  (forall i init, ready i ->
   forall pi es r b site u tau cmd K own h,
   let p := at_host i tau own h cmd K in let s := src own h in
   let d := (tau,Running cmd K s) in let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
   let n := List.length es in
   runs (initial i init) es z -> past_to i init pi d -> B.observes i p d ->
   earlier i init n -> owned_heap (fst r) ->
   (forall l, observed_receiver s cmd = Some l -> ~ known_read i init n (fst r) s l) ->
   requests_rows i init n (fst r) cmd s -> receivers_before i init n ->
   (at_table p = true -> needs_caller i init es z cmd s) ->
   (live_arithmetic i init es z (fst r) cmd own h ->
      row_origin i init n (fst r) cmd s \/
      (after_truth i init es z own h cmd /\
       (before_dispatch (initial i init) es ->
          row_origin i init n (fst r) cmd s \/ initial_builder i init es z own h cmd))) ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/
   after_payment i init n (fst r) cmd s \/ after_subscript i init n (fst r) cmd s \/
   active_sum i init es z (fst r) cmd s \/ live_checker i init es z (fst r) cmd s) ->
  m7 sorted_table.
Proof.
  intro Other. apply checker_induction.
  intros i init Ready pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Prior More.
  apply (Other i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request Prior More).
  intro Live. pose proof (proj1 (proj2 View)) as Ow. pose proof (proj1 (proj2 (proj2 View))) as Fit.
  destruct (live_arithmetic_request _ _ _ _ _ _ _ _ Ready Ow Fit Earlier Prior Live)
    as [Done|Active];[now left|].
  destruct (first_arithmetic_request _ _ _ _ _ _ _ _ Ready Ow Fit Earlier Live Active)
    as [Done|Reached];[now left|].
  destruct (truth_arithmetic_request _ _ _ _ _ _ _ _ Ready Ow Fit Earlier Live Reached)
    as [Done|Cases];[now left|].
  right. split;[exact Cases|]. exact (initial_arithmetic _ _ _ _ _ _ _ _ Ready Ow Fit Earlier Prior Live Cases).
Qed.
