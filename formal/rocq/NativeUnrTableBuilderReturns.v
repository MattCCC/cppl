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
From CppL Require Import NativeUnrTableCheckRoot NativeUnrTableCheckLifetime NativeUnrTableFirstLookup
  NativeUnrTableTruthLookup NativeUnrTableInitialBuilder.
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

Definition builder_boundary i first own a ret K :=
  let leave := fun v => Leave (ret (CReturn v)) in let F := Automatic a::K in
  (exists events picks out L d answer,
    let final := response_point (actual i) picks own out leave F answer 0 in
    host_walk first events final /\ client_at i final (picks,ends leave F (State L d) answer) /\ a < d) \/
  (exists events picks out L key x w s frames resume,
     let cmd := cache_find a key resume in let call := at_host i picks own out cmd frames in
     host_walk first events call /\ client_at i call (picks,Running cmd frames (State L (S key))) /\
     fetch L (cache_field a) = Some (map_value T_values []) /\
     NativeKernelLinearValues.key_fits (w,s,x) /\ fetch L (at_cell key) = Some (enc_typed w s x)) \/
  (exists events picks out L n frames resume,
    let cmd := impossible_call a resume in let call := at_host i picks own out cmd frames in
    host_walk first events call /\ client_at i call (picks,Running cmd frames (State L n))).

Lemma boundary_prefix : forall i first steps mid own a ret K,
  host_walk first steps mid -> builder_boundary i mid own a ret K ->
  builder_boundary i first own a ret K.
Proof.
  intros * Before [(events & picks & out & L & d & answer & Walk & Seen)|
      [(events & picks & out & L & key & x & w & s & frames & resume & Walk & Seen)|
       (events & picks & out & L & n & frames & resume & Walk & Seen)]].
  - left. exists (steps ++ events),picks,out,L,d,answer.
    exact (conj (walks_together _ _ _ Before _ _ Walk) Seen).
  - right. left. exists (steps ++ events),picks,out,L,key,x,w,s,frames,resume.
    exact (conj (walks_together _ _ _ Before _ _ Walk) Seen).
  - right. right. exists (steps ++ events),picks,out,L,n,frames,resume.
    exact (conj (walks_together _ _ _ Before _ _ Walk) Seen).
Qed.

Lemma proposition_boundary : forall i tau own h K k refute p a M cell n ds limits G Q env places ret,
  let N := (a,cell)::M in let F := Automatic a::K in let c := proposition_call refute a p k in
  let first := at_host i tau own h c F in let entry := (tau,Running c F (State N n)) in
  let leave := fun v => Leave (ret (CReturn v)) in
  let next := request_done a env places (fun u => Leave (ret u)) in
  owed i -> fit (environment i) -> client_at i first entry -> a < n ->
  NativeKernelLinear.builder_at N a ds limits G fuel_bound Linear.empty ->
  builder_links a N 1 0 0 0 2 0 3 0 ->
  fetch N (cache_field a) = Some (map_value T_values []) ->
  fetch N p = Some (enc_of_prop Q) -> root p < a ->
  NativeKernelTrees.prop_fits Q -> NativeKernelLinearSystem.admitted Q ->
  builder_answer a env places (fun u => Leave (ret u)) k ->
  (refute = true -> places = []) ->
  builder_boundary i first own a ret K \/
  exists events picks out d,
    let call := at_host i picks own out next F in
    host_walk first events call /\ client_at i call (picks,Running next F (State N d)) /\ a < d.
Proof.
  intros * leave next Ow Fit At Early Builder Links Empty Read Low Size Allowed Answer Last.
  destruct Q as [T x y| | | | | |];try contradiction.
  - destruct T as [w sign| | |];try contradiction.
    destruct (equation_prefix i tau own h F k refute p a N n ds limits G w sign x y env places ret
      Ow Fit At Builder Links Answer Read Low Size Early)
      as [[(events & picks & out & d & result & Exit)|
           (events & picks & out & L & key & t & J & cb & Walk & Seen & Current & Valid & Key)]|
          (_ & picks & out & q & f & lhs & d & rhs & j & source & term & t & holds & cb &
           start & Head & Seen & _ & Before & Later & End & Current & _ & Arg & Away & Small & Reply)].
    + left. left. exists events,picks,out,N,d,result. exact Exit.
    + left. right. left. exists events,picks,out,L,key,t,w,sign,J,cb.
      split;[exact Walk|]. split;[exact Seen|]. split;[|exact (conj Valid Key)].
      destruct (builder_tables _ _ _ _ _ _ _ _ _ _ Builder Current eq_refl eq_refl eq_refl) as (_ & Same & _).
      now rewrite Same.
    + destruct (builder_tables _ _ _ _ _ _ _ _ _ _ Builder Current eq_refl eq_refl eq_refl) as (_ & Same & _).
      destruct (truth_before_table i picks own out F k cb env places ret a N n q f lhs d rhs j source
        ds limits G term t holds Ow Fit Seen Early Before Later End Current
        (eq_trans Same Empty) Arg Away Small Reply Answer)
        as [Find|[(history & rho & last & clock & answer & Exit)|
            [(history & last & clock & Walk & Here & Time)|
             (history & last & clock & continuation & frames & L & Walk & Here & _)]]].
      * left. refine (boundary_prefix _ _ _ _ _ _ _ _ Head _). right. now left.
      * left. refine (boundary_prefix _ _ _ _ _ _ _ _ Head _). left.
        exists history,rho,last,N,clock,answer. exact Exit.
      * right. exists (start ++ history),picks,last,clock.
        split;[exact (walks_together _ _ _ Head _ _ Walk)|]. split;[exact Here|lia].
      * left. right. right. exists (start ++ history),picks,last,L,clock,frames,continuation.
        exact (conj (walks_together _ _ _ Head _ _ Walk) Here).
  - destruct (false_leaves (actual i) refute p a M cell n K k env places ret ds limits G fuel_bound
      Linear.empty Builder Answer Last Read) as (price & L & d & answer & Time & Exit).
    destruct (client_progress i entry [] (turn (actual i)) tau own h c F N n leave F (State L d) answer price
      ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) At Exit)
      as (steps & events & out & _ & _ & Move & _ & Seen).
    left. left. exists events,tau,out,L,d,answer. split;[exact Move|]. split;[exact Seen|lia].
Qed.

(* Successful literal tests consume a fact without accessing a table.
   The same Builder, including its empty cache, is passed to the next fact. *)
Theorem facts_before_member : forall i own ret K M a pc pl ps goal facts ds limits G Fs P cell,
  let N := (a,cell)::M in let F := Automatic a::K in let env := in_builder pc pl ps goal facts a in
  let leave := fun u => Leave (ret u) in
  owed i -> fit (environment i) ->
  fetch M goal = Some (enc_of_prop P) -> root goal < a ->
  NativeKernelTrees.prop_fits P -> NativeKernelLinearSystem.admitted P ->
  every NativeKernelTrees.prop_fits Fs -> every NativeKernelLinearSystem.admitted Fs ->
  NativeKernelLinear.builder_at N a ds limits G fuel_bound Linear.empty ->
  builder_links a N 1 0 0 0 2 0 3 0 ->
  fetch N (cache_field a) = Some (map_value T_values []) ->
  forall places j tau h k n,
    let cmd := builder_request a goal places k in let first := at_host i tau own h cmd F in
    j + List.length places = List.length Fs ->
    (forall l p Q, nth_error places l = Some p -> nth_error Fs (j+l) = Some Q ->
      root p < a /\ fetch M p = Some (enc_of_prop Q)) ->
    a < n -> builder_answer a env places leave k ->
    client_at i first (tau,Running cmd F (State N n)) -> builder_boundary i first own a ret K.
Proof.
  intros i own ret K M a pc pl ps goal facts ds limits G Fs P cell N F env leave Ow Fit Goal Earlier
    Fits Admit Sizes Valid Builder Links Empty places.
  induction places as [|p tail IH];intros j tau h k n cmd first Len Points Old Reply At.
  all: destruct (builder_choice M a goal Fs P _ j k Goal Earlier Fits Admit Sizes Valid Len Points)
    as (refute & q & Q & Eq & Read & Off & Size & Ok & Which).
  all: assert (Now : fetch ((a,cell)::M) q = Some (enc_of_prop Q))
    by (rewrite NativeCxxLogic.fetch_there by lia;exact Read).
  all: unfold first,cmd in At |- *;rewrite Eq in At |- *.
  all: destruct (proposition_boundary i tau own h K k refute q a M cell n ds limits G Q env _ ret
      Ow Fit At Old Builder Links Empty Now Off Size Ok Reply
      ltac:(destruct Which as [(Equal & _)|(rem & _ & Nope & _)];congruence))
    as [Done|(events & picks & held & d & Walk & Seen & Time)];[exact Done|].
  - destruct (system_before_leave (actual i) M d a cell ds limits G fuel_bound Linear.empty ret K Builder)
      as (v & cl & Move & Object).
    set (c := final_value a leave).
    set (entry := (picks,Running c F (State N d))).
    destruct (client_progress i entry [] (turn (actual i)) picks own held c F N d
      (fun z => Leave (ret (CReturn z))) F (State ((a,cl)::M) d) (system_ok v) []
      ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) Seen Move)
      as (steps & out & live & _ & _ & Pass & _ & AtEnd).
    left. exists (events ++ out),picks,live,((a,cl)::M),d,(system_ok v).
    split;[exact (walks_together _ _ _ Walk _ _ Pass)|exact (conj AtEnd Time)].
  - destruct (fact_tail a M cell j p tail Fs Len Points) as (LaterPoints & Typed).
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
    destruct (builder_turn (actual i) pc pl ps goal facts a tail leave F N d fields Obj Typed)
      as (cb & Text & Reply').
    set (c := visit_facts arithmetic_kind env tail leave).
    set (entry := (picks,Running c F (State N d))).
    set (next := builder_request a goal tail cb).
    destruct (client_progress i entry [] (turn (actual i)) picks own held c F N d
      (fun _ => next) F (State N d) (Normal (RVal VUnit)) []
      ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) Seen Text)
      as (steps & out & live & _ & _ & Pass & _ & Here).
    exact (boundary_prefix _ _ _ _ _ _ _ _ (walks_together _ _ _ Walk _ _ Pass)
      (IH (S j) picks live cb d ltac:(cbn [List.length] in Len;lia) LaterPoints Time Reply' Here)).
Qed.

Definition returned_builder i init es z a :=
  exists prefix entry suffix picks own held K ret M d answer,
    let leave := fun v => Leave (ret (CReturn v)) in
    let final := response_point (actual i) picks own held leave (Automatic a::K) answer 0 in
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\
    runs entry suffix z /\ on_client entry final /\ a < d /\
    client_at i final (picks,ends leave (Automatic a::K) (State M d) answer).

Theorem builder_until_dispatch : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> before_dispatch (initial i init) es ->
  forall r b site u rho cmd J held mem,
  let dest := at_host i rho held mem cmd J in
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  declaration_path i init es z (src held mem) a ->
  first_builder_call i init es z a ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/
    (~ In a (map fst (memory (src held mem))) /\ returned_builder i init es z a).
Proof.
  intros * Ready Ow Fit Earlier Prior Quiet. intros * End Table Path
    (Q & prefix & mid & post & tau & own & h & K & k & pc & pl & ps & goal & facts & ret & q & f &
     count & M & ds & limits & G & Fs & P & places & refute & p & Split & Start & Tail &
     (front & origin & entry & arm & st & route & replies & Cut & Begin & Here & Time & Skip & Moves) &
     On & At & Builder & Links & _ & _ & _ & _ & Eq & Reply & Goal & Low & Size & Ok & _ & Sizes &
     Allowed & Len & Points & _).
  set (cell := Cell 0 (NativeUnrTableBuilder.empty_builder pc pl q f count)).
  set (N := (a,cell)::M).
  assert (Empty : fetch N (cache_field a) = Some (map_value T_values [])).
  { unfold N,fetch. cbn [root NativeCxxValue.member at_cell lookup]. now rewrite Nat.eqb_refl. }
  assert (Seen : client_at i (at_host i tau own h (builder_request a goal places k) (Automatic a::K))
    (tau,Running (builder_request a goal places k) (Automatic a::K) (State N (S a)))).
  { rewrite Eq. exact At. }
  destruct (facts_before_member i own ret K M a pc pl ps goal facts ds limits G Fs P cell Ow Fit
    Goal Low Size Ok Sizes Allowed Builder Links Empty places 0 tau h k (S a) Len Points
    (Nat.lt_succ_diag_r a) Reply Seen)
    as [(events & picks & out & L & d & answer & Walk & Back & Later)|
        [(events & picks & out & L & key & t & w & sign & F & next0 & Walk & Back & Cache & Valid & Key)|
         (events & picks & out & L & n & F & resume & Walk & Back)]].
  all: rewrite Eq in Walk.
  - right. split.
    + exact (builder_left i init es z a Ready Ow Fit Earlier prefix post mid _ events
      picks own out K ret d answer L r b site u rho cmd J held mem Split Start Tail On
        Walk Back Later End Table).
    + assert (Call : calling (snd z) = Some dest).
      { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
      destruct (to_next_call _ _ _ Walk _ _ _ _ Tail On Call) as (pt & rest & Parts & Head & After & AtExit).
      exists (prefix ++ events),pt,rest,picks,own,out,K,ret,L,d,answer.
      split;[now rewrite Split,Parts,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Start Head)|].
      exact (conj After (conj AtExit (conj Later Back))).
  - assert (All : es = front ++ route ++ post) by now rewrite Split,Cut,app_assoc.
    destruct (lookup_in_run i init es z a Ready Ow Fit Earlier front origin (route ++ events)
      entry arm st replies picks own out F next0 key w sign t L r b site u rho cmd J held mem
      Begin Here Time (walks_together _ _ _ Moves _ _ Walk)
      (ex_intro _ (route ++ post) (conj All
        (routed_join _ _ _ _ _ Skip Tail)))
      Back Cache Valid Key End Table Path) as [Done|Lookup];[now left|].
    destruct Lookup as (pre & x & rest & tau0 & old & h0 & frames & cb & index & j & s & value & heap &
      Short & EqRun & Run & _ & Calling & _).
    destruct rest as [|e tail].
    + rewrite app_nil_r in EqRun. rewrite EqRun in Short. lia.
    + exfalso. rewrite (Quiet pre x e tail EqRun Run) in Calling. discriminate.
  - assert (Call : calling (snd z) = Some dest).
    { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
    destruct (to_next_call _ _ _ Walk _ _ _ _ Tail On Call) as (pt & rest & Parts & Head & After & AtBegin).
    left. refine (impossible_first i init es z a Ready Ow Fit Earlier Prior Quiet
      (prefix ++ events) pt rest picks own out F resume L n r b site u rho cmd J held mem _
      (routed_join _ _ _ _ _ Start Head) AtBegin After Back End Table). now rewrite Split,Parts,app_assoc.
Qed.

Definition after_builder_leave i init es z held mem cmd :=
  initial_builder i init es z held mem cmd /\
  exists a, declaration_path i init es z (src held mem) a /\
    first_builder_call i init es z a /\
    ~ In a (map fst (memory (src held mem))) /\ returned_builder i init es z a.

Local Abbreviation past_to i init pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i init) d).

(* Every first member request inside a live arithmetic Builder now has
   a row origin, including after any number of literal facts. *)
Theorem table_with_builder_returns :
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
          row_origin i init n (fst r) cmd s \/ after_builder_leave i init es z own h cmd))) ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/
   after_payment i init n (fst r) cmd s \/ after_subscript i init n (fst r) cmd s \/
   active_sum i init es z (fst r) cmd s \/ live_checker i init es z (fst r) cmd s) ->
  m7 sorted_table.
Proof.
  intro Other. apply table_with_initial_builder.
  intros i init Ready pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Prior More Linear.
  apply (Other i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request Prior More).
  intro Live. destruct (Linear Live) as [Done|(Active & Previous)];[now left|].
  right. split;[exact Active|]. intro Quiet.
  destruct (Previous Quiet) as [Done|Initial];[now left|].
  pose proof Initial as ((a & Path & Call & _) & _).
  assert (Table : at_table p = true).
  { destruct Live as (prefix & post & prev & armed & entry & replies & sigma & old & h0 & k & ret & frames & env &
      pc & addr & goal & pl & l & U & V & W & X & Y & ds & limits & G & assumptions & facts & proof & P &
      t & ty & A & ar & arg & r0 & flag & site0 & us & rho & J & _ & _ & _ & End & Here & _).
    exact (eq_trans (f_equal (fun state : NativeUnrTableRouting.point =>
      at_table (A.client_point (fst (snd state)))) End) Here). }
  destruct (builder_until_dispatch i init es z a Ready (proj1 (proj2 View)) (proj1 (proj2 (proj2 View)))
    Earlier Prior Quiet r b site u tau cmd K own h eq_refl Table Path Call) as [Done|Left];[now left|].
  right. split;[exact Initial|]. exists a. exact (conj Path (conj Call Left)).
Qed.
