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
From CppL Require Import NativeUnrTableCheckRoot NativeUnrTableCheckLifetime NativeUnrTableFirstLookup NativeUnrTableSystemResume
  NativeUnrTableTruthLookup NativeUnrTableInitialBuilder NativeUnrTableCacheMiss NativeUnrTableConstraintReturn.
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

Definition reached_impossible i init (es : list event) z a :=
  exists prefix entry suffix picks own held F resume L n,
    let cmd := impossible_call a resume in let call := at_host i picks own held cmd F in
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\
    on_client entry call /\ runs entry suffix z /\
    client_at i call (picks,Running cmd F (State L n)).

(* The system path reaches a real lookup or contradiction before this
   member. All earlier completed Builders have resumed their callers. *)
Theorem builder_until_constraint : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall r b site u rho cmd J held mem,
  let dest := at_host i rho held mem cmd J in
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  declaration_path i init es z (src held mem) a ->
  first_builder_call i init es z a ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/
  ((resumed_miss i init es z a \/ reached_impossible i init es z a /\
      (pending_expression i init es z \/ resumed_constraint i init es z a)) /\
   (before_dispatch (initial i init) es -> row_origin i init (List.length es) (fst r) cmd (src held mem))).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Table Path
    (Q & prefix & mid & post & tau & own & h & K & k & pc & pl & ps & goal & facts & ret & q & f &
     count & M & ds & limits & G & Fs & P & places & refute & p & Split & Start & Tail &
     (front & origin & entry & arm & st & route & replies & Cut & Begin & Here & Time & Skip & Moves) &
     On & At & Builder & Links & _ & _ & _ & _ & Eq & Reply & Goal & Low & Size & Ok & _ & Sizes &
     Allowed & Len & Points & Operation & _).
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct Operation as [bound Operation].
  destruct Operation as
    [(events & picks & out & L & key & t & w & sign & F & next0 & Walk & Back & Cache & Valid & Key & cl & Prepared)|
     (events & picks & out & L & n & F & resume & Walk & Back & ds1 & lm1 & G1 & cl1 & Current & _)].
  - assert (All : es = front ++ route ++ post) by now rewrite Split,Cut,app_assoc.
    destruct (lookup_position i init es z a Ready Ow Fit Earlier front origin (route ++ events)
      entry arm st replies picks own out F next0 key w sign t L r b site u rho cmd J held mem
      Begin Here Time (walks_together _ _ _ Moves _ _ Walk)
      (ex_intro _ (route ++ post) (conj All
        (routed_join _ _ _ _ _ Skip Tail)))
      Back Cache Valid Key End Table Path) as [Done|Lookup];[now left|].
    destruct Lookup as (pre & x & e & rest & EqRun & Run & After & AtLookup & Len0 & _).
    destruct (empty_lookup_in_run _ _ _ _ _ Ready Ow Fit Earlier Prior
      pre x e rest picks own out F next0 key w sign t L rho held mem cmd J
      ret (Automatic a::K) ((a,cl)::M) (List.length front) (Nat.pred fuel_bound) Linear.empty
      EqRun Run After AtLookup Call Back Cache Valid Key Len0 Prepared) as [Done|(ty & _ & Miss)].
    + rewrite End in Done. now left.
    + right. split;[left;do 9 eexists;exact Miss|]. intro Quiet.
      rewrite (Quiet pre x e rest EqRun Run) in AtLookup. discriminate.
  - destruct (to_next_call _ _ _ Walk _ _ _ _ Tail On Call) as (pt & rest & Parts & Head & After & AtBegin).
    assert (At0 : on_client origin entry) by (exists st;now rewrite Here).
    destruct (client_state i init front origin Begin entry At0) as (flag & old & number & Base).
    assert (Zero : number = 0) by (rewrite Here in Base;now injection Base). subst number.
    destruct (client_gap _ _ _ Moves _ _ _ _ Base Skip) as (_ & first & owner & AtMid).
    destruct (client_gap _ _ _ Walk _ _ _ _ AtMid Head) as (_ & armed & site0 & AtCall).
    assert (Shape : es = (prefix ++ events) ++ rest) by now rewrite Split,Parts,app_assoc.
    pose proof (routed_join _ _ _ _ _ Start Head) as Before.
    destruct (impossible_in_run i init es z a Ready Ow Fit Earlier Prior
      (prefix ++ events) pt rest armed site0 picks own out F resume L n r b site u rho cmd J held mem
      Shape Before AtCall After Back End Table ltac:(do 5 eexists;exact Current)) as [Done|Next];[now left|].
    right. split.
    + right. split.
      2: { destruct Next as [Wait|Returned];[now left|right;do 6 eexists;exact Returned]. }
      exists (prefix ++ events),pt,rest,picks,own,out,F,resume,L,n.
      exact (conj Shape (conj Before (conj AtBegin (conj After Back)))).
    + intro Quiet.
      refine (impossible_first i init es z a Ready Ow Fit Earlier Prior Quiet
        (prefix ++ events) pt rest picks own out F resume L n r b site u rho cmd J held mem _
        (routed_join _ _ _ _ _ Start Head) AtBegin After Back End Table). now rewrite Split,Parts,app_assoc.
Qed.

(* The system path reaches a real lookup or contradiction before this
   member. All earlier completed Builders have resumed their callers. *)
Theorem builder_until_miss : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall r b site u rho cmd J held mem,
  let dest := at_host i rho held mem cmd J in
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  declaration_path i init es z (src held mem) a ->
  first_builder_call i init es z a ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/
  ((resumed_miss i init es z a \/ reached_impossible i init es z a) /\
   (before_dispatch (initial i init) es -> row_origin i init (List.length es) (fst r) cmd (src held mem))).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Table Path Call.
  destruct (builder_until_constraint i init es z a Ready Ow Fit Earlier Prior
    r b site u rho cmd J held mem End Table Path Call) as [Done|[Next First]];[now left|].
  right. split;[|exact First]. destruct Next as [Miss|[Scan _]];[now left|now right].
Qed.

Theorem builder_until_dispatch : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> before_dispatch (initial i init) es ->
  forall r b site u rho cmd J held mem,
  let dest := at_host i rho held mem cmd J in
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  declaration_path i init es z (src held mem) a ->
  first_builder_call i init es z a ->
  row_origin i init (List.length es) (fst r) cmd (src held mem).
Proof.
  intros * Ready Ow Fit Earlier Prior Quiet. intros * End Table Path Call.
  destruct (builder_until_miss i init es z a Ready Ow Fit Earlier Prior
    r b site u rho cmd J held mem End Table Path Call) as [Done|[_ First]].
  - exact Done.
  - exact (First Quiet).
Qed.

Local Abbreviation past_to i init pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i init) d).

(* A completed empty lookup has passed both physical receivers. The remaining
   client is exactly the miss branch of the captured Builder::value body. *)
Theorem table_with_polynomial :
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
       (exists a, declaration_path i init es z s a /\ first_builder_call i init es z a /\
         (resumed_miss i init es z a /\ after_polynomial i init es z a \/ reached_impossible i init es z a /\
           (pending_expression i init es z \/ resumed_constraint i init es z a))) /\
       (before_dispatch (initial i init) es -> row_origin i init n (fst r) cmd s))) ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/
   after_payment i init n (fst r) cmd s \/ after_subscript i init n (fst r) cmd s \/
   active_sum i init es z (fst r) cmd s \/ live_checker i init es z (fst r) cmd s) ->
  m7 sorted_table.
Proof.
  intro Other. apply table_with_initial_builder.
  intros i init Ready pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Prior More Linear.
  apply (Other i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request Prior More).
  intro Live. destruct (Linear Live) as [Done|(Active & _)];[now left|].
  pose proof Active as ((a & Path & Call & _) & _).
  assert (Table : at_table p = true).
  { destruct Live as (prefix & post & prev & armed & entry & replies & sigma & old & h0 & k & ret & frames & env &
      pc & addr & goal & pl & l & U & V & W & X & Y & ds & limits & G & assumptions & facts & proof & P &
      t & ty & A & ar & arg & r0 & flag & site0 & us & rho & J & _ & _ & _ & End & Here & _).
    exact (eq_trans (f_equal (fun state : NativeUnrTableRouting.point =>
      at_table (A.client_point (fst (snd state)))) End) Here). }
  destruct (builder_until_constraint i init es z a Ready (proj1 (proj2 View)) (proj1 (proj2 (proj2 View)))
    Earlier Prior r b site u tau cmd K own h eq_refl Table Path Call) as [Done|[Next FirstAt]];[now left|].
  right. split;[exact Active|]. split;[|exact FirstAt]. exists a. split;[exact Path|]. split;[exact Call|].
  destruct Next as [Miss|Scan];[left|now right]. split;[exact Miss|].
  refine (polynomial_in_run i init es z a p (proj1 (proj2 View)) (proj1 (proj2 (proj2 View))) _ Miss).
  change ((if at_table p then Some p else None) = Some p). now rewrite Table.
Qed.

Theorem table_with_constraint_returns :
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
       (exists a, declaration_path i init es z s a /\ first_builder_call i init es z a /\
         (resumed_miss i init es z a \/ reached_impossible i init es z a /\
           (pending_expression i init es z \/ resumed_constraint i init es z a))) /\
       (before_dispatch (initial i init) es -> row_origin i init n (fst r) cmd s))) ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/
   after_payment i init n (fst r) cmd s \/ after_subscript i init n (fst r) cmd s \/
   active_sum i init es z (fst r) cmd s \/ live_checker i init es z (fst r) cmd s) ->
  m7 sorted_table.
Proof.
  intro Other. apply table_with_polynomial.
  intros i init Ready pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Prior More Linear.
  apply (Other i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request Prior More).
  intro Live. destruct (Linear Live) as [Done|(Active & (a & Path & Call & Next) & FirstAt)];[now left|].
  right. split;[exact Active|]. split;[|exact FirstAt]. exists a. split;[exact Path|]. split;[exact Call|].
  destruct Next as [[Miss _]|Scan];[now left|now right].
Qed.

Theorem table_with_cache_miss :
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
       (exists a, declaration_path i init es z s a /\ first_builder_call i init es z a /\
         (resumed_miss i init es z a \/ reached_impossible i init es z a)) /\
       (before_dispatch (initial i init) es -> row_origin i init n (fst r) cmd s))) ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/
   after_payment i init n (fst r) cmd s \/ after_subscript i init n (fst r) cmd s \/
   active_sum i init es z (fst r) cmd s \/ live_checker i init es z (fst r) cmd s) ->
  m7 sorted_table.
Proof.
  intro Other. apply table_with_constraint_returns.
  intros i init Ready pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Prior More Linear.
  apply (Other i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request Prior More).
  intro Live. destruct (Linear Live) as [Done|(Active & (a & Path & Call & Next) & FirstAt)];[now left|].
  right. split;[exact Active|]. split;[|exact FirstAt]. exists a. split;[exact Path|]. split;[exact Call|].
  destruct Next as [Miss|[Scan _]];[now left|now right].
Qed.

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
       (before_dispatch (initial i init) es -> row_origin i init n (fst r) cmd s))) ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/
   after_payment i init n (fst r) cmd s \/ after_subscript i init n (fst r) cmd s \/
   active_sum i init es z (fst r) cmd s \/ live_checker i init es z (fst r) cmd s) ->
  m7 sorted_table.
Proof.
  intro Other. apply table_with_cache_miss.
  intros i init Ready pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Prior More Linear.
  apply (Other i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request Prior More).
  intro Live. destruct (Linear Live) as [Done|(Active & _ & FirstAt)];[now left|].
  right. exact (conj Active FirstAt).
Qed.

(* The failed polynomial branch has already gone back through this
   invocation's checker. A request still in the miss uses a live,
   initialized Expression. *)
From CppL Require Import NativeUnrTableRegistrationFlow NativeUnrTableFieldFrame NativeUnrTableCombination
  NativeUnrTablePathBorrow NativeUnrTablePathFind NativeUnrTablePathRecurse NativeUnrTableSecured
  NativeUnrTableCopiedRows NativeUnrTableDispatch NativeUnrTableQueries NativeUnrTableSites
  NativeUnrTablePathState NativeUnrTableRegistrationNext NativeUnrTableCacheMiss.
From CppL Require NativeUnrTableCacheTag NativeUnrBufferAgreement.
Local Opaque found_after NativeUnrTableRegistrationInput.division_stack.

Lemma receiver_read : forall R M c D p id arg args k,
  NativeUnrTableReceivers.linked R M c D (Invoke id (RLoc p :: arg :: args) k) ->
  exists v, fetch M p = Some v.
Proof.
  intros * Link. inversion Link;subst.
  all: first [match goal with H : map_at _ _ _ (State ?L ?n) ?place |- exists v, fetch ?L ?place = _ =>
              eexists;exact (map_fetch _ _ _ _ _ H) end
             |eexists;eassumption].
Qed.

Lemma no_field_receipt : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall a f R v back,
  calls_before (reads_field (NativeCxxValue.member (at_cell a) f)) i init a n ->
  ~ NativeUnrTableFieldFrame.member_saved i init n (NativeCxxValue.member (at_cell a) f) R v back.
Proof.
  intros * Ready Ow Fit Earlier Prior a f R v back No
    (pre & u & node & tau & own & h & K & id & args & k & site & fs & out &
     Lt & Run & Call & _ & _ & Mut & Target & _).
  destruct (writing_arguments _ _ _ _ _ Target) as (val & tail & ->).
  destruct (prior_link (storage_at_launch NativeUnrTableCacheTag.launched_cache)
     _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _ Lt Run Call)
    as (pi & Past & View & _ & Link).
  destruct (receiver_read _ _ _ _ _ _ _ _ _ Link) as [obj Read].
  assert (Seen : client_at i (at_host i tau own h (Invoke id (RLoc (NativeCxxValue.member (at_cell a) f)::val::tail) k) K)
      (tau,Running (Invoke id (RLoc (NativeCxxValue.member (at_cell a) f)::val::tail) k) K (src own h))).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read (running_below _ _ _ _ _ _ _ _ Seen)) as Time.
  assert (Old : a < NativeUnrTableRouting.clock (u,node)).
  { destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i)) (begun i init)
      (Stay _ _ _ _) (Nat.lt_le_incl _ _ Lt) (Reached _ _ _ _ _ _ _)
      (P.first _ _ _ Ow Fit)) as (pi1 & d & _ & Actual & _).
    destruct (called _ _ Call) as (b & old & p & rs & replies & -> & Table).
    unfold NativeUnrTableRouting.clock. rewrite <- (P.on_time _ _ _ Actual).
    set (cmd := Invoke id (RLoc (NativeCxxValue.member (at_cell a) f)::val::tail) k) in *.
    change (B.observes i p d /\ p = at_host i tau own h cmd K /\ rs = []) in Actual.
    destruct Actual as [Base [-> _]].
    rewrite (running_source i tau own h cmd K d Base). exact Time. }
  specialize (No _ _ _ _ _ _ _ _ _ Run Lt Old Call _ eq_refl). congruence.
Qed.

Lemma no_variable_receipt : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall a R v back, reads_from i init a n ->
  ~ NativeUnrTableFieldFrame.member_saved i init n (vars a) R v back.
Proof.
  intros * Ready Ow Fit Earlier Prior a R v back Reads.
  exact (no_field_receipt _ _ _ Ready Ow Fit Earlier Prior a F_variables_ R v back
    (reads_each_field _ _ _ _ Reads _)).
Qed.
Lemma variable_at_birth : forall i init es z a s,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  declaration_path i init es z s a ->
  fetch (memory s) (vars a) = Some (map_value T_variables []) ->
  reads_from i init a (List.length es) ->
  known_read i init (List.length es) (fst (fst z)) s (vars a).
Proof.
  intros * Ready Ow Fit Earlier Prior Path Get Reads.
  assert (Live : In a (map fst (memory s))).
  { unfold fetch in Get. change (root (vars a)) with a in Get.
    destruct (lookup a (memory s)) as [cell|] eqn:Look;[|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Look)). }
  pose proof (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier (conj Path Live)) as Life.
  exact (proj2 (builder_rows NativeUnrTableCacheTag.launched_cache i init Ready Ow Fit
    es z s a F_variables_ Earlier Prior Life (or_intror (or_introl eq_refl)))
    (fun R v back => no_variable_receipt i init _ Ready Ow Fit Earlier Prior a R v back Reads)
    T_variables Get).
Qed.

From CppL Require Import NativeUnrTablePathMove NativeUnrTablePathContinuation NativeUnrTablePathProduct
  NativeUnrTablePathConversion NativeUnrTablePathReturn NativeUnrTablePathCoverage NativeUnrTableDepth
  NativeUnrTableRegistrationBound NativeUnrTableRegistrationHost NativeUnrTableRegistrationPhysical NativeUnrTableRegistrationClient
  NativeUnrTableRegistrationFlow NativeUnrTablePathState NativeUnrTablePathBorrow NativeUnrTablePathRecurse
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationNext NativeUnrTableCacheMiss.
From CppL Require NativeKernelLinearConstraints NativeCxxHeapLogic Normalize.
Lemma first_variable_origin : forall prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in let s := src own h in
  z = (r,(A.Point (b,AtClient site p) p [] u,0)) ->
  declaration_path i init es z s a ->
  forall {carry}, factor_at_with prefix_rows carry i init es z a [] ->
  row_origin i init (List.length es) (fst r) cmd s.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Path carry
    (prefix & x & rho & held & mem & J & f & tail & ty & q & n & w & sign & key & k & M & c &
     ds & limits & G & budget & Cut & Start & Rem & Call & Here & Model & Valid & Key &
     Empty & Tick & Low & Site & _ & _ & _ & _ & _ & Reads).
  destruct (calling_client _ _ Call) as [st At].
  assert (Same : x = z) by now inversion Rem. rewrite Same,End in At. unfold p in At.
  cbn [snd fst A.active] in At. injection At as Eq1 Eq2 Eq3 Eq4 Eq5 Eq6.
  subst rho cmd K held mem.
  assert (Memory : s = State M c)
    by exact (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Here).
  assert (Get : fetch (memory s) (vars a) = Some (map_value T_variables [])) by (rewrite Memory;exact Empty).
  rewrite app_nil_r in Cut. subst prefix.
  pose proof (variable_at_birth i init es z a s Ready Ow Fit Earlier Prior Path Get Reads) as Known.
  rewrite End in Known. right. right. right. right. left.
  exists (vars a),T_variables,[]. split.
  - split;[exact Get|]. left. split;[reflexivity|]. left. exact Known.
  - right. split;[reflexivity|]. exists [],f,w,sign,key.
    split;[reflexivity|]. split;[exact I|]. split;[rewrite Memory;exact Key|].
    split;[exact Valid|]. left. eexists. reflexivity.
Qed.

Definition variable_miss_using prefix_rows (carry : (nat -> bool) -> NativeCxxLogic.heap -> nat -> (rv -> command) -> list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop) i init es z a :=
  exists prefix entry suffix tau own h K f tail ty q n w s u k M c ds limits G r,
    let cmd := on_miss a (borrowed ty q) n f tail in
    let frames := Automatic f :: division_stack n k K in
    let first := at_host i tau own h cmd frames in
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\ runs entry suffix z /\
    (exists site, snd entry = (A.outside false site first,0)) /\
    client_at i first (tau,Running cmd frames (State M c)) /\
    NativeKernelLinear.builder_at M a ds limits G r (NativeUnrTableFreshTerms.constraints_only prefix_rows) /\
    NativeKernelLinearValues.key_fits (w,s,u) /\ fetch M (at_cell f) = Some (enc_typed w s u) /\
    fetch M (vars a) = Some (map_value T_variables []) /\ S f <= c /\ a < f /\
    kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) /\
    fetch M ty = Some (type_value w s) /\ root ty <> a /\ root ty <> f /\
    Syntax.int_ty_ok w s = true /\
    (exists parts, u = Normalize.rfactors w s parts /\ fetch M q = Some (factor_vector parts) /\
      root q <> a /\ root q <> f /\ NativeCxxValue.path q <> [] /\
      factor_frame a M n f w s parts r ty k K /\ carry own M n k K ty w s parts) /\
    reads_from i init a (List.length prefix).

Definition variable_miss_with prefix_rows (carry : nat -> (rv -> command) -> list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop) :=
  variable_miss_using prefix_rows (fun _ _ => carry).

Definition variable_miss prefix_rows := variable_miss_with prefix_rows (fun _ _ _ _ _ _ _ => True).

Lemma variable_find_using : forall prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall r b site u tau cmd K own h e rest,
  let p := at_host i tau own h cmd K in let s := src own h in
  z = (r,(A.Point (b,AtClient site p) p [] u,0)) ->
  calling (snd z) = Some p ->
  declaration_path i init es z s a ->
  forall {carry}, factor_at_using prefix_rows carry i init es z a (e::rest) ->
  row_origin i init (List.length es) (fst r) cmd s \/ variable_miss_using prefix_rows carry i init es z a.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * Eq End Path carry
    (prefix & [data node] & rho & held & mem & J & f & tail & ty & q & n & w & sign & key & k & M & c &
     ds & limits & G & budget & Cut & Start & Rem & Here & At & Model & Valid & Key &
     Empty & Tick & Low & Site & Typed & Apart & TKey & Width & Factors & Reads).
  subst c. set (arg := borrowed ty q) in *.
  set (next := found_after a arg n tail w sign key f) in *.
  set (frames := Automatic f :: division_stack n k J) in *.
  set (first := at_host i rho held mem (find_call a f next) frames) in *.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as Source.
  assert (Lt : List.length prefix < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
  destruct (empty_read _ _ _ Ready Ow Fit Earlier Prior prefix data node e rest z p rho held mem
    frames 135 [RLoc (vars a);RLoc (at_cell f)] next M (S f) (vars a) T_variables
    Lt Start Here Rem End Source eq_refl eq_refl Empty)
    as (_ & st & slot & tag & fs & x & post & out & back & Split & Head & Rest & Found & Text &
      Returned & _ & _ & Addr & Stored).
  destruct (fetched_rows (State M (S f)) (vars a) _ _ _ [] Empty) as (g & Map).
  destruct (find_empty_back i (fst data) rho held mem frames (vars a) T_variables f next w sign key M g slot tag st fs out back
    eq_refl eq_refl At Addr Stored Found Text Map Valid Key)
    as (picks & saved & d & Time & Same & Seen).
  subst back. pose proof (map_clock _ _ _ _ _ d Map) as MapD.
  destruct (branch_at a arg n tail w sign key f 0 g M d frames [] MapD ltac:(lia))
    as (resume & Into & Leave).
  destruct (Into i picks held saved Seen) as (events & live & _ & Walk & _ & Store).
  destruct x as [firstData state]. cbn [snd] in Returned. subst state.
  destruct (client_prefix _ _ _ Walk firstData out post z p Rest End)
    as (after & suffix & Parts & Skip & Remaining).
  set (top := Automatic d :: frames).
  set (last := at_host i picks held live (end_call a resume) top).
  set (pt := (after,(A.outside false out last,0))) in *.
  assert (Call : calling (snd pt) = Some last) by reflexivity.
  set (pre := prefix ++ fs ++ events).
  assert (Whole : es = pre ++ suffix) by (unfold pre;now rewrite Cut,Split,Parts,!app_assoc).
  assert (Reach : runs (initial i init) pre pt)
    by exact (routed_join _ _ _ _ _ Start (routed_join _ _ _ _ _ Head Skip)).
  assert (Read : reads_from i init a (List.length pre)).
  { pose proof (member_reads i init a prefix (data,node) first st fs out _ rho held mem frames 135
      [RLoc (vars a);RLoc (at_cell f)] next Start Here eq_refl eq_refl Found Text Reads) as FromFind.
    unfold pre. rewrite !length_app,Nat.add_assoc. rewrite <- length_app in FromFind |- *.
    exact (client_reads _ _ _ (prefix ++ fs) _ _ _ _ (routed_join _ _ _ _ _ Start Head)
      (ex_intro _ out eq_refl) Walk FromFind). }
  pose proof (fresh_map _ _ _ _ _ (vars a) d (Cell 0 (VIter (stamped g (vars a)) 0)) (S (S d))
    ltac:(change (a <> d);lia) MapD) as Fresh.
  pose proof (map_fetch _ _ _ _ _ Fresh) as Get.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Store) as Mem.
  destruct suffix as [|j rest1].
  - assert (Same : pt = z) by now inversion Remaining.
    assert (Hit : Some p = Some last) by (rewrite <- End,<- Same;exact Call).
    unfold p,last in Hit. injection Hit as Eq1 Eq2 Eq3 Eq4 Eq5. subst tau cmd K own h.
    rewrite app_nil_r in Whole. rewrite <- Whole in Read.
    assert (Visible : fetch (memory s) (vars a) = Some (map_value T_variables [])).
    { unfold s. rewrite Mem. exact Get. }
    pose proof (variable_at_birth i init es z a s Ready Ow Fit Earlier Prior Path Visible Read) as Known.
    rewrite Eq in Known. left. do 6 right. exists (vars a). split;[reflexivity|].
    right. exists (vars a),T_variables,[]. split;[apply NativeKernelCells.same_place_refl|].
    right. split;[exact Visible|]. left. split;[reflexivity|]. left. exact Known.
  - right.
    set (N := memory (after_find M d 0 g a)).
    destruct (empty_read _ _ _ Ready Ow Fit Earlier Prior pre after (A.outside false out last,0)
      j rest1 z p picks held live top 134 [RLoc (vars a)] resume N (S (S d)) (vars a) T_variables
      ltac:(rewrite Whole,length_app;cbn [List.length];lia) Reach Call Remaining End Mem eq_refl eq_refl Get)
      as (_ & st1 & slot1 & tag1 & fs1 & x1 & post1 & out1 & back & Split1 & Head1 & Rest1 & Found1 & Text1 &
        Returned1 & _ & _ & Addr1 & Stored1).
    destruct (query_empty_back i (fst after) picks held live top (vars a) T_variables 134 resume N
       (S (S d)) g slot1 tag1 st1 fs1 out1 back (or_intror (or_intror eq_refl))
       Store Addr1 Stored1 Found1 Text1 Fresh)
       as (saved1 & Same & Seen1).
    subst back. cbn [List.length Nat.eqb] in Leave.
    destruct (Leave i picks held saved1 Seen1) as (es1 & live1 & _ & Walk1 & _ & Store1).
    destruct x1 as [second state]. cbn [snd] in Returned1. subst state.
    destruct (client_prefix _ _ _ Walk1 second out1 post1 z p Rest1 End)
      as (final & suffix & Parts1 & Skip1 & Tail1).
    eexists (pre ++ fs1 ++ es1),_,suffix,picks,held,live1,J,f,tail,ty,q,n,w,sign,key,k,M,(S (S d)),ds,limits,G,budget.
    split;[now rewrite Whole,Split1,Parts1,!app_assoc|].
    split;[exact (routed_join _ _ _ _ _ Reach (routed_join _ _ _ _ _ Head1 Skip1))|].
    split;[exact Tail1|]. split;[now exists out1|]. split;[exact Store1|].
    split;[exact Model|]. split;[exact Valid|]. split;[exact Key|]. split;[exact Empty|].
    split;[lia|]. split;[exact Low|]. split;[exact Site|].
    split;[exact Typed|]. split;[exact Apart|]. split;[exact TKey|]. split;[exact Width|].
    split;[exact Factors|].
    pose proof (member_reads i init a pre pt last st1 fs1 out1 _ picks held live top 134
      [RLoc (vars a)] resume Reach Call eq_refl eq_refl Found1 Text1 Read) as FromEnd.
    rewrite !length_app,Nat.add_assoc. rewrite <- length_app in FromEnd |- *.
    exact (client_reads _ _ _ (pre ++ fs1) _ _ _ _ (routed_join _ _ _ _ _ Reach Head1)
      (ex_intro _ out1 eq_refl) Walk1 FromEnd).
Qed.

Lemma variable_find_in_run : forall prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall r b site u tau cmd K own h e rest,
  let p := at_host i tau own h cmd K in let s := src own h in
  z = (r,(A.Point (b,AtClient site p) p [] u,0)) ->
  calling (snd z) = Some p ->
  declaration_path i init es z s a ->
  forall {carry}, factor_at_with prefix_rows carry i init es z a (e::rest) ->
  row_origin i init (List.length es) (fst r) cmd s \/ variable_miss_with prefix_rows carry i init es z a.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * Eq End Path carry.
  exact (variable_find_using prefix_rows i init es z a Ready Ow Fit Earlier Prior
    r b site u tau cmd K own h e rest Eq End Path (fun _ _ => carry)).
Qed.


Local Transparent NativeUnrTableRegistrationInput.division_stack.

Lemma first_registration : forall prefix_rows i init es z a,
  owed i -> first_builder_call i init es z a ->
  forall tau own h K f tail ty q n w s parts k M c ds limits G r,
  let arg := borrowed ty q in let u := Normalize.rfactors w s parts in
  let cmd := on_miss a arg n f tail in
  let F := Automatic f :: division_stack n k K in
  let first := at_host i tau own h cmd F in
  let idx := S c in let J := Automatic idx :: F in
  let P := new_local M idx [] in
  client_at i first (tau,Running cmd F (State M c)) ->
  NativeKernelLinear.builder_at M a ds limits G r (NativeUnrTableFreshTerms.constraints_only prefix_rows) ->
  NativeKernelLinearValues.key_fits (w,s,u) -> fetch M (at_cell f) = Some (enc_typed w s u) ->
  fetch M (vars a) = Some (map_value T_variables []) -> S f <= c -> a < f ->
  kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> f ->
  Syntax.int_ty_ok w s = true ->
  fetch M q = Some (factor_vector parts) -> root q <> a -> root q <> f -> NativeCxxValue.path q <> [] ->
  (exists trail mem d err L, NativeCxxLogic.only_allocation err /\
    let target := (actual i,(tau,NativeUnrBufferHost.PUnwound err J own mem)) in
    (L = P \/ assign true P (variables_at a) (appended [] (variable_fields w s u)) = Some L) /\
    host_walk first trail target /\ client_at i target (tau,Unwound err J (State L d))) \/
  (exists trail picks mem b N test ok bad result yes no fields,
    let cv := conversion_branch test ok bad in
    let tail := SSeq (division_selection cv result yes no) SSkip in
    let after := after_variables a (at_cell idx) (at_cell f) (at_cell (S n)) (RClass 9%positive)
      ty q variable_kind None tail (after_selected a arg n f final_index idx) (index_exit Return n) (at_cell b) in
    let M' := (b,Cell 0 (enc_of_term u)) :: N in
    let cmd' := vars_call a (at_cell idx) (at_cell f) after in
    let K' := Automatic b :: J in
    let target := at_host i picks own mem cmd' K' in
    kernel_function 443 = Some (variable_method (SSeq find_stmt
      (index_code (SSeq (division_selection cv result yes no) final_index)))) /\
    assign true P (variables_at a) (appended [] (variable_fields w s u)) = Some N /\
    S idx <= b /\ host_walk first trail target /\
    client_at i target (picks,Running cmd' K' (State M' (S b))) /\
    fetch M' (at_cell a) = Some (VObj C_Builder fields) /\
    fetch M' (at_cell f) = Some (enc_typed w s u) /\ fetch M' (at_cell idx) = Some (V_index 0) /\
    fetch M' (vars a) = Some (map_value T_variables [])).
Proof.
  intros prefix_rows. intros * Ow First. intros * At Model Valid Key Empty Time Older Site Ty Apart TKey OK Factors Other FKey Proper.
  destruct (NativeUnrTablePathContinuation.variable_command a arg n f idx)
    as (test & ok & bad & result & yes & no & Branch & Code).
  rewrite Branch in Site. injection Site as <-.
  set (cv := conversion_branch test ok bad).
  set (rest := SSeq (division_selection cv result yes no) final_index).
  set (reg := registration_command a arg n f idx cv result yes no final_index).
  change (registered_at a arg n f rest idx = reg) in Code.
  assert (Get : fetch M (variables_at a) = Some (variables [])).
  { destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Model)
      as (g & pc & pl & lv & hints & vt & xt & dt & rt & Look & _).
    unfold fetch. change (root (variables_at a)) with a. rewrite Look. reflexivity. }
  destruct (try_index_exact (actual i) a arg n f rest M c F [] Get ltac:(unfold difference_max;cbn;lia))
    as (fail & Test & _).
  change (passage (actual i) [] (Running cmd F (State M c))
    (Running (before_index a arg n f rest) F (State M idx))) in Test.
  pose proof (declare_index (actual i) a arg n f rest M idx F [] Get ltac:(unfold fits_index;cbn;lia)) as Born.
  rewrite Code in Born.
  set (origin := (tau,Running cmd F (State M c))) in *.
  set (plan := turn (actual i)).
  destruct (client_progress i origin [] plan tau own h cmd F M c (fun _ => reg) J
    (State P (S idx)) (Normal (RVal VUnit)) []
    ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) At
    (passage_join _ _ _ _ _ _ Test Born))
    as (events & evs & saved & Quiet & Free & Prefix & Run & Seen).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  assert (Extend : NativeCxxLogic.extends M P).
  { unfold P,new_local. eapply NativeCxxLogic.extends_cons;[apply NativeCxxLogic.extends_refl|exact Low|lia]. }
  assert (Still : NativeKernelLinear.builder_at P a ds limits G r (NativeUnrTableFreshTerms.constraints_only prefix_rows))
    by (eapply NativeKernelLinearConstraints.builder_at_extends; eassumption).
  destruct (first_factor_tables prefix_rows a (links_at_entry _ _ _ _ _ First) _ _ _ _ _ Still)
    as (D & m & vt & B & tree & Vars & Table & Small & Div).
  destruct (active_tables i origin plan ([] ++ events) tau own saved reg J P (S idx) a D m 1 0 vt 0 0 tree
     (State P (S idx)) B 0 0 ds limits G r (NativeUnrTableFreshTerms.constraints_only prefix_rows)
     Run Seen Still accounted_empty Vars Table Small Div) as (_ & _ & dt & g & Live).
  set (close := fun base pre d => through_call i origin (table_reply i base) pre d /\ scope_on n (snd d)).
  destruct (NativeUnrTablePathContinuation.register_factors_exact i origin plan ([] ++ events) tau own saved P (S idx) J
    a idx f (at_cell (S n)) (RClass 9%positive) ty q variable_kind None test ok bad result yes no SSkip
    (after_selected a arg n f final_index idx) (index_exit Return n) w s parts 0
    D m 0 0 1 0 vt ds limits G r (NativeUnrTableFreshTerms.constraints_only prefix_rows) 0 (State P (S idx)) B 0 0 0 tree dt g [] n close Live Still
    (NativeCxxLogic.fetch_extends _ _ _ _ Ty Extend) Apart TKey
    (NativeCxxLogic.fetch_extends _ _ _ _ Factors Extend) Other FKey (factor_field own q Proper) OK
    (NativeCxxLogic.fetch_extends _ _ _ _ Key Extend)
    (NativeCxxLogic.fetch_here _ _ _ [] _) ltac:(unfold fits_index;cbn;lia) Valid
    (NativeCxxLogic.fetch_extends _ _ _ _ Get Extend) eq_refl eq_refl Older
    ltac:(intros base pre d Past Scope;exact (conj Past Scope)) (or_intror (or_intror (or_introl eq_refl))))
    as [(L & d & err & mem & Failure & Change & trail & Way & _ & Raised)|
        (N & b & Put & picks & entry & trail & policy & steps & ret & held & L & tick & answer &
         final & vt' & physical & after & _ & Way & Call & Back & _)].
  - left. exists (evs ++ trail),mem,d,err,L. split;[exact Failure|]. split;[exact Change|].
    exact (conj (walks_together _ _ _ Prefix _ _ Way) Raised).
  - right.
    pose proof (proj1 (proj2 (course_interval _ _ _ _ _ Call
      ltac:(intros [Lost|Lost];discriminate Lost)))) as Later.
    change (S idx <= S b) in Later.
    destruct (registered_variables _ _ _ _ Put) as [Spared Outside].
    assert (Index : fetch N (at_cell idx) = Some (V_index 0)).
    { rewrite Outside by (change (idx <> a);lia). apply NativeCxxLogic.fetch_here. }
    assert (Fresh : idx <> b).
    { pose proof Back as (_ & (H & Lead & _) & _).
      pose proof (NativeUnrTableStable.unique_led _ _ _ Ow Lead) as Unique.
      cbn [snd NativeUnrTableStable.unique_stack] in Unique.
      unfold NativeUnrTableStable.unique_automatics in Unique.
      cbn [NativeUnrBufferStack.automatics] in Unique.
      pose proof (Forall_inv Unique) as Once.
      apply NativeUnrBufferAgreement.once_head in Once.
      unfold fetch in Index. change (root (at_cell idx)) with idx in Index.
      destruct (lookup idx N) as [cell|] eqn:Here;[|discriminate].
      intros Eq. apply Once. rewrite <- Eq. exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
    destruct (registered_layout _ _ _ _ _ _ _ _ _ Still Put) as ((g0 & layout & cs & New) & _).
    eexists (evs ++ trail),picks,entry,b,N,test,ok,bad,result,yes,no,_.
    split;[exact Branch|].
    split;[exact Put|]. split;[lia|].
    split;[exact (walks_together _ _ _ Prefix _ _ Way)|]. split;[exact Back|].
    split.
    { rewrite NativeCxxLogic.fetch_there by (change (a <> b);lia).
      exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ New). }
    split.
    { rewrite NativeCxxLogic.fetch_there by (change (f <> b);lia).
      rewrite Outside by (change (f <> a);lia).
      exact (NativeCxxLogic.fetch_extends _ _ _ _ Key Extend). }
    split.
    { rewrite NativeCxxLogic.fetch_there by exact Fresh. exact Index. }
    rewrite NativeCxxLogic.fetch_there by (change (a <> b);lia).
    rewrite Spared. exact (NativeCxxLogic.fetch_extends _ _ _ _ Empty Extend).
Qed.

From CppL Require Import NativeUnrTablePathWrite NativeUnrTablePathEmplace NativeUnrTablePathMove
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationHost NativeUnrTableRegistrationNext
  NativeUnrTableRegistrationFlow NativeUnrTableMachine NativeUnrTableAllocation NativeUnrTableTree
  NativeUnrTableStorage NativeUnrTableReceivers NativeUnrTableSites.
From CppL Require NativeUnrTableTurns NativeUnrTablePosted NativeUnrTableCacheTag NativeUnrTableRecorded.
Lemma variable_leaf : forall R M c D a f idx k,
  NativeUnrTableReceivers.linked R M c D (vars_call a (at_cell idx) (at_cell f) k) ->
  fetch M (vars a) = Some (map_value T_variables []) ->
  exists slot tag, addresses R (vars a) = Some slot /\ table_in D slot tag Leaf.
Proof.
  intros * Link Empty.
  inversion Link;subst.
  match goal with Get : fetch M (vars a) = Some (map_value T_variables (rows ?t)) |- _ =>
    rewrite Empty in Get; injection Get as Zero; destruct t
  end.
  - do 2 eexists. split;eassumption.
  - cbn [rows] in Zero. destruct (rows t1);discriminate.
Qed.

Lemma coefficient_immediate : forall a index key frame t ty factors kind cur tail cont ret q n bits cmd,
  after_variables a index key frame t ty factors kind cur tail cont ret q <>
    NativeUnrLibrary.turn_number (S n) bits (fun _ => cmd).
Proof. intros. discriminate. Qed.

From CppL Require NativeUnrTableLiteralReturn.
From CppL Require Import NativeUnrTableFactorMiss.
From CppL Require NativeKernelLinearVariable NativeUnrTablePathRank.
Lemma first_write_model : forall prefix_rows i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre u v e es z dest sigma own h K a addr idx M c w s t fields after,
  let cmd := vars_call a (at_cell idx) (at_cell addr) after in
  let first := at_host i sigma own h cmd K in
  List.length pre + List.length (e::es) <= n ->
  runs (initial i init) pre (u,v) -> calling v = Some first ->
  runs (u,v) (e::es) z -> calling (snd z) = Some dest ->
  client_at i first (sigma,Running cmd K (State M c)) ->
  NativeKernelLinearValues.key_fits (w,s,t) ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (at_cell addr) = Some (enc_typed w s t) ->
  fetch M (at_cell idx) = Some (V_index 0) ->
  fetch M (vars a) = Some (map_value T_variables []) ->
  (forall n bits cmd, after <> NativeUnrLibrary.turn_number (S n) bits (fun _ => cmd)) ->
  exists fs x post out tau saved N f r,
    let target := (tau, ends (fun _ => after) K (State N f) r) in
    let back := response_point (actual i) tau own saved (fun _ => after) K r 0 in
    e::es = fs ++ post /\ runs (u,v) fs x /\ runs x post z /\
    snd x = (A.outside false out back,0) /\ fst (fst x) = save (fst u) out /\
    client_at i back target /\ c <= f /\
    NativeUnrTableRegistrationFlow.recorded a addr Leaf (enc_typed w s t) 0 M N /\
    (forall p, p <> vars a -> calls_before (reads_field p) i init a (List.length pre) ->
       calls_before (reads_field p) i init a (List.length (pre ++ fs))) /\
    recorded_variables i init n z a pre (e::es) fs N /\
    match r with
    | Normal _ => fetch N (vars a) = Some (map_value T_variables [(enc_typed w s t,V_index 0)]) /\
        (forall ds limits G budget,
           NativeKernelLinear.builder_at M a ds limits G budget (NativeUnrTablePathRank.pushed_state (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s t) ->
           a < addr -> NativeKernelLinear.builder_at N a ds limits G budget
             (NativeUnrTablePathRank.indexed_state (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s t))
    | Thrown _ => False
    end.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * Len Run Call Path End At Good Builder Key Index Empty Plain.
  destruct (indexed_write_return i init n Ready Ow Fit Earlier Prior pre u v e es z dest sigma own h
    K a addr idx 0 M c w s t fields after Len Run Call Path End At Good Builder Key Index
    ltac:(unfold fits_index;cbn;lia) Plain)
    as (vt & fs & x & post & out & tau & saved & N & f & r &
      Cut & Head & Tail & Back & Same & Client & Le & Vars & Change & _ & Preserved & Recorded & Result).
  rewrite Empty in Vars. injection Vars as Rows.
  assert (IsLeaf : vt = Leaf).
  { destruct vt;[reflexivity|]. cbn [rows] in Rows. destruct (rows vt1);discriminate. }
  subst vt. exists fs,x,post,out,tau,saved,N,f,r.
  refine (conj Cut (conj Head (conj Tail (conj Back (conj Same
    (conj Client (conj Le (conj Change _)))))))).
  split;[exact (fun p => Preserved p (since_birth a))|]. split;[exact Recorded|]. destruct r;[|exact Result]. split;[exact (proj1 Result eq_refl)|].
  intros * Model Low. exact (proj2 Result _ _ _ _ (NativeUnrTableFreshTerms.constraints_only prefix_rows) Model eq_refl eq_refl Low).
Qed.

Lemma first_write_return : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre u v e es z dest sigma own h K a addr idx M c w s t fields after,
  let cmd := vars_call a (at_cell idx) (at_cell addr) after in
  let first := at_host i sigma own h cmd K in
  List.length pre + List.length (e::es) <= n ->
  runs (initial i init) pre (u,v) -> calling v = Some first ->
  runs (u,v) (e::es) z -> calling (snd z) = Some dest ->
  client_at i first (sigma,Running cmd K (State M c)) ->
  NativeKernelLinearValues.key_fits (w,s,t) ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (at_cell addr) = Some (enc_typed w s t) ->
  fetch M (at_cell idx) = Some (V_index 0) ->
  fetch M (vars a) = Some (map_value T_variables []) ->
  (forall n bits cmd, after <> NativeUnrLibrary.turn_number (S n) bits (fun _ => cmd)) ->
  exists fs x post out tau saved N f r,
    let target := (tau, ends (fun _ => after) K (State N f) r) in
    let back := response_point (actual i) tau own saved (fun _ => after) K r 0 in
    e::es = fs ++ post /\ runs (u,v) fs x /\ runs x post z /\
    snd x = (A.outside false out back,0) /\ fst (fst x) = save (fst u) out /\
    client_at i back target /\ c <= f /\
    NativeUnrTableRegistrationFlow.recorded a addr Leaf (enc_typed w s t) 0 M N /\
    match r with
    | Normal _ => fetch N (vars a) = Some (map_value T_variables [(enc_typed w s t,V_index 0)])
    | Thrown _ => N = M
    end.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Len Run Call Path End At Good Builder Key Index Empty Plain.
  destruct (first_write_model [] i init n Ready Ow Fit Earlier Prior pre u v e es z dest sigma own h
    K a addr idx M c w s t fields after Len Run Call Path End At Good Builder Key Index Empty Plain)
    as (fs & x & post & out & tau & saved & N & f & r & Cut & Head & Tail & Back & Same & Client & Le & Change & _ & _ & Result).
  exists fs,x,post,out,tau,saved,N,f,r.
  refine (conj Cut (conj Head (conj Tail (conj Back (conj Same
    (conj Client (conj Le (conj Change _)))))))).
  destruct r;[exact (proj1 Result)|contradiction].
Qed.
From CppL Require Import NativeUnrTableSingleReturn NativeUnrTableLimitReturn NativeUnrTableFactorReturn.
Import NativeUnrTableLiteralReturn.
From CppL Require Import NativeUnrTableFactorSave NativeUnrTableFactorLookup NativeUnrTableFactorLoop NativeUnrTableWrapRegistration NativeUnrTableWrapReturn.

Lemma selection_forget : forall (P : NativeCxxLogic.heap -> Prop)
    i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T,
  after_selection_at (fun H Q => P H /\ Q) i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T ->
  after_selection i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T.
Proof.
  intros * (Reached & r & base & L & Layout & Low & Before & Debit & Budget & Next).
  split;[exact Reached|]. exists r,base,L.
  refine (conj Layout (conj Low (conj Before (conj Debit (conj Budget _))))).
  destruct Next as [Done|(Nested & R & x & y & t & cell & d & Moved & Level & Term & Facts & Index & TypeAt & _ & Past)].
  - now left.
  - right. split;[exact Nested|]. exists R,x,y,t,cell,d.
    exact (conj Moved (conj Level (conj Term (conj Facts (conj Index (conj TypeAt Past)))))).
Qed.


Lemma registration_using : forall prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in let s := src own h in
  z = (r,(A.Point (b,AtClient site p) p [] u,0)) ->
  calling (snd z) = Some p ->
  declaration_path i init es z s a -> first_builder_call i init es z a ->
  forall (carry : (nat -> bool) -> NativeCxxLogic.heap -> nat -> (rv -> command) -> list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop)
    (outcome : (nat -> nat) -> (nat -> bool) -> (rv -> command) ->
      list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop),
  (forall rho held k J ty q n f idx b' d test ok bad result yes no w sign parts M T ds limits G budget,
    let cv := conversion_branch test ok bad in
    (forall pre, clear_fields i init a pre ->
      variable_guard i init es z a (Linear.svarmap (NativeKernelLinearVariable.variable_registered
        (NativeUnrTableFreshTerms.constraints_only prefix_rows) w sign (Normalize.rfactors w sign parts))) pre) ->
    f < idx -> idx < b' -> b' < d ->
    carry held M n k J ty w sign parts -> factor_frame a M n f w sign parts budget ty k J ->
    NativeCxxValue.path q <> [] -> Nat.pred fuel_bound = S budget ->
    NativeKernelLinearValues.key_fits (w,sign,Normalize.rfactors w sign parts) -> Syntax.int_ty_ok w sign = true ->
    kernel_function 443 = Some (variable_method (SSeq find_stmt
      (index_code (SSeq (division_selection cv result yes no) final_index)))) ->
    after_selection_at (fun H P => NativeKernelLinear.builder_at H a ds limits G budget
      (NativeKernelLinearVariable.variable_registered (NativeUnrTableFreshTerms.constraints_only prefix_rows) w sign (Normalize.rfactors w sign parts)) /\ P)
      i init es z a rho held k J ty q n f idx b' d cv result yes no w sign parts M T ->
    row_origin i init (List.length es) (fst (fst z)) cmd s \/ outcome rho held k J ty w sign parts) ->
  variable_miss_using prefix_rows carry i init es z a ->
  row_origin i init (List.length es) (fst r) cmd s \/ registration_result outcome i init es z a.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * Eq End Path First carry outcome Close
    (prefix & [data node] & suffix & rho & held & mem & J & f & tail & ty & q & n & w & sign & key & k &
     M & c & ds & limits & G & budget & Cut & Start & Rem & (out & Here) & At & Model & Valid & Key &
     Empty & Tick & Low & Site & Typed & Apart & TKey & Width & (parts & -> & Factors & Other & FKey & Proper & FactorFrame & Opened) & Reads).
  cbn [snd] in Here. subst node.
  destruct (first_registration prefix_rows i init es z a Ow First rho held mem J f tail ty q n w sign parts k M c
    ds limits G budget At Model Valid Key Empty Tick Low Site Typed Apart TKey Width Factors Other FKey Proper)
    as [(trail & entry & d & err & L & Failure & Change & Way & Raised)|
        (trail & picks & entry & loc & N & test & ok & bad & result & yes & no & fields &
        Branch & Put & Bound & Way & Live & Builder & Get & Index & Vars)].
  - destruct (client_prefix _ _ _ Way data out suffix z p Rem End)
      as (final & rest & Parts & Skip & Remaining).
    exfalso. refine (no_storage_before_table _ _ _ Ready Ow Fit Earlier (prefix ++ trail) _ rest z
      out rho held entry _ (State L d) err p _ (routed_join _ _ _ _ _ Start Skip)
      Remaining eq_refl Raised End Failure).
    now rewrite Cut,Parts,app_assoc,<- length_app.
  - destruct (client_prefix _ _ _ Way data out suffix z p Rem End)
      as (final & rest & Parts & Skip & Remaining).
    pose proof (routed_join _ _ _ _ _ Start Skip) as Reach.
    assert (Read : reads_from i init a (List.length (prefix ++ trail))).
    { rewrite length_app. exact (client_reads _ _ _ _ _ _ _ _ Start (ex_intro _ out eq_refl) Way Reads). }
    destruct rest as [|e rest].
    2: {
         set (arg := borrowed ty q).
         set (cv := conversion_branch test ok bad).
         set (body := SSeq (division_selection cv result yes no) SSkip).
         set (cont := after_selected a arg n f final_index (S c)).
         set (after := after_variables a (at_cell (S c)) (at_cell f) (at_cell (S n)) (RClass 9%positive)
           ty q variable_kind None body cont (index_exit Return n) (at_cell loc)).
         assert (Length : List.length (prefix ++ trail) + List.length (e::rest) <= List.length es).
         { rewrite Cut,Parts,app_assoc. now rewrite <- length_app. }
         set (F := Automatic loc :: Automatic (S c) :: Automatic f :: division_stack n k J).
         set (key := Normalize.rfactors w sign parts).
         set (L := (loc,Cell 0 (enc_of_term key)) :: N).
         pose proof (first_write_model prefix_rows i init (List.length es) Ready Ow Fit Earlier Prior
           (prefix ++ trail) final _ e rest z p picks held entry F a f (S c) L (S loc) w sign key fields after
           Length Reach eq_refl Remaining End Live Valid Builder Get Index Vars
           (coefficient_immediate a (at_cell (S c)) (at_cell f) (at_cell (S n)) (RClass 9%positive)
             ty q variable_kind None body cont (index_exit Return n) (at_cell loc))) as Written.
         destruct Written as (fs & y & post & out1 & tau1 & saved & T & d & answer &
           Back & Steps & Post & ReturnAt & Save & EndAt & Time & Update & Preserved & [FirstWrite [AfterWrite WrittenAt]] & Changed).
         destruct answer as [v|err];[|contradiction].
         assert (Clear : clear_fields i init a ((prefix ++ trail) ++ fs)).
         { split.
           - intros field _ Diff. apply Preserved;[|exact (reads_each_field _ _ _ _ Read _)].
             unfold vars,NativeCxxValue.member. intro Distinct. injection Distinct. congruence.
           - intros lo Previous. apply AfterWrite. apply Nat.nle_gt. intro Before. apply Previous.
             intros pref y0 who held0 mem0 J0 id args k0 Beg Short Started FirstCall.
             exact (reads_each_field _ _ _ _ Read _ _ _ _ _ _ _ _ _ _ Beg
               (Nat.lt_le_trans _ _ _ Short Before) Started FirstCall). }
         set (next := with_bound a (at_cell (S c)) (at_cell f) (at_cell (S n)) (RClass 9%positive)
           ty q variable_kind None body cont (index_exit Return n) (at_cell loc) d).
         assert (Next : row_origin i init (List.length es) (fst r) cmd s \/
           pending_expression i init es z \/ past_single i init es z a (S c) tau1 held F next T d w ty /\ root ty <> a /\
               registered_limit i init es z a tau1 held F T d w ty next /\
               after_selection i init es z a tau1 held k J ty q n f (S c) loc d cv result yes no w sign parts M T /\
                outcome tau1 held k J ty w sign parts).
         {
           destruct (registered_type M N T a f c loc (Cell 0 (enc_of_term key)) _ ty w sign key fields
             (running_below _ _ _ _ _ _ _ _ At) Bound Typed Apart TKey Put Update
             (running_below _ _ _ _ _ _ _ _ Live) Builder Get) as (Below & (built & Build) & Ty).
           destruct (single_in_run i init es z a (S c) Ready Ow Fit Earlier Prior
             ((prefix ++ trail) ++ fs) y post out1 tau1 held saved F T d
             (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q variable_kind None body cont
             (index_exit Return n) (at_cell loc) r b site u tau cmd K own h w sign built
             ltac:(now rewrite Cut,Parts,Back,!app_assoc)
             (routed_join _ _ _ _ _ Reach Steps) ReturnAt Post EndAt ltac:(lia) ltac:(lia)
             (kept_index _ _ _ _ _ w sign key fields (S loc) Update
               (running_below _ _ _ _ _ _ _ _ Live) Builder Get Index Low ltac:(lia))
             (NativeCxxLogic.below_later _ _ _ Below Time) Build Ty Width Eq End Clear) as [Done|[Pending|Single]].
           - now left.
           - right. now left.
           - destruct (registered_return i init es z a (S c) tau1 held F next T d w ty tau own h cmd K
               Ready Ow Fit Earlier Prior End Apart
               (registered_layout _ _ _ a f (S c) loc _ _ _ _ _ _ _ _ _
                 Low ltac:(lia) Bound Model Put (running_below _ _ _ _ _ _ _ _ Live) Get Update) Single)
               as [Done|[Limit Bounds]];[left;now rewrite Eq in Done|].
             destruct Changed as [Changed Stored].
             assert (Extended : NativeKernelLinear.builder_at (new_local M (S c) []) a ds limits G budget (NativeUnrTableFreshTerms.constraints_only prefix_rows)).
             { eapply NativeKernelLinearConstraints.builder_at_extends;[exact Model|].
               unfold new_local. eapply NativeCxxLogic.extends_cons;[apply NativeCxxLogic.extends_refl|
                 exact (running_below _ _ _ _ _ _ _ _ At)|lia]. }
             assert (Vector : fetch (new_local M (S c) []) (variables_at a) = Some (variables [])).
             { destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Extended)
                 as (g & pc & pl & lv & hints & vt & xt & dt & rt & Look & _).
               unfold fetch. change (root (variables_at a)) with a. rewrite Look. reflexivity. }
             destruct (NativeUnrTablePathRank.pushed_builder _ _ _ _ _ _ _ _ _ _ _ _ Extended Vector Put
               ltac:(unfold fits_index;cbn;lia) Width Valid) as [_ Push].
             pose proof (Stored ds limits G budget (builder_above _ _ _ _ _ _ _ loc (Cell 0 (enc_of_term key))
               Push ltac:(lia)) Low) as Indexed.
             pose proof (selected_in_run_at prefix_rows _ i init es z a tau1 held k J ty q n f c loc d cv result yes no w sign parts
               M T N ds limits G budget _ p Ow Fit End FactorFrame ltac:(lia) Bound Time Model
               (running_below _ _ _ _ _ _ _ _ At) (running_below _ _ _ _ _ _ _ _ Live)
               (NativeCxxLogic.below_later _ _ _ Below Time) Apart Other FKey Proper Factors Ty Get Index Put Update Bounds
               (first_index_kept prefix_rows _ _ _ _ _ _ _ _ _ d Indexed ltac:(lia))) as Selected.
             pose proof (variable_guard_from i init es z a T ((prefix ++ trail) ++ fs) _ _ _ _ _ Indexed
               (WrittenAt es ltac:(now rewrite Cut,Parts,app_assoc) eq_refl)) as Posted.
             assert (Variables : forall pre, clear_fields i init a pre ->
                 variable_guard i init es z a (Linear.svarmap (NativeKernelLinearVariable.variable_registered
                   (NativeUnrTableFreshTerms.constraints_only prefix_rows) w sign key)) pre).
             { intros pre [_ Window]. refine (carry_variables _ _ _ _ _ _ _ _ _ (Window _ FirstWrite)).
               destruct w;exact Posted. }
             destruct (Close tau1 held k J ty q n f (S c)
               loc d test ok bad result yes no w sign parts M T ds limits G budget
               Variables ltac:(lia) Bound Time Opened FactorFrame Proper
               ltac:(destruct FactorFrame as (_ & _ & _ & B0 & L0 & _ & _ & _ & _ & _ & Paid & _);exact Paid)
               Valid Width Branch Selected) as [Done|Later].
             + left. now rewrite Eq in Done.
             + right. right. refine (conj Single (conj Apart (conj Limit (conj _ Later)))).
               eapply selection_forget;exact Selected. }
         destruct Next as [Done|Later];[now left|].
         right. exists (prefix ++ trail),final,e,rest,out,picks,held,entry,loc,N,test,ok,bad,result,yes,no,
           fields,J,k,n,f,(S c),M,ty,q,w,sign,parts.
         split;[now rewrite Cut,Parts,app_assoc|]. split;[exact Reach|]. split;[exact Remaining|].
         split;[exact Live|]. split;[exact Branch|]. split;[exact Put|].
         split;[exact Low|]. split;[lia|]. split;[exact Bound|]. split;[exact Valid|].
         split;[exact Builder|]. split;[exact Get|]. split;[exact Index|].
         split;[exact Vars|]. split;[exact Read|].
         exists fs,y,post,out1,tau1,saved,T,d,v.
         split;[exact Back|]. split;[exact Steps|]. split;[exact Post|]. split;[exact ReturnAt|].
         split;[exact Save|]. split;[exact EndAt|]. split;[exact Time|]. split;[exact Update|].
         exact (conj (proj1 Changed) Later). }
    rewrite app_nil_r in Parts. rewrite Parts in Cut. rewrite <- Cut in Read.
    assert (Seen : forall x, runs x [] z -> calling (snd x) = Some p)
      by (intros x Run; inversion Run;subst;exact End).
    destruct (calling_client _ _ (Seen _ Remaining)) as [where_at Place].
    cbn [snd A.outside A.active] in Place. unfold p in Place.
    injection Place as Eq1 Eq2 Eq3 Eq4 Eq5 Eq6.
    subst tau cmd K own h.
    pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Live) as Memory.
    assert (Visible : fetch (memory s) (vars a) = Some (map_value T_variables [])).
    { unfold s. rewrite Memory. exact Vars. }
    pose proof (variable_at_birth i init es z a s Ready Ow Fit Earlier Prior Path Visible Read) as Known.
    rewrite Eq in Known. left. do 4 right. left.
    exists (vars a),T_variables,[]. split.
    + split;[exact Visible|]. left. split;[reflexivity|]. left. exact Known.
    + right. split;[reflexivity|]. exists [],f,w,sign,(Normalize.rfactors w sign parts).
      split;[reflexivity|]. split;[exact I|]. split;[unfold s;rewrite Memory;exact Get|].
      split;[exact Valid|]. right.
      eexists a,(S c),0,fields,_. split;[reflexivity|]. split;[reflexivity|].
      unfold s. rewrite Memory. split;[exact Builder|]. split;[exact Index|].
      split;[unfold fits_index;cbn;lia|cbn;lia].
Qed.


Lemma registration_ordered : forall prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in let s := src own h in
  z = (r,(A.Point (b,AtClient site p) p [] u,0)) ->
  calling (snd z) = Some p ->
  declaration_path i init es z s a -> first_builder_call i init es z a ->
  forall (carry : nat -> (rv -> command) -> list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop)
    (outcome : (nat -> nat) -> (nat -> bool) -> (rv -> command) ->
      list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop),
  (forall rho held k J ty q n f idx b' d test ok bad result yes no w sign parts M T ds limits G budget,
    let cv := conversion_branch test ok bad in
    (forall pre, clear_fields i init a pre ->
      variable_guard i init es z a (Linear.svarmap (NativeKernelLinearVariable.variable_registered
        (NativeUnrTableFreshTerms.constraints_only prefix_rows) w sign (Normalize.rfactors w sign parts))) pre) ->
    f < idx -> idx < b' -> b' < d ->
    carry n k J ty w sign parts -> factor_frame a M n f w sign parts budget ty k J ->
    NativeCxxValue.path q <> [] -> Nat.pred fuel_bound = S budget ->
    NativeKernelLinearValues.key_fits (w,sign,Normalize.rfactors w sign parts) -> Syntax.int_ty_ok w sign = true ->
    kernel_function 443 = Some (variable_method (SSeq find_stmt
      (index_code (SSeq (division_selection cv result yes no) final_index)))) ->
    after_selection_at (fun H P => NativeKernelLinear.builder_at H a ds limits G budget
      (NativeKernelLinearVariable.variable_registered (NativeUnrTableFreshTerms.constraints_only prefix_rows) w sign (Normalize.rfactors w sign parts)) /\ P)
      i init es z a rho held k J ty q n f idx b' d cv result yes no w sign parts M T ->
    row_origin i init (List.length es) (fst (fst z)) cmd s \/ outcome rho held k J ty w sign parts) ->
  variable_miss_with prefix_rows carry i init es z a ->
  row_origin i init (List.length es) (fst r) cmd s \/ registration_result outcome i init es z a.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * Eq End Path First carry outcome.
  exact (registration_using prefix_rows i init es z a Ready Ow Fit Earlier Prior
    r b site u tau cmd K own h Eq End Path First (fun _ _ => carry) outcome).
Qed.

Lemma registration_at : forall prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in let s := src own h in
  z = (r,(A.Point (b,AtClient site p) p [] u,0)) ->
  calling (snd z) = Some p ->
  declaration_path i init es z s a -> first_builder_call i init es z a ->
  forall (carry : nat -> (rv -> command) -> list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop)
    (outcome : (nat -> nat) -> (nat -> bool) -> (rv -> command) ->
      list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop),
  (forall rho held k J ty q n f idx b' d test ok bad result yes no w sign parts M T ds limits G budget,
    let cv := conversion_branch test ok bad in
    carry n k J ty w sign parts -> factor_frame a M n f w sign parts budget ty k J ->
    NativeCxxValue.path q <> [] -> Nat.pred fuel_bound = S budget ->
    NativeKernelLinearValues.key_fits (w,sign,Normalize.rfactors w sign parts) -> Syntax.int_ty_ok w sign = true ->
    kernel_function 443 = Some (variable_method (SSeq find_stmt
      (index_code (SSeq (division_selection cv result yes no) final_index)))) ->
    after_selection_at (fun H P => NativeKernelLinear.builder_at H a ds limits G budget
      (NativeKernelLinearVariable.variable_registered (NativeUnrTableFreshTerms.constraints_only prefix_rows) w sign (Normalize.rfactors w sign parts)) /\ P)
      i init es z a rho held k J ty q n f idx b' d cv result yes no w sign parts M T ->
    row_origin i init (List.length es) (fst (fst z)) cmd s \/ outcome rho held k J ty w sign parts) ->
  variable_miss_with prefix_rows carry i init es z a ->
  row_origin i init (List.length es) (fst r) cmd s \/ registration_result outcome i init es z a.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * Eq End Path First carry outcome Close Miss.
  refine (registration_ordered prefix_rows i init es z a Ready Ow Fit Earlier Prior r b site u tau cmd K own h
    Eq End Path First carry outcome _ Miss).
  intros * _ _ _ _.
  exact (Close rho held k J ty q n f idx b' d test ok bad result yes no w sign parts M T ds limits G budget).
Qed.

Lemma registration_with : forall prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in let s := src own h in
  z = (r,(A.Point (b,AtClient site p) p [] u,0)) ->
  calling (snd z) = Some p ->
  declaration_path i init es z s a -> first_builder_call i init es z a ->
  forall (carry : nat -> (rv -> command) -> list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop)
    (outcome : (nat -> nat) -> (nat -> bool) -> (rv -> command) ->
      list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop),
  (forall rho held k J ty q n f idx b' d cv result yes no w sign parts M T,
    carry n k J ty w sign parts ->
    after_selection i init es z a rho held k J ty q n f idx b' d cv result yes no w sign parts M T ->
    row_origin i init (List.length es) (fst (fst z)) cmd s \/ outcome rho held k J ty w sign parts) ->
  variable_miss_with prefix_rows carry i init es z a ->
  row_origin i init (List.length es) (fst r) cmd s \/ registration_result outcome i init es z a.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * Eq End Path First carry outcome Close Miss.
  refine (registration_at prefix_rows i init es z a Ready Ow Fit Earlier Prior r b site u tau cmd K own h
    Eq End Path First carry outcome _ Miss).
  intros * Opened Frame Proper Paid Valid Width Branch Selected.
  refine (Close rho held k J ty q n f idx b' d cv result yes no w sign parts M T Opened _).
  eapply selection_forget;exact Selected.
Qed.
Lemma registration_in_run : forall prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in let s := src own h in
  z = (r,(A.Point (b,AtClient site p) p [] u,0)) ->
  calling (snd z) = Some p ->
  declaration_path i init es z s a -> first_builder_call i init es z a ->
  variable_miss prefix_rows i init es z a ->
  row_origin i init (List.length es) (fst r) cmd s \/ after_registration i init es z a.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * Eq End Path First Miss.
  refine (registration_with prefix_rows _ _ _ _ _ Ready Ow Fit Earlier Prior r b site u tau cmd K own h
    Eq End Path First (fun _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ => True) _ Miss).
  intros. now right.
Qed.

From CppL Require NativeUnrTablePathOutcome
  NativeUnrTablePathGuard NativeKernelLinearRanges NativeKernelLinearMembers NativeUnrBufferEvidence.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTablePathConvertScope NativeUnrTablePathBound.



Lemma client_walk_from : forall anchor i init es z tau own c K st d J next dest,
  calling (snd z) = Some dest ->
  result_at anchor i init es z tau own (fun _ => c) K st (Normal (RVal VUnit)) ->
  (forall held, client_at i (at_host i tau own held c K) (tau,Running c K st) ->
    exists events saved, host_walk (at_host i tau own held c K) events (at_host i tau own saved d J) /\
      client_at i (at_host i tau own saved d J) (tau,Running d J next)) ->
  read_result anchor i init es z tau own (fun _ => d) J next (Normal (RVal VUnit)).
Proof.
  intros * End ([data point] & post & out & held & Cut & Beg & Tail & Here & At) Step.
  cbn [snd] in Here. subst point.
  destruct (Step held At) as (events & saved & Walk & Seen).
  destruct (client_prefix _ _ _ Walk data out post z dest Tail End) as (final & suffix & Parts & Steps & Rest).
  exists (anchor ++ events). split;[exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ out eq_refl) Walk)|].
  eexists _,suffix,out,saved.
  split;[now rewrite Cut,Parts,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Steps)|].
  exact (conj Rest (conj eq_refl Seen)).
Qed.

Lemma client_walk_in_run : forall i init es z tau own c K st d J next dest,
  calling (snd z) = Some dest ->
  past_result i init es z tau own (fun _ => c) K st (Normal (RVal VUnit)) ->
  (forall held, client_at i (at_host i tau own held c K) (tau,Running c K st) ->
    exists events saved, host_walk (at_host i tau own held c K) events (at_host i tau own saved d J) /\
      client_at i (at_host i tau own saved d J) (tau,Running d J next)) ->
  past_result i init es z tau own (fun _ => d) J next (Normal (RVal VUnit)).
Proof.
  intros * End [pre Run] Step.
  exact (read_forget _ _ _ _ _ _ _ _ _ _ _
    (client_walk_from pre _ _ _ _ _ _ _ _ _ _ _ _ _ End Run Step)).
Qed.

Lemma paired_in_run : forall i init es z tau own c K st d J next dest,
  calling (snd z) = Some dest ->
  past_result i init es z tau own (fun _ => c) K st (Normal (RVal VUnit)) ->
  paired c K st d J next ->
  past_result i init es z tau own (fun _ => d) J next (Normal (RVal VUnit)).
Proof.
  intros * End Past Step.
  refine (client_walk_in_run _ _ _ _ _ _ _ _ _ _ _ _ _ End Past _).
  intros held At. destruct (Step i tau own held At) as (events & saved & _ & Walk & _ & Seen).
  exists events,saved. exact (conj Walk Seen).
Qed.

Lemma paired_after : forall anchor i init es z tau own c K st d J next dest,
  calling (snd z) = Some dest ->
  read_result anchor i init es z tau own (fun _ => c) K st (Normal (RVal VUnit)) ->
  paired c K st d J next ->
  read_result anchor i init es z tau own (fun _ => d) J next (Normal (RVal VUnit)).
Proof.
  intros * End (pre & Flow & Past) Step.
  refine (read_join _ _ _ _ _ _ _ _ _ _ _ _ Flow _).
  refine (client_walk_from pre _ _ _ _ _ _ _ _ _ _ _ _ _ End Past _).
  intros held At. destruct (Step i tau own held At) as (events & saved & _ & Walk & _ & Seen).
  exists events,saved. exact (conj Walk Seen).
Qed.

Lemma paired_selection : forall q c K st d J next,
  NativeCxxValue.path q <> [] ->
  crosses_factors q c K st d J next -> paired c K st d J next.
Proof.
  intros * Proper Cross i tau own held At.
  destruct (read_factors _ _ _ _ _ _ _ Cross i tau own held At)
    as (events & saved & Free & Seen & Run & Walk & _).
  unfold NativeUnrTableRegistrationClient.physical in Walk. rewrite (factor_field own q Proper) in Walk.
  exists events,saved. exact (conj Free (conj Walk (conj Run Seen))).
Qed.

Lemma nested_debit : forall M a ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  fetch M (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel (S r)) /\
  (Z.of_nat (S r) < 4294967296)%Z /\ exists N, took_level a M (S r) N.
Proof.
  intros * Model.
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Model) as (Read & _ & Budget).
  split;[exact Read|]. split;[unfold fuel_bound in Budget;lia|].
  eapply NativeKernelLinearRanges.assign_fetched with (v := V_index (S r)).
  - repeat constructor.
  - eapply NativeCxxLogic.fetch_member;[exact Read|reflexivity].
Qed.

Definition conversion_open anchor i init es z tau own a ix p k K M n w s x ds limits G r St :=
  exists N rest,
    let st := conversion_frame a N n ix (S r) in
    kernel_function 448 = Some (conversion_method type_of_call rest) /\
    took_level a M (S r) N /\
    NativeKernelLinear.builder_at (memory st) a ds limits G r St /\
    fetch (memory st) p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) /\
    read_result anchor i init es z tau own (fun _ => conversion_code a n p rest)
      (conversion_stack n k K) st (Normal (RVal VUnit)).

Lemma conversion_in_run : forall anchor i init es z tau own a ix p k K M n w s x ds limits G r St dest,
  calling (snd z) = Some dest ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) ->
  root p <> a -> fits_index ix ->
  read_result anchor i init es z tau own (fun _ => convert_entry a ix p k) K (State M n) (Normal (RVal VUnit)) ->
  conversion_open anchor i init es z tau own a ix p k K M n w s x ds limits G r St.
Proof.
  intros * End Model Prim Apart Fit Past.
  destruct (nested_debit _ _ _ _ _ _ _ Model) as (Read & Small & N & Put).
  assert (Below : NativeCxxLogic.below n M).
  { destruct Past as (pre & _ & y & post & out & held & _ & _ & _ & _ & At).
    exact (running_below _ _ _ _ _ _ _ _ At). }
  assert (Early : a < n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Read Below).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Prim Below) as Before.
  destruct (opens_conversion_exact a M n (S r) N p k K ix w s x Early Small Read Put Before Prim Fit)
    as (cmd & rest & Decl & Paired & ->).
  exists N,rest. split;[exact Decl|]. split;[exact Put|].
  split.
  { exact (NativeUnrTablePathGuard.builder_scope _ _ _ _ _ _ St (S n) _
      (NativeUnrTablePathGuard.builder_above _ _ _ _ _ _ _ n (index_cell ix) Model Early) ltac:(lia)
      (indexed_level _ _ _ _ _ ix Early Put)). }
  split.
  { unfold conversion_frame,frame_at. cbn [born memory next].
    rewrite !NativeCxxLogic.fetch_there by lia.
    unfold fetch. now rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Put Apart). }
  exact (paired_after anchor _ _ _ _ _ _ _ _ _ _ _ _ _ End Past Paired).
Qed.

Definition division_open anchor i init es z tau own a p k K M n op w s x y ds limits G r St :=
  exists N yes no rest,
    let st := frame_at a N n true in
    kernel_function 449 = Some (division_method (guard_stmt yes no rest)) /\
    took_level a M (S r) N /\
    NativeKernelLinear.builder_at (memory st) a ds limits G r St /\
    fetch (memory st) p = Some (NativeKernelLinear.enc_prim op w s [x;y]) /\
    read_result anchor i init es z tau own (fun _ => live_guard a p n yes no rest)
      (division_stack n k K) st (Normal (RVal VUnit)).

Lemma division_in_run : forall anchor i init es z tau own a p k K M n op w s x y ds limits G r St dest,
  calling (snd z) = Some dest ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  read_result anchor i init es z tau own (fun _ => division_entry a p k) K (State M n) (Normal (RVal VUnit)) ->
  division_open anchor i init es z tau own a p k K M n op w s x y ds limits G r St.
Proof.
  intros * End Model Prim Past.
  destruct (nested_debit _ _ _ _ _ _ _ Model) as (Read & Small & N & Put).
  assert (Below : NativeCxxLogic.below n M).
  { destruct Past as (pre & _ & z0 & post & out & held & _ & _ & _ & _ & At).
    exact (running_below _ _ _ _ _ _ _ _ At). }
  assert (Early : a < n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Read Below).
  destruct division_method_site as (yes & no & rest & Decl).
  destruct (opens_division_exact a M n (S r) N p k K op w s x y Early Small Read Put Prim
    yes no rest Decl) as (cmd & Paired & ->).
  exists N,yes,no,rest. split;[exact Decl|]. split;[exact Put|].
  split.
  { exact (NativeUnrTablePathGuard.builder_scope _ _ _ _ _ _ St n _ Model ltac:(lia) Put). }
  split.
  { unfold frame_at. cbn [born memory next].
    rewrite NativeCxxLogic.fetch_there by
      (pose proof (NativeCxxLogic.fetch_root _ _ _ _ Prim Below);lia).
    exact (level_primitive _ _ _ _ _ _ _ _ _ _ Read Put Prim). }
  exact (paired_after anchor _ _ _ _ _ _ _ _ _ _ _ _ _ End Past Paired).
Qed.

Definition nested_entry anchor i init es z tau own K M d a ix index key frame t ty q b single
    kind cur test ok bad result yes no cont ret w s parts ds limits G r St :=
  exists cl,
    let term := at_cell b in
    let p := prim_at term (generation cl) in
    let H := (d,Cell 0 (VPtr (Some p))) :: M in
    let J := Automatic d :: K in
    lookup b M = Some cl /\
    root p <> a /\ NativeKernelLinear.builder_at H a ds limits G (S r) St /\
    match branch w s parts with
    | Direct => False
    | Convert x =>
        let k := define_after false a index key frame t ty q term single kind cur test ok bad cont ret d in
        conversion_open anchor i init es z tau own a ix p k J H (S (conversion_clock d)) w s x ds limits G r St
    | Divide op x y =>
        let k := define_after true a index key frame t ty q term single kind cur result yes no cont ret d in
        division_open anchor i init es z tau own a p k J H (selector_clock d op) op w s x y ds limits G r St
    end.

Lemma factors_from : forall anchor i init es z tau own q c K st d J next dest,
  calling (snd z) = Some dest -> NativeUnrBufferHost.whole own q = false ->
  result_at anchor i init es z tau own (fun _ => c) K st (Normal (RVal VUnit)) ->
  crosses_factors q c K st d J next ->
  read_result anchor i init es z tau own (fun _ => d) J next (Normal (RVal VUnit)).
Proof.
  intros * End Clean Past Cross.
  refine (client_walk_from anchor _ _ _ _ _ _ _ _ _ _ _ _ _ End Past _).
  intros held At. destruct (read_factors _ _ _ _ _ _ _ Cross i tau own held At)
    as (events & saved & _ & Seen & _ & Walk & _).
  unfold NativeUnrTableRegistrationClient.physical in Walk. rewrite Clean in Walk.
  exists events,saved. exact (conj Walk Seen).
Qed.

Lemma factors_in_run : forall i init es z tau own q c K st d J next dest,
  calling (snd z) = Some dest -> NativeUnrBufferHost.whole own q = false ->
  past_result i init es z tau own (fun _ => c) K st (Normal (RVal VUnit)) ->
  crosses_factors q c K st d J next ->
  past_result i init es z tau own (fun _ => d) J next (Normal (RVal VUnit)).
Proof.
  intros * End Clean [pre Run] Cross.
  exact (read_forget _ _ _ _ _ _ _ _ _ _ _
    (factors_from pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Clean Run Cross)).
Qed.

Lemma nested_at : forall anchor i init es z tau own K M d a ix index key frame t ty q b single
    kind cur test ok bad result yes no cont ret w s parts ds limits G r St dest,
  let c := select_code a index key frame t ty q (at_cell b) single kind cur
    (conversion_branch test ok bad) result yes no cont ret in
  calling (snd z) = Some dest -> NativeUnrBufferHost.whole own q = false ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  fetch M (at_cell b) = Some (enc_of_term (Normalize.rfactors w s parts)) ->
  fetch M q = Some (factor_vector parts) ->
  fetch M index = Some (V_index ix) -> fits_index ix -> fetch M ty = Some (type_value w s) ->
  branch w s parts <> Direct ->
  result_at anchor i init es z tau own (fun _ => c) K (State M d) (Normal (accepted VUnit)) ->
  nested_entry anchor i init es z tau own K M d a ix index key frame t ty q b single
    kind cur test ok bad result yes no cont ret w s parts ds limits G r St.
Proof.
  intros * End Proper Model Term Facts Index Fit TypeAt Nested Past.
  assert (Below : NativeCxxLogic.below d M).
  { destruct Past as (z0 & post & out & held & _ & _ & _ & _ & At).
    exact (running_below _ _ _ _ _ _ _ _ At). }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Build].
  destruct (lookup b M) as [cl|] eqn:Look.
  2: { unfold fetch in Term. change (root (at_cell b)) with b in Term. rewrite Look in Term. discriminate. }
  exists cl. split;[exact Look|].
  pose proof (selected_operands w s parts) as Inputs.
  unfold c in Past.
  destruct (branch w s parts) as [|x|op x y] eqn:Route;[contradiction|subst parts|destruct Inputs as [-> Ops]].
  - pose proof (NativeUnrTablePathOutcome.pointed_builder M d a b cl ds limits G (S r) St Syntax.OConvert w s [x]
      Below Model Term Look) as (New & Apart & Prim).
    split;[exact Apart|]. split;[exact New|].
    destruct (conversion_crosses_exact a index key frame t ty q (at_cell b) single kind cur
      test ok bad result yes no cont ret M d K cl w s x (enc_of_term (Syntax.Prim Syntax.OConvert w s [x]))
      fields ix Look Term Facts TypeAt Index Fit Build Below) as (order & Cross & Last).
    pose proof (factors_from anchor _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Proper Past Cross) as Pick.
    refine (conversion_in_run anchor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dest End New Prim Apart Fit _).
    refine (read_advance anchor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End Pick _). exact (Last (actual i)).
  - pose proof (NativeUnrTablePathOutcome.pointed_builder M d a b cl ds limits G (S r) St op w s [x;y]
      Below Model Term Look) as (New & Apart & Prim).
    split;[exact Apart|]. split;[exact New|].
    pose proof (selection_crosses_exact a index key frame t ty q (at_cell b) single kind cur
      (conversion_branch test ok bad) result yes no cont ret M d K cl op w s x y (enc_of_term (Syntax.Prim op w s [x;y]))
      fields Look Term Facts TypeAt Build Below Ops) as Cross.
    exact (division_in_run anchor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End New Prim
      (factors_from anchor _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Proper Past Cross)).
Qed.

Lemma nested_in_run : forall anchor i init es z tau own K M d a ix index key frame t ty q b single
    kind cur test ok bad result yes no cont ret w s parts ds limits G r St dest,
  let c := select_code a index key frame t ty q (at_cell b) single kind cur
    (conversion_branch test ok bad) result yes no cont ret in
  calling (snd z) = Some dest -> NativeCxxValue.path q <> [] ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  fetch M (at_cell b) = Some (enc_of_term (Normalize.rfactors w s parts)) ->
  fetch M q = Some (factor_vector parts) ->
  fetch M index = Some (V_index ix) -> fits_index ix -> fetch M ty = Some (type_value w s) ->
  branch w s parts <> Direct ->
  result_at anchor i init es z tau own (fun _ => c) K (State M d) (Normal (accepted VUnit)) ->
  nested_entry anchor i init es z tau own K M d a ix index key frame t ty q b single
    kind cur test ok bad result yes no cont ret w s parts ds limits G r St.
Proof.
  intros * End Proper.
  exact (nested_at anchor i init es z tau own K M d a ix index key frame t ty q b single kind cur
    test ok bad result yes no cont ret w s parts ds limits G r St dest End (factor_field own q Proper)).
Qed.

From CppL Require Import NativeUnrTableBuildPrefixExit NativeUnrTablePathConvertText NativeUnrTablePathSelector
  NativeUnrTablePathConvertValue NativeUnrTableVariableConversion NativeUnrTablePathReturn NativeUnrTablePathStep NativeUnrTablePathRecurse.
From CppL Require NativeUnrBufferStack NativeKernelSubtractDiagnostic NativeKernelTrees Typing.

Lemma type_in_run : forall i init es z a tau own K M d n p rest w s x ds limits G r St dest,
  owed i -> fit (environment i) -> calling (snd z) = Some dest ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) -> NativeKernelTrees.term_fits x ->
  In (S (S n)) (NativeUnrBufferStack.automatics K) ->
  clear_result i init es z a tau own (fun _ => conversion_code a n p rest) K (State M d) (Normal (RVal VUnit)) ->
  exists call picks f answer,
    source_callback a n p rest call /\ d < f /\
    clear_result i init es z a picks own call K (State M f) answer /\
    match answer with
    | Normal v => type_reply ds G x v
    | Thrown e => NativeCxxLogic.only_allocation e
    end.
Proof.
  intros * Ow Fit End Model Prim Good Slot Past.
  destruct (conversion_inputs (actual i) K M d a n p rest w s x ds limits G r St Model Prim)
    as (call & pc & q & addr & pl & arg & Text & Callback & Ctx & Loc & Operand & Limits).
  set (args := convert_inputs pc q addr (List.length G) arg pl).
  set (cmd := Invoke type_of_call args call).
  destruct (advance_clear i init es z a tau own _ K M d _ (fun _ => cmd) K (State M (S d)) (Normal (RVal VUnit))
    [] dest End Past Text) as (pre & Clear & [data point] & post & out & held & Cut & Beg & Tail & Here & At).
  cbn [snd] in Here. subst point.
  set (origin := (tau,Running cmd K (State M (S d)))).
  set (plan := turn (actual i)).
  set (done := fun u fs z => through_call i origin (table_reply i u) fs z).
  destruct (type_response_client i origin [] plan tau own held call K M (S d) a ds limits G r St
    (RLoc pc) (RVal (VSpan q addr (List.length G))) (RLoc arg) (RLoc pl) x (S n) done
    ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) At Model Ctx Loc Operand Good Limits
    (fun _ _ _ Run _ => Run) Slot plan)
    as (events & picks & f & answer & saved & _ & _ & Seen & Later & _ & Moves & Typed).
  destruct (client_prefix _ _ _ (Moves Ow Fit eq_refl) data out post z dest Tail End)
    as (final & suffix & Parts & Steps & Rest).
  exists call,picks,f,answer.
  split;[exact Callback|]. split;[exact Later|]. split.
  - exists (pre ++ events). split.
    { exact (clear_through_reads _ _ _ _ _ Clear (through_client _ _ _ _ _ _ _ _ Beg
        (ex_intro _ out eq_refl) (Moves Ow Fit eq_refl))). }
    eexists _,suffix,out,saved.
    split;[now rewrite Cut,Parts,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Steps)|].
    exact (conj Rest (conj eq_refl Seen)).
  - destruct answer;[exact Typed|exact (proj1 Typed)].
Qed.

Definition value_started i init es z own a tau term ty ret K st :=
  past_result i init es z tau own (fun _ => builder_value a term ty ret) K st (Normal (RVal VUnit)).

Definition loaded_operand_with
    (progress : nat -> stmt -> nat -> bool -> (nat -> nat) -> place -> place -> (rv -> command) -> list NativeUnrMachine.frame -> NativeCxxValue.state -> Prop)
    a ix p k K M n w s x ds limits G r St :=
  exists N tail picks f fw fs cl ret,
    let frame := conversion_frame a N n ix (S r) in
    let stack := conversion_stack n k K in
    let st := after_types (memory frame) f fw fs in
    let operand := first_operand p cl in
    took_level a M (S r) N /\ next frame < f /\
    kernel_function 448 = Some (conversion_method type_of_call (inspect_source tail)) /\
    operand_callback a n p f tail ret /\ NativeKernelTrees.term_fits x /\ fits_width fw /\
    Typing.type_of (signature_of ds) G x = Some (Syntax.TInt fw fs) /\
    NativeKernelLinear.builder_at (memory st) a ds limits G r St /\
    fetch (memory st) p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) /\
    fetch (memory st) operand = Some (enc_of_term x) /\ root operand <> a /\
    fetch (memory st) (at_cell (S f)) = Some (type_value fw fs) /\ a < f /\
    progress f tail fw fs picks operand (at_cell (S f)) ret (reading_stack f stack) st.

Definition loaded_operand i init es z own a :=
  loaded_operand_with (fun _ _ _ _ tau term ty ret K st =>
    clear_result i init es z a tau own (fun _ => builder_value a term ty ret) K st (Normal (RVal VUnit))) a.

From CppL Require Import NativeUnrTableBuildFactorResult.

Definition failed_definition_for (allow : exception_kind -> Prop) i init es z own k K M :=
  exists picks f result,
    failed_as rejected allow result /\
    past_result i init es z picks own k K (State M f) result.
Definition failed_definition := failed_definition_for NativeCxxLogic.only_allocation.

Lemma operand_in_run : forall anchor i init es z tau own a ix p k K M n w s x ds limits G r St dest,
  owed i -> fit (environment i) -> calling (snd z) = Some dest ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  a < n -> root p <> a -> NativeKernelTrees.term_fits x ->
  clear_fields i init a anchor ->
  conversion_open anchor i init es z tau own a ix p k K M n w s x ds limits G r St ->
  failed_definition i init es z own k K M \/
  loaded_operand i init es z own a ix p k K M n w s x ds limits G r St.
Proof.
  intros * Ow Fit End Model Low Apart Good Clear (N & rest & Decl & Take & Built & Field & Open).
  destruct (operand_site _ Decl) as [tail ->].
  set (frame := conversion_frame a N n ix (S r)) in *.
  set (stack := conversion_stack n k K) in *.
  set (L := memory frame) in *.
  destruct (type_in_run i init es z a tau own stack L (next frame) n p (inspect_source tail) w s x
    ds limits G r St dest Ow Fit End Built Field Good (or_introl eq_refl) (read_clear _ _ _ _ _ _ _ _ _ _ _ _ Clear Open))
    as (call & picks & f & answer & Callback & Later & At & Typed).
  destruct (conversion_type_cases (actual i) a n p tail f L stack ds G x call answer Callback
    ltac:(destruct answer;[exact Typed|exact I]))
    as [(costs & tick & result & Text & Kind)|(fw & fs & -> & Valid & TypeOf)].
  - left. exists picks,tick,result. split.
    { destruct Kind as [Error|(e & -> & [->|Allocated])];[now left| |].
      - right. exists e. now split.
      - right. exists e. now split. }
    refine (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (costs ++ []) _ End (clear_result_forget _ _ _ _ _ _ _ _ _ _ _ At) _).
    exact (passage_join _ _ _ _ [] _ Text (conversion_return _ _ _ _ _ _ _ _ _ _ _ Low
      (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Take))
      (undo_level _ _ _ _ _ _ _ _ Model Take))).
  - right.
    assert (Below : NativeCxxLogic.below f L).
    { destruct At as (pre & _ & z0 & post & out & held & _ & _ & _ & _ & Seen).
      exact (running_below _ _ _ _ _ _ _ _ Seen). }
    destruct (integer_inputs (actual i) a n p tail f L stack fw fs w s x ds limits G r St call
      Callback Built Field Below) as (Earlier & Older & Builder & Here & cl & ret & Next & Text & Input & Ty).
    exists N,tail,picks,f,fw,fs,cl,ret.
    split;[exact Take|]. split;[exact Later|]. split;[exact Decl|]. split;[exact Next|].
    split;[exact Good|]. split;[exact Valid|]. split;[exact TypeOf|].
    split;[exact Builder|]. split;[exact Here|]. split;[exact Input|]. split;[exact Apart|].
    split;[exact Ty|]. split;[exact Earlier|].
    refine (advance_clear _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End At _). exact Text.
Qed.

Lemma failed_index : forall i init es z a own k K r base ty w s parts q n f idx b sf x y t cell R d ptr nested dest,
  let M := (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: memory (frame_at a R n true) in
  let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  let next := definition_resume nested a ty q Return n f idx b sf d in
  owed i -> fit (environment i) -> calling (snd z) = Some dest -> a < n ->
  factor_caller a base k K ty w s parts ->
  NativeKernelLinearMembers.moved a base R -> NativeKernelLinear.level_at R a r ->
  failed_definition i init es z own next (Automatic d :: F) ((d,ptr) :: M) ->
  exists picks c answer, failed_as factor_error NativeCxxLogic.only_allocation answer /\
    index_result i init es z a picks own k K r base ty w s parts n c answer.
Proof.
  intros * Ow Fit End Low Caller Moved Level (picks & clock & result & Kind & Past).
  pose proof (index_exit_in_run i init es z a picks own k K r base ty w s parts n f idx b sf x y t cell R)
    as Exit.
  pose (done := fun v => Leave (Leave (index_exit Return n (CReturn v)))).
  assert (Refused : forall b' answer, failed_as factor_error NativeCxxLogic.only_allocation answer ->
      past_result i init es z picks own done F (State M b') answer ->
      index_result i init es z a picks own k K r base ty w s parts n b' answer).
  { intros * Failed [pre Run].
    refine (Exit b' answer dest Ow Fit End Low Caller Moved Level _ pre Run _ _).
    - right. destruct Failed as [Error|(err & -> & _)];[now left|right;now exists err].
    - destruct Failed as [(err & -> & _)|(err & -> & _)];discriminate. }
  destruct Kind as [(err & -> & Core)|(e & -> & Allocated)].
  - exists picks,(after err (S clock)),(definition_refused (actual i) clock err).
    split;[exact (index_refused (actual i) clock err Core)|].
    refine (Refused _ _ (index_refused (actual i) clock err Core) _).
    refine (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (copy_request err (S clock)) _ End Past _).
    exact (defined_failure (actual i) nested a ty q Return n f idx b sf d ptr M clock F err Core).
  - exists picks,clock,(Thrown e). split;[right;exists e;now split|].
    refine (Refused _ _ (or_intror (ex_intro _ e (conj eq_refl Allocated))) _).
    refine (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End Past _).
    apply pass_drop. apply resting.
Qed.

Lemma selection_caller : forall a M n f w s parts budget ty k K L base R fuel,
  factor_frame a M n f w s parts budget ty k K ->
  M = (f,Cell 0 (enc_typed w s (Normalize.rfactors w s parts))) :: memory (frame_at a L n true) ->
  took_level a base (S fuel) L -> NativeKernelLinearMembers.moved a base R ->
  exists initial, factor_caller a initial k K ty w s parts /\ NativeKernelLinearMembers.moved a initial R.
Proof.
  intros * (_ & _ & _ & orig & U & Layout & _ & _ & First & _ & _ & Caller) Shape Paid [cl Current].
  rewrite Layout in Shape. unfold frame_at in Shape. cbn [born memory next] in Shape.
  injection Shape as Same. subst U.
  exists orig. split;[exact Caller|].
  pose proof (proj1 (NativeKernelLinearMembers.level_assigned _ _ _ _ First)) as Earlier.
  destruct (proj1 (NativeKernelLinearMembers.level_assigned _ _ _ _ Paid)) as [v Change].
  assert (Last : R = update a cl L).
  { rewrite Change,Current. symmetry. apply NativeCxxHeapLogic.update_update. }
  rewrite Last. exact (NativeKernelLinearMembers.moved_step _ _ _ _ Earlier).
Qed.

From CppL Require Import NativeUnrTablePickedDivisions NativeUnrTablePickedPolicy.
From CppL Require NativeUnrTableRecorded NativeUnrTableLoan NativeUnrTableCallbacks NativeUnrTableBuilder
  NativeUnrTableChecking NativeUnrTableLastCache.

Lemma first_division_map : forall M a ds limits G r St n,
  NativeKernelLinear.builder_at M a ds limits G r St -> Linear.sdivs St = [] ->
  exists g, map_at T_divisions [] g (State M n) (NativeUnrTableBuilder.divisions_field a).
Proof.
  intros * Model Empty.
  destruct (NativeUnrTableBuilder.builder_divisions _ _ _ _ _ _ _ n Model)
    as (g & [|[[w s] t] dt] & [_ Has] & _ & Map);[now exists g|].
  pose proof (proj1 (Has w s t) (or_introl eq_refl)) as Bad. rewrite Empty in Bad. discriminate.
Qed.

Lemma first_division_link : forall i init es z a,
  first_builder_call i init es z a ->
  forall tau own h cmd K M n ds limits G r St,
  client_at i (at_host i tau own h cmd K) (tau,Running cmd K (State M n)) ->
  NativeKernelLinear.builder_at M a ds limits G r St -> Linear.sdivs St = [] ->
  exists B g, NativeUnrTableProjection.linked
    (Site (NativeUnrTableBuilder.divisions_field a) 0 (State M n) B 0 0) h 0 Leaf [] g.
Proof.
  intros * First. intros * At Model Empty.
  pose proof First as (Q & pre & mid & post & picks & held & saved & F & k & pc & pl & ps & goal & facts &
    ret & q & f & count & N & ds0 & limits0 & G0 & Fs & P & places & refute & p & _ & _ & _ & _ & _ & _ & Old & _).
  destruct (first_factor_tables [] a (links_at_entry _ _ _ _ _ First) _ _ _ _ _ Old) as (D & m & vt & B & tree & _ & Table & Low & Seen).
  destruct (first_division_map _ _ _ _ _ _ _ (S a) Old eq_refl) as (tag & Start).
  pose proof (map_fetch _ _ _ _ _ Start) as Read. cbn [memory] in Read.
  unfold NativeUnrTableBuilder.divisions_field in Read. rewrite Seen in Read. injection Read as Rows.
  assert (Done : tree = Leaf).
  { destruct tree;[reflexivity|]. cbn [rows] in Rows. destruct (rows tree1);discriminate. }
  subst tree.
  destruct (first_division_map _ _ _ _ _ _ _ n Model Empty) as (g & Map).
  exists B,g. split;[exact Table|]. split;[exact Low|]. split;[reflexivity|]. split;[exact I|].
  split;[|apply NativeUnrTableBuilder.divisions_owner].
  pose proof (projected_view i tau (fun _ => cmd) K own h M n (Normal (RVal VUnit)) At) as View.
  destruct At as (_ & (_ & _ & _ & Tags) & _).
  exact (projected_map Leaf _ _ _ _ _ _ Map View (separate_map _ _ _ _ _ _ _ Tags Map
    (NativeUnrTableBuilder.divisions_owner a))).
Qed.

Lemma argument_in_run : forall i init es z pre data out post first dest tau own start qs area tag tree dt g key k K M n res
    before chosen,
  let c := Invoke 136 (division_args (receiver area) key) k in
  es = pre ++ post -> runs (initial i init) pre (data,(A.outside false out first,0)) ->
  runs (data,(A.outside false out first,0)) post z -> calling (snd z) = Some dest ->
  host_walk first before chosen ->
  argument_endpoint i chosen start tau own qs area tag tree dt g key k K M n res ->
  map_at T_divisions (rows tree) g (State M n) (receiver area) /\
  read_result pre i init es z tau own (fun _ => c) K (State M n) res.
Proof.
  intros * Cut Beg Tail End Start (events & saved & _ & Walk & _ & Seen & _ & Map & _).
  split;[exact Map|].
  destruct (client_prefix _ _ _ (walks_together _ _ _ Start _ _ Walk) data out post z dest Tail End)
    as (final & suffix & Parts & Steps & Rest).
  exists (pre ++ (before ++ events)). split.
  { exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ out eq_refl) (walks_together _ _ _ Start _ _ Walk)). }
  eexists _,suffix,out,saved.
  split;[now rewrite Cut,Parts,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Steps)|].
  exact (conj Rest (conj eq_refl Seen)).
Qed.

Definition division_table_at keys :=
  exists B slot tag t, table_in (memory B) slot tag t /\ NativeCxxLogic.below (next B) (memory B) /\
    rows t = map division_row keys.

Lemma singleton_division_map : forall M a ds limits G r St n w s t,
  NativeKernelLinear.builder_at M a ds limits G r St -> Linear.sdivs St = [(w,s,t)] ->
  exists g, map_at T_divisions [division_row (w,s,t)] g (State M n) (NativeUnrTableBuilder.divisions_field a).
Proof.
  intros * Model Single.
  destruct (NativeUnrTableBuilder.builder_divisions _ _ _ _ _ _ _ n Model)
    as (g & dt & [Order Has] & _ & Map).
  assert (Only : forall i b u, In (i,b,u) dt -> (i,b,u) = (w,s,t)).
  { intros * Inside. apply Has in Inside. rewrite Single in Inside.
    cbn [Linear.mem_div] in Inside. rewrite orb_false_r in Inside.
    apply NativeKernelLinearValues.key_eqb_same in Inside. congruence. }
  assert (Hit : In (w,s,t) dt).
  { apply Has. rewrite Single. cbn [Linear.mem_div].
    rewrite (proj2 (NativeKernelLinearValues.key_eqb_same w s t w s t) eq_refl). reflexivity. }
  destruct dt as [|[[w0 s0] t0] dt];[contradiction|].
  pose proof (Only w0 s0 t0 (or_introl eq_refl)) as Eq. injection Eq as -> -> ->.
  destruct dt as [|[[w0 s0] t0] dt];[now exists g|].
  pose proof (Only w0 s0 t0 (or_intror (or_introl eq_refl))) as Eq. injection Eq as -> -> ->.
  pose proof (NativeKernelLinearValues.division_rows_sorted _ Order) as Ascending.
  inversion Ascending as [|u us Tail Later];subst.
  exact (False_rect _ (NativeKernelLinearValues.key_lt_irrefl _ (Forall_inv Later))).
Qed.

Definition division_request_for keys anchor i init es z tau own a p k K M n w s x y ds limits G r St :=
  exists N yes no rest,
    let st := frame_at a N n true in
    let j := next st in
    let H := quotient_in (memory st) j w s x y in
    let F := Automatic (quotient_cell j) :: division_stack n k K in
    let tail := guard_tail a p (at_cell (S n)) (RClass 9%positive) (guard_branch yes no rest) (exit_scope n) j in
    let loc := NativeUnrTableBuilder.divisions_field a in
    let c := Invoke 136 (division_args loc (quotient_key w s x y)) (division_cont tail) in
    kernel_function 449 = Some (division_method (guard_stmt yes no rest)) /\
    took_level a M (S r) N /\
    NativeKernelLinear.builder_at (memory st) a ds limits G r St /\
    serve (actual i) (S j) 0 (vector_copy x y) = None /\
    serve (actual i) (key_clock j) 0 (quotient_copy w s x y) = None /\
    NativeKernelLinearValues.key_fits (quotient_key w s x y) /\
    fetch H loc = Some (map_value T_divisions (map division_row keys)) /\
    read_result anchor i init es z tau own (fun _ => c) F (State H (S (key_clock j))) (Normal (RVal VUnit)).
Definition division_request := division_request_for [].

Lemma quotient_for : forall keys anchor i init es z tau own a p k K M n op w s x y ds limits G r St dest,
  calling (snd z) = Some dest ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  a < n ->
  (forall held cmd F L j, client_at i (at_host i tau own held cmd F) (tau,Running cmd F (State L j)) ->
     NativeKernelLinear.builder_at L a ds limits G r St ->
     exists B slot tag tree g, NativeUnrTableProjection.linked
       (Site (NativeUnrTableBuilder.divisions_field a) slot (State L j) B 0 0) held tag tree keys g) ->
  Syntax.int_ty_ok w s = true ->
  NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  division_open anchor i init es z tau own a p k K M n op w s x y ds limits G r St ->
  (exists tau' f err, NativeCxxLogic.only_allocation err /\
    past_result i init es z tau' own k K (State M f) (Thrown err)) \/
  division_request_for keys anchor i init es z tau own a p k K M n w s x y ds limits G r St.
Proof.
  intros * End Model Early Table Width X Y
    (N & yes & no & rest & Decl & Put & Built & Prim & pre & Flow & [data point] & post & out & held &
     Cut & Beg & Tail & Here & At).
  cbn [snd] in Here. subst point.
  set (st := frame_at a N n true) in *.
  set (j := next st).
  set (F := division_stack n k K).
  set (L := memory st) in *.
  destruct (Table held (live_guard a p n yes no rest) F L j At Built) as (B0 & slot & tag & tree & g & Link).
  pose proof (proj1 (proj2 (proj2 Link))) as Rows.
  destruct (division_arguments i tau own held L j F a p (at_cell (S n)) (RClass 9%positive) division_kind None
    (guard_branch yes no rest) (exit_scope n) op w s x y slot (State L j) B0 0 0 tag tree keys g
    At Link Prim Width X Y) as (Valid & _ & before & cmd & saved & _ & Start & _ & Args).
  pose proof (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Put)) as Level.
  pose proof (undo_level _ _ _ _ _ _ _ _ Model Put) as Raise.
  destruct (serve (actual i) (S j) 0 (vector_copy x y)) as [err|] eqn:One.
  - destruct (argument_in_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Cut Beg Tail End Start Args) as [_ Past].
    left. exists tau,(S (S j)),err. split;[exact (serve_kind _ _ _ _ _ One)|].
    refine (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End (read_forget _ _ _ _ _ _ _ _ _ _ _ Past) _).
    exact (release_raised _ _ _ _ _ _ _ _ _ _ Early Level Raise).
  - destruct (argument_in_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Cut Beg Tail End Start Args) as [Map Past].
    unfold granted in Past.
    destruct (serve (actual i) (key_clock j) 0 (quotient_copy w s x y)) as [err|] eqn:Two.
    + left. exists tau,(S (key_clock j)),err. split;[exact (serve_kind _ _ _ _ _ Two)|].
      refine (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End (read_forget _ _ _ _ _ _ _ _ _ _ _ Past) _).
      apply pass_drop. exact (release_raised _ _ _ _ _ _ _ _ _ _ Early Level Raise).
    + right. exists N,yes,no,rest.
      split;[exact Decl|]. split;[exact Put|]. split;[exact Built|].
      split;[exact One|]. split;[exact Two|]. split;[exact Valid|].
      rewrite <- Rows. exact (conj (map_fetch _ _ _ _ _ Map) (read_join _ _ _ _ _ _ _ _ _ _ _ _ Flow Past)).
Qed.

Lemma quotient_in_run : forall anchor i init es z tau own a p k K M n op w s x y ds limits G r St dest,
  first_builder_call i init es z a -> calling (snd z) = Some dest ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  a < n -> Linear.sdivs St = [] -> Syntax.int_ty_ok w s = true ->
  NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  division_open anchor i init es z tau own a p k K M n op w s x y ds limits G r St ->
  (exists tau' f err, NativeCxxLogic.only_allocation err /\
    past_result i init es z tau' own k K (State M f) (Thrown err)) \/
  division_request anchor i init es z tau own a p k K M n w s x y ds limits G r St.
Proof.
  intros * First End Model Early Empty.
  refine (quotient_for [] anchor i init es z tau own a p k K M n op w s x y ds limits G r St dest End Model Early _).
  intros * At Built.
  destruct (first_division_link i init es z a First tau own held cmd F L j ds limits G r St At Built Empty)
    as (B & g & Link). now exists B,0,0,Leaf,g.
Qed.

Lemma quotient_again : forall anchor i init es z tau own a p k K M n op w s x y ds limits G r St dest,
  division_table_at [quotient_key w s x y] -> calling (snd z) = Some dest ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  a < n -> Linear.sdivs St = [quotient_key w s x y] -> Syntax.int_ty_ok w s = true ->
  NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  division_open anchor i init es z tau own a p k K M n op w s x y ds limits G r St ->
  (exists tau' f err, NativeCxxLogic.only_allocation err /\
    past_result i init es z tau' own k K (State M f) (Thrown err)) \/
  division_request_for [quotient_key w s x y] anchor i init es z tau own a p k K M n w s x y ds limits G r St.
Proof.
  intros * (B & slot & tag & tree & Stored & Small & Rows) End Model Early Single Width X Y.
  refine (quotient_for [quotient_key w s x y] anchor i init es z tau own a p k K M n op w s x y ds limits G r St dest
    End Model Early _ Width X Y).
  intros * At Built.
  destruct (singleton_division_map _ _ _ _ _ _ _ j _ _ _ Built Single) as (g & Map).
  change (map_at T_divisions (map division_row [quotient_key w s x y]) g (State L j)
    (NativeUnrTableBuilder.divisions_field a)) in Map. rewrite <- Rows in Map.
  exists B,slot,tag,tree,g. split;[exact Stored|]. split;[exact Small|]. split;[exact Rows|].
  split;[exact (conj (quotient_fits _ _ _ _ Width X Y) I)|].
  split;[|apply NativeUnrTableBuilder.divisions_owner].
  pose proof (projected_view i tau (fun _ => cmd) F own held L j (Normal (RVal VUnit)) At) as View.
  destruct At as (_ & (_ & _ & _ & Tags) & _).
  exact (projected_map tree _ _ _ _ _ _ Map View (separate_map _ _ _ _ _ _ _ Tags Map
    (NativeUnrTableBuilder.divisions_owner a))).
Qed.

Lemma division_linked_at : forall R M c D p key k,
  NativeUnrTableReceivers.linked R M c D (Invoke 136 (division_args p key) k) ->
  exists slot tag g t dt, addresses R p = Some slot /\ table_in D slot tag t /\
    (depth t < 2 ^ 28)%Z /\ rows t = map division_row dt /\ every NativeKernelLinearValues.key_fits dt /\
    map_at T_divisions (rows t) g (State M c) p /\ own_object p.
Proof.
  intros * Link. inversion Link;subst.
  do 5 eexists. split;[eassumption|]. split;[eassumption|]. split;[eassumption|].
  split;[eassumption|]. split;[eassumption|]. split;eassumption.
Qed.

Lemma division_site_at : forall R M c D p key k,
  NativeUnrTableReceivers.linked R M c D (Invoke 136 (division_args p key) k) ->
  fetch M p = Some (map_value T_divisions []) ->
  exists slot tag g, addresses R p = Some slot /\ table_in D slot tag Leaf /\
    map_at T_divisions (rows Leaf) g (State M c) p /\ own_object p.
Proof.
  intros * Link Empty. destruct (division_linked_at _ _ _ _ _ _ _ Link)
    as (slot & tag & g & t & dt & Addr & Stored & Depth & Rows & Valid & Map & Own).
  pose proof (map_fetch _ _ _ _ _ Map) as Get.
  change (fetch M p = Some (map_value T_divisions (rows t))) in Get.
  rewrite Empty in Get. injection Get as Zero.
  destruct t as [|l j v w h r];[|cbn [rows] in Zero;destruct (rows l);discriminate].
  exists slot,tag,g. exact (conj Addr (conj Stored (conj Map Own))).
Qed.

Lemma fresh_division : forall E ks key p M g marks res d ns t' N g' b f r,
  search_result ks (eq (Some (Keys.enc_key key))) Leaf marks res ->
  division_change E Leaf (division_row key) p M g res d ns t' N g' b f r ->
  (exists err, r = Thrown err /\ N = M) \/
  (r = Normal (put_answer (stamped (S g) p) 0 true) /\ rows t' = [division_row key] /\
    assign true M p (map_value T_divisions [division_row key]) = Some N).
Proof.
  intros E ks key p M g marks [[j [|]]|e] d ns t' N g' b f r Search Change.
  - destruct Search as [q Found]. inversion Found.
  - change (descent ks (eq (Some (Keys.enc_key key))) Leaf marks j None) in Search.
    inversion Search;subst.
    destruct Change as (_ & _ & Result).
    destruct (serve E d 0 [Row (i_key T_divisions) (i_value T_divisions)]).
    + destruct Result as (_ & -> & _ & -> & _). left. eexists. now split.
    + destruct Result as (_ & -> & _ & _ & Rows & Put).
      rewrite Rows in Put. right. exact (conj eq_refl (conj Rows Put)).
  - destruct Change as (_ & _ & _ & -> & _ & -> & _). left. now exists e.
Qed.

(* The saved table may be used again after any number of operations on
   other fields.  Delimit the interval at the actual return, so that a
   call earlier in the lifetime of the Builder is not mistaken for a
   second write. *)
Definition division_guard (cache_start : option nat) i init es z a tables (pre : list event) :=
  calls_in (reads_field (cache_field a)) i init
    (match cache_start with None => since_birth a | Some base => fun j _ => base <= j end) (List.length pre) /\
  recorded_field i init es z a F_divisions_ T_divisions (fst tables) pre /\
  variable_guard i init es z a (snd tables) pre.

Lemma guard_update : forall (cache_start : option nat) i init es z a tables pre later keys,
  division_guard cache_start i init es z a tables pre ->
  (forall f, f = F_values_ \/ f = F_divisions_ ->
    forall sel,
    let p := NativeCxxValue.member (at_cell a) f in
    calls_in (reads_field p) i init sel (List.length pre) ->
    calls_in (reads_field p) i init sel (List.length later)) ->
  variable_guard i init es z a keys later ->
  division_guard cache_start i init es z a (fst tables,keys) later.
Proof.
  intros * [Read [Known _]] Safe Vars. split.
  - exact (Safe F_values_ (or_introl eq_refl) _ Read).
  - split;[|exact Vars]. intros s Life After. apply (Known s Life).
    refine (field_since_join _ _ _ _ _ _ _ _ After).
    refine (Safe F_divisions_ (or_intror eq_refl) _ _).
    intros prefix x tau own h K id args k Run Short Lower. lia.
Qed.

Lemma guard_through : forall (cache_start : option nat) i init es z a tables pre later,
  division_guard cache_start i init es z a tables pre ->
  (forall f, f <> F_terms -> forall sel,
    let p := NativeCxxValue.member (at_cell a) f in
    calls_in (reads_field p) i init sel (List.length pre) ->
    calls_in (reads_field p) i init sel (List.length later)) ->
  division_guard cache_start i init es z a tables later.
Proof.
  intros * Guard Safe. destruct tables as [rows keys].
  refine (guard_update cache_start _ _ _ _ _ _ _ _ _ Guard _ _).
  - intros field Kind. apply Safe. destruct Kind as [->| ->];discriminate.
  - refine (carry_variables _ _ _ _ _ _ _ _ (proj2 (proj2 Guard)) _).
    refine (Safe F_variables_ ltac:(discriminate) _ _).
    intros prefix x tau own h K id args k Run Short Lower. lia.
Qed.

Lemma guard_terms : forall (cache_start : option nat) i init es z a tables pre later,
  division_guard cache_start i init es z a tables pre -> terms_only i init pre later ->
  division_guard cache_start i init es z a tables later.
Proof.
  intros * Guard Flow. refine (guard_through cache_start _ _ _ _ _ _ _ _ Guard _).
  intros f Kind sel. exact (other_fields_selected _ _ _ _ Flow sel a f Kind).
Qed.

Lemma guard_reads : forall (cache_start : option nat) i init es z a rows pre later,
  division_guard cache_start i init es z a rows pre -> only_reads i init pre later ->
  division_guard cache_start i init es z a rows later.
Proof.
  intros * Guard Flow. exact (guard_terms cache_start _ _ _ _ _ _ _ _ Guard (reads_terms_only _ _ _ _ Flow)).
Qed.

(* The cache insert starts its own read interval. The division and
   variable receipts carry across the same member call unchanged. *)
Lemma guard_after_save : forall cache_start i init es z a tables pre later,
  division_guard cache_start i init es z a tables pre ->
  through_calls i init pre later (cache_put a) ->
  division_guard (Some (List.length later)) i init es z a tables later.
Proof.
  intros * (_ & Divisions & Variables) Write.
  assert (Kept : forall f, f <> F_values_ ->
    field_since i init a f (List.length pre) (List.length later)).
  { intros f Away. refine (Write (reads_field (NativeCxxValue.member (at_cell a) f)) _ _ _ _).
    - intros id args k ReadOnly more Shape. exact ReadOnly.
    - intros id args k (_ & tail & ->) more Shape. exfalso. apply Away.
      unfold values_field,NativeCxxValue.member in Shape. inversion Shape. reflexivity.
    - intros p x tau own h K id args k Run Short From. lia. }
  split;[intros p x tau own h K id args k Run Short From;lia|]. split.
  - intros s Life After. apply (Divisions s Life).
    exact (field_since_join _ _ _ _ _ _ _ (Kept F_divisions_ ltac:(discriminate)) After).
  - exact (carry_variables _ _ _ _ _ _ _ _ Variables (Kept F_variables_ ltac:(discriminate))).
Qed.

Lemma untouched_field : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall pre f T, other_table f ->
  calls_before (reads_field (NativeCxxValue.member (at_cell a) f)) i init a (List.length pre) ->
  recorded_field i init es z a f T [] pre.
Proof.
  intros * Ready Ow Fit Earlier Prior pre f T Other Clear s Life Kept p Get.
  split;[exact Get|]. left. split;[reflexivity|]. left.
  refine (proj2 (builder_rows NativeUnrTableCacheTag.launched_cache i init Ready Ow Fit
    es z s a f Earlier Prior Life Other) _ T Get).
  intros R v back. apply (no_field_receipt i init _ Ready Ow Fit Earlier Prior a f R v back).
  intros prefix x tau own h K id args k Beg Short Born Call.
  destruct (lt_dec (List.length prefix) (List.length pre)) as [Before|After].
  - exact (Clear _ _ _ _ _ _ _ _ _ Beg Before Born Call).
  - exact (Kept _ _ _ _ _ _ _ _ _ Beg Short (proj1 (Nat.nlt_ge _ _) After) Call).
Qed.

Lemma literal_guard : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall pre, reads_from i init a (List.length pre) ->
  division_guard None i init es z a ([],[]) pre.
Proof.
  intros * Ready Ow Fit Earlier Prior pre Reads.
  pose proof (reads_each_field _ _ _ _ Reads) as Clear.
  split;[exact (Clear _)|]. split.
  - exact (untouched_field _ _ _ _ _ Ready Ow Fit Earlier Prior pre F_divisions_ T_divisions
      (or_introl eq_refl) (Clear _)).
  - intros St vt Keys [_ Lookup]. change (Linear.svarmap St = []) in Keys.
    destruct vt as [|[[[w s] t] j] tail].
    + exact (untouched_field _ _ _ _ _ Ready Ow Fit Earlier Prior pre F_variables_ T_variables
        (or_intror (or_introl eq_refl)) (Clear _)).
    + pose proof (proj1 (Lookup w s t j) (or_introl eq_refl)) as Found.
      rewrite Keys in Found. discriminate.
Qed.

Lemma initial_guard : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall pre keys, clear_fields i init a pre -> variable_guard i init es z a keys pre ->
  forall divisions, divisions = [] ->
  division_guard None i init es z a (map division_row divisions,keys) pre.
Proof.
  intros * Ready Ow Fit Earlier Prior pre keys Clear Vars divisions ->.
  split;[exact (proj1 Clear F_values_ ltac:(discriminate) ltac:(discriminate))|].
  split;[|exact Vars].
  exact (untouched_field _ _ _ _ _ Ready Ow Fit Earlier Prior pre F_divisions_ T_divisions
    (or_introl eq_refl) (proj1 Clear F_divisions_ ltac:(discriminate) ltac:(discriminate))).
Qed.

Definition guarded_result (cache_start : option nat) i init es z a rows tau own ret K st answer :=
  exists pre, division_guard cache_start i init es z a rows pre /\ result_at pre i init es z tau own ret K st answer.

Lemma guarded_forget : forall (cache_start : option nat) i init es z a rows tau own ret K st answer,
  guarded_result cache_start i init es z a rows tau own ret K st answer ->
  past_result i init es z tau own ret K st answer.
Proof. intros * (pre & _ & Run). now exists pre. Qed.

Lemma guarded_read : forall (cache_start : option nat) pre i init es z a rows tau own ret K st answer,
  division_guard cache_start i init es z a rows pre -> read_result pre i init es z tau own ret K st answer ->
  guarded_result cache_start i init es z a rows tau own ret K st answer.
Proof.
  intros * Guard (next & Flow & Run). exists next.
  exact (conj (guard_reads cache_start _ _ _ _ _ _ _ _ Guard Flow) Run).
Qed.

Lemma guarded_advance : forall (cache_start : option nat) i init es z a rows tau own k K M d prior ret J u result cost dest,
  calling (snd z) = Some dest ->
  guarded_result cache_start i init es z a rows tau own k K (State M d) prior ->
  passage (actual i) cost (ends k K (State M d) prior) (ends ret J u result) ->
  guarded_result cache_start i init es z a rows tau own ret J u result.
Proof.
  intros * End (pre & Guard & Run) Text.
  exact (guarded_read cache_start _ _ _ _ _ _ _ _ _ _ _ _ _ Guard
    (advance_result_at pre i init es z tau own k K M d prior ret J u result cost dest End Run Text)).
Qed.

Lemma guarded_pair : forall (cache_start : option nat) i init es z a rows tau own c K st d J next dest,
  calling (snd z) = Some dest ->
  guarded_result cache_start i init es z a rows tau own (fun _ => c) K st (Normal (RVal VUnit)) ->
  paired c K st d J next ->
  guarded_result cache_start i init es z a rows tau own (fun _ => d) J next (Normal (RVal VUnit)).
Proof.
  intros * End (pre & Guard & Run) Pair.
  refine (guarded_read cache_start _ _ _ _ _ _ _ _ _ _ _ _ _ Guard _).
  refine (paired_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ End _ Pair).
  exists pre. split;[intros P _ _ sel Before;exact Before|exact Run].
Qed.

Definition posted_answer i init es z a rows tau own k K st res :=
  exists prefix entry suffix out saved digits,
    let target := response_point (actual i) tau own saved k K res 0 in
    division_guard None i init es z a rows prefix /\ es = prefix ++ suffix /\ runs (initial i init) prefix entry /\ runs entry suffix z /\
    snd entry = (A.outside false out target,digits) /\ client_at i target (tau,ends k K st res).

Lemma advance_posted : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall a rows tau own k K M f prior cmd F st res cost dest,
  calling (snd z) = Some dest ->
  posted_answer i init es z a rows tau own k K (State M f) prior ->
  passage (actual i) cost (ends k K (State M f) prior) (ends (fun _ => cmd) F st res) ->
  (forall n bits code, cmd <> NativeUnrLibrary.turn_number (S n) bits (fun _ => code)) ->
  guarded_result None i init es z a rows tau own (fun _ => cmd) F st res.
Proof.
  intros * Ready Ow Fit Earlier. intros * End
    (pre & x & post & out & held & count & Guard & Cut & Beg & Tail & Back & At) Text Plain.
  set (entry := (tau,ends k K (State M f) prior)).
  destruct (response_progress i entry [] (turn (actual i)) tau own held k K M f prior (fun _ => cmd) F st res cost
    ltac:(apply keep_course;[constructor|destruct prior;intros [Lost|Lost];discriminate]) At Text)
    as (ns & events & saved & _ & _ & Walk & _ & Last).
  destruct (to_next_call _ _ _ Walk x post z dest Tail ltac:(rewrite Back;eexists;reflexivity) End)
    as (y & suffix & Parts & Steps & Rest & _).
  destruct (counted_gap _ _ _ Walk _ _ _ _ Back Steps) as [number Here].
  pose proof (routed_join _ _ _ _ _ Beg Steps) as Run.
  assert (Len : List.length (pre ++ events) <= List.length es)
    by (rewrite Cut,Parts,app_assoc,(length_app (pre ++ events) suffix);lia).
  pose proof (NativeUnrTableLiteralReturn.immediate_reply _ _ _ Ready Ow Fit Earlier
    false _ _ _ _ _ _ _ _ _ _ Len Run Here (fun _ => Plain)) as Zero. subst number.
  exists (pre ++ events). split.
  { refine (guard_reads None _ _ _ _ _ _ _ _ Guard _).
    exact (through_client _ _ _ _ _ _ _ _ Beg ltac:(rewrite Back;eexists;reflexivity) Walk). }
  exists y,suffix,out,saved.
  split;[now rewrite Cut,Parts,app_assoc|]. exact (conj Run (conj Rest (conj Here Last))).
Qed.

Lemma division_receipt : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall pre u v e post dest sigma own h k K M c a w s x y keys,
  let p := NativeUnrTableBuilder.divisions_field a in
  let key := quotient_key w s x y in
  let cmd := Invoke 136 (division_args p key) k in
  let first := at_host i sigma own h cmd K in
  es = pre ++ e::post -> runs (initial i init) pre (u,v) ->
  calling v = Some first -> runs (u,v) (e::post) z -> calling (snd z) = Some dest ->
  client_at i first (sigma,Running cmd K (State M c)) ->
  NativeKernelLinearValues.key_fits key ->
  calls_before (reads_field (cache_field a)) i init a (List.length pre) ->
  variable_guard i init es z a keys pre ->
  exists t g ks marks res d ns t' dt' N g' f answer tau b site saved tag,
    fetch M p = Some (map_value T_divisions (rows t)) /\
    search_result ks (eq (Some (Keys.enc_key key))) t marks res /\
    Forall typed_mark marks /\
    division_change (actual i) t (division_row key) p M g res d ns t' N g' b f answer /\
    NativeUnrTableProjection.linked site saved tag t' dt' g' /\
    fetch N p = Some (map_value T_divisions (rows t')) /\
    posted_answer i init es z a (rows t',keys) tau own k K (State N f) answer /\
    (forall err, answer <> Thrown err).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Run Call Path End At Good Cache Variables.
  assert (Lt : List.length pre < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
  destruct (prior_link (storage_at_launch NativeUnrTableCacheTag.launched_cache)
    _ _ _ Ready Ow Fit Earlier Prior pre u v sigma own h K 136 (division_args p key) k Lt Run Call)
    as (pi & Past & View & Owned & Link).
  rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) in Link.
  destruct (division_linked_at _ _ _ _ _ _ _ Link)
    as (slot & tag & g & t & dt & Addr & Stored & Depth & Rows & Valid & Map & Own).
  destruct (member_until _ _ _ _ _ _ Path Call End)
    as (site & fs & mid & rest & out & back & num & Found & Parts & Head & Tail & Text & Back & Saved & _).
  assert (Free : NativeUnrTableLoan.delivered false (AtClient out back) = false)
    by (unfold NativeUnrTableLoan.delivered;destruct (snd (snd back));reflexivity).
  change (snd mid = (A.outside (NativeUnrTableLoan.delivered false (AtClient out back)) out back,num)) in Back.
  rewrite Free in Back.
  pose proof (located_at (fst u) (actual i) sigma own h 136 (division_args p key) k K
    p slot site eq_refl Addr Found) as Located.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  assert (ReadsAfter : calls_before (reads_field (cache_field a)) i init a (List.length (pre ++ fs))).
  { rewrite length_app.
    refine (member_calls (reads_field (cache_field a)) i init a pre (u,v) first site fs out back sigma own h K 136
      (division_args p key) k Run Call eq_refl _ Found Text Cache).
    intros tail Eq. discriminate. }
  pose proof Text as ActualAt. rewrite Located in Text.
  destruct (space (fst u)) as [D m] eqn:Heap.
  destruct (local_store site) as [A0 n] eqn:Local.
  destruct (divisions_picks i A0 n D m (calls (fst u)) (claims (fst u)) slot tag t dt key M c p g
    Stored Small Depth Rows Valid Good
    (running_below _ _ _ _ _ _ _ _ At) Map Own (turn (actual i)))
    as (marks & ns & res & d & returned & result & t' & dt' & N & g' & f & answer & plan & walk0 &
      Search & Change & _ & _ & _ & _ & _ & _ & _ & NewMap & _ & Continue).
  destruct (Continue sigma k K own h At)
    as (events & tau & body_events & saved & _ & _ & _ & ActualReceipt & Wait & _ & _ & _ & _ & _ & Seen & _ & New).
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Text eq_refl _ _ ActualReceipt eq_refl) as [_ Same].
  injection Same as -> ->.
  destruct (to_next_call _ _ _ Wait mid rest z dest Tail ltac:(rewrite Back;eexists;reflexivity) End)
    as (last & suffix & More & Ticks & Rest & _).
  destruct (counted_gap _ _ _ Wait _ _ _ _ Back Ticks) as [number Here].
  set (suffix0 := List.repeat Tick (f - next (client returned))).
  assert (SaveHere : fst (fst mid) = save (fst u) (stored_at p slot returned)) by exact Saved.
  assert (NextAt : on_client mid (response_point (actual i) tau own
    (NativeUnrTableCallbacks.at_clock saved (next (client returned))) k K answer (f - next (client returned)))).
  { rewrite Back. eexists. reflexivity. }
  assert (GetN : fetch N p = Some (map_value T_divisions (rows t'))) by
    exact (map_fetch _ _ _ _ _ NewMap).
  assert (Guard : division_guard None i init es z a (rows t',keys) (pre ++ fs)).
  { split;[exact ReadsAfter|]. split.
    - refine (field_recorded i init es z Ready Ow Fit Earlier Prior pre u v sigma own h K 136
        (division_args p key) k site fs _ _ mid rest a F_divisions_ T_divisions (rows t')
        ltac:(discriminate) _ Lt ltac:(now rewrite Cut,Parts,app_assoc)
        Run Call eq_refl Found ActualAt Head SaveHere Tail NextAt _).
      + rewrite (active_member_clock _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ _ _ _ Run Lt Call At).
        exact (NativeCxxLogic.fetch_root _ _ _ _ (map_fetch _ _ _ _ _ Map)
          (running_below _ _ _ _ _ _ _ _ At)).
      + rewrite (NativeUnrTableCacheRegions.response_seen _ _ _ _ _ _ _ _ _ _ Seen). exact GetN.
    - refine (carry_variables _ _ _ _ _ _ _ _ Variables _). rewrite length_app.
      refine (member_selected _ _ _ _ pre (u,v) first site fs _ _ sigma own h K 136
        (division_args p key) k Run Call eq_refl _ Found ActualAt _).
      + intros tail Eq. discriminate.
      + intros prefix pt tau0 own0 h0 K0 id args k0 Run0 Short Lower. lia. }
  assert (Reply : posted_answer i init es z a (rows t',keys) tau own k K (State N f) answer).
  { eexists ((pre ++ fs) ++ suffix0),last,suffix,_,_,number.
    split;[refine (guard_reads None _ _ _ _ _ _ _ _ Guard _);
      exact (through_client _ _ _ _ _ _ _ _ (routed_join _ _ _ _ _ Run Head) NextAt Wait)|].
    unfold suffix0. split;[rewrite Cut,Parts,More;now rewrite !app_assoc|].
    split;[exact (routed_join _ _ _ _ _ (routed_join _ _ _ _ _ Run Head) Ticks)|].
    exact (conj Rest (conj Here Seen)). }
  pose proof (walk_marks _ _ _ _ _ _ _ _ _ _ _ walk0) as Marks.
  apply Forall_app in Marks.
  eexists t,g,_,marks,res,d,ns,t',dt',N,g',f,answer,tau,_,_,_,tag.
  split;[exact (map_fetch _ _ _ _ _ Map)|]. split;[exact Search|]. split;[exact (proj1 Marks)|].
  split;[exact Change|]. split;[exact New|]. split;[exact GetN|]. split;[exact Reply|].
  intros err Eq. subst answer.
  assert (Kind : NativeCxxLogic.only_allocation err).
  { destruct res as [[ix [|]]|ex].
    - destruct Change as (_ & _ & _ & Eq & _). discriminate.
    - destruct Change as (_ & _ & Terms).
      destruct (serve (actual i) d 0 [Row (i_key T_divisions) (i_value T_divisions)]) eqn:Cost in Terms.
      + destruct Terms as (_ & Eq & _). injection Eq as <-. exact (serve_kind _ _ _ _ _ Cost).
      + destruct Terms as (_ & Eq & _). discriminate.
    - destruct Change as (_ & _ & _ & Eq & _). injection Eq as <-.
      destruct (NativeUnrTableSearch.refused_walks _ _ _ _ _ Search) as (front & l & v0 & _ & _ & _ & Same & _).
      apply (comparison_storage _ _ _ _ _ _ _ _ _ _ _ walk0 l v0).
      apply in_or_app. left. rewrite Same. apply in_or_app. right. now left. }
  refine (no_thrown_result _ _ _ _ Ready Ow Fit Earlier tau own (fun _ => Return (RVal VUnit)) K
    (State N f) err _ End Kind _).
  apply (guarded_forget None _ _ _ _ a (rows t',keys)).
  refine (advance_posted _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ _ _ (Return (RVal VUnit)) K
    (State N f) (Thrown err) [] _ End Reply _ ltac:(intros;discriminate)).
  apply resting.
Qed.

Lemma first_division_put : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall pre u v e post dest sigma own h k K M c a w s x y keys,
  let p := NativeUnrTableBuilder.divisions_field a in
  let key := quotient_key w s x y in
  let cmd := Invoke 136 (division_args p key) k in
  let first := at_host i sigma own h cmd K in
  es = pre ++ e::post -> runs (initial i init) pre (u,v) ->
  calling v = Some first -> runs (u,v) (e::post) z -> calling (snd z) = Some dest ->
  client_at i first (sigma,Running cmd K (State M c)) ->
  NativeKernelLinearValues.key_fits key -> fetch M p = Some (map_value T_divisions []) ->
  calls_before (reads_field (cache_field a)) i init a (List.length pre) ->
  variable_guard i init es z a keys pre ->
  (exists tau f N g,
    assign true M p (map_value T_divisions [division_row key]) = Some N /\
    NativeCxxValue.copying (quotient_value w s x y) = CopyOk /\
    division_table_at [key] /\
    posted_answer i init es z a ([division_row key],keys) tau own k K (State N f) (Normal (put_answer (stamped (S g) p) 0 true))).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Run Call Path End At Good Empty Cache Variables.
  destruct (division_receipt _ _ _ _ Ready Ow Fit Earlier Prior pre u v e post dest sigma own h k K M c a w s x y keys
    Cut Run Call Path End At Good Cache Variables)
    as (t & g & ks & marks & res & d & ns & t' & dt' & N & g' & f & answer & tau & b & site & saved & tag &
     Get & Search & _ & Change & New & _ & Reply & Success).
  change (fetch M p = Some (map_value T_divisions (rows t))) in Get. rewrite Empty in Get. injection Get as Zero. destruct t as [|l j v0 w0 h0 r];
    [|cbn [rows] in Zero;destruct (rows l);discriminate].
  destruct (fresh_division _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Search Change)
    as [(err & -> & ->)|(-> & Rows & Write)].
  - exfalso. exact (Success err eq_refl).
  - exists tau,f,N,g. split;[exact Write|]. split;[exact (inserted_copy _ _ _ _ _ _ 0 w s x y [] New Rows)|].
    split;[|now rewrite Rows in Reply]. exists (node_store site),(slot site),tag,t'.
    exact (conj (proj1 New) (conj (proj1 (proj2 New)) Rows)).
Qed.

Lemma division_rows_origin : forall i init es z a s key k keys,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  declaration_path i init es z s a -> NativeUnrBufferDefinitions.checking i ->
  let p := NativeUnrTableBuilder.divisions_field a in
  every NativeKernelLinearValues.key_fits keys -> (Z.of_nat (List.length keys) <= 2^62)%Z ->
  fetch (memory s) p = Some (map_value T_divisions (map division_row keys)) -> NativeKernelLinearValues.key_fits key ->
  row_origin i init (List.length es) (fst (fst z)) (Invoke 136 (division_args p key) k) s \/
  (field_write i init (List.length es) z a F_divisions_ /\ targeted i init (List.length es) z a F_divisions_).
Proof.
  intros * Ready Ow Fit Earlier Prior Path Check p Valid Small Get Good.
  assert (Life : NativeUnrTableLastCache.builder_lifetime i init es z s a).
  { apply (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier). split;[exact Path|].
    unfold fetch in Get. change (root p) with a in Get.
    destruct (lookup a (memory s)) as [cell|] eqn:Here;[|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  destruct (proj1 (builder_rows NativeUnrTableCacheTag.launched_cache i init Ready Ow Fit
    es z s a F_divisions_ Earlier Prior Life (or_introl eq_refl)))
    as [([kt vt ord] & rows & Origin)|Bad].
  2: { right. split;[exact Bad|]. exact (changed_field _ _ _ _ _ _ _ Ready Check Ow Fit Earlier Life
       Bad F_divisions_ _ Get). }
  assert (History : indexed_history i init (List.length es) (fst (fst z)) s p (Instance kt vt ord) rows \/
    typed_history i init (List.length es) (fst (fst z)) s p (Instance kt vt ord) rows)
    by (destruct Origin as [Index|[_ Typed]];[now left|now right]).
  assert (Match : fetch (memory s) p = Some (map_value (Instance kt vt ord) rows))
    by (destruct History as [H|H];exact (proj1 H)).
  rewrite Get in Match. unfold map_value,T_divisions in Match. cbn [i_order i_key i_value] in Match.
  injection Match as <- <- <- <-.
  left. left. left.
  refine (use_typed_rows NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior
    _ _ p T_divisions (map division_row keys) _ History _).
  left. split;[reflexivity|]. split;[apply NativeUnrTableBuilder.divisions_owner|].
  split;[now rewrite length_map|]. exists keys,key,k. exact (conj eq_refl (conj eq_refl (conj Valid Good))).
Qed.

Lemma division_origin : forall i init es z a s key k,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  declaration_path i init es z s a -> NativeUnrBufferDefinitions.checking i ->
  let p := NativeUnrTableBuilder.divisions_field a in
  fetch (memory s) p = Some (map_value T_divisions []) -> NativeKernelLinearValues.key_fits key ->
  row_origin i init (List.length es) (fst (fst z)) (Invoke 136 (division_args p key) k) s \/
  (field_write i init (List.length es) z a F_divisions_ /\ targeted i init (List.length es) z a F_divisions_).
Proof.
  intros * Ready Ow Fit Earlier Prior Path Check p Get Good.
  exact (division_rows_origin i init es z a s key k [] Ready Ow Fit Earlier Prior Path Check I ltac:(cbn;lia) Get Good).
Qed.

Definition division_at_request i init (es : list event) z a cmd :=
  field_write i init (List.length es) z a F_divisions_ /\
  targeted i init (List.length es) z a F_divisions_ /\
  exists key k, cmd = Invoke 136 (division_args (NativeUnrTableBuilder.divisions_field a) key) k /\
    NativeKernelLinearValues.key_fits key.

Lemma division_endpoint : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own k K M c w s x y keys data out h,
  let p := NativeUnrTableBuilder.divisions_field a in
  let key := quotient_key w s x y in
  let cmd := Invoke 136 (division_args p key) k in
  NativeKernelLinearValues.key_fits key -> every NativeKernelLinearValues.key_fits keys ->
  (Z.of_nat (List.length keys) <= 2^62)%Z -> fetch M p = Some (map_value T_divisions (map division_row keys)) ->
  runs (data,(A.outside false out (at_host i tau own h cmd K),0)) [] z ->
  client_at i (at_host i tau own h cmd K) (tau,Running cmd K (State M c)) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/ division_at_request i init es z a op.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Good Valid Small Empty Tail At.
  assert (Match : (data,(A.outside false out (at_host i tau own h cmd K),0)) = z)
    by (inversion Tail;reflexivity).
  rewrite <- Match in End.
  change ((if at_table (at_host i tau own h cmd K) then Some (at_host i tau own h cmd K) else None)
    = Some (at_host i rho held mem op J)) in End.
  destruct (at_table _) eqn:Table;[|discriminate].
  injection End as Eq1 Eq2 Eq3 Eq4 Eq5. subst rho op J held mem.
  assert (View : B.observes i (at_host i tau own h cmd K) (tau,Running cmd K (State M c)))
    by exact (conj eq_refl (conj Ow (conj Fit (conj (proj1 At) (proj1 (proj2 At)))))).
  pose proof (NativeUnrTableChecking.calls_on_checks _ _ _ View Table) as Check.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as Source.
  destruct (division_rows_origin i init es z a (src own h) key k keys Ready Ow Fit Earlier Prior Path Check Valid Small
    ltac:(rewrite Source;exact Empty) Good) as [Done|[Bad Write]];[now left|right].
  split;[exact Bad|]. split;[exact Write|]. exists key,k. exact (conj eq_refl Good).
Qed.

Lemma division_insertion : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own k K M c w s x y keys,
  let p := NativeUnrTableBuilder.divisions_field a in
  let key := quotient_key w s x y in
  let cmd := Invoke 136 (division_args p key) k in
  NativeKernelLinearValues.key_fits key -> fetch M p = Some (map_value T_divisions []) ->
  (forall pre, clear_fields i init a pre -> variable_guard i init es z a keys pre) ->
  clear_result i init es z a tau own (fun _ => cmd) K (State M c) (Normal (RVal VUnit)) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (exists picks f N g,
    assign true M p (map_value T_divisions [division_row key]) = Some N /\
    NativeCxxValue.copying (quotient_value w s x y) = CopyOk /\
    division_table_at [key] /\
    posted_answer i init es z a ([division_row key],keys) picks own k K (State N f) (Normal (put_answer (stamped (S g) p) 0 true))).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Good Empty Variables
    (pre & Clear & [data point] & post & out & h & Cut & Beg & Tail & Here & At).
  cbn [snd] in Here. subst point.
  destruct post as [|e post].
  2: { right. exact (first_division_put _ _ _ _ Ready Ow Fit Earlier Prior pre data _
         e post _ tau own h k K M c a w s x y keys Cut Beg eq_refl Tail End At Good Empty
         (proj1 Clear F_values_ ltac:(discriminate) ltac:(discriminate)) (Variables pre Clear)). }
  rewrite app_nil_r in Cut. subst pre.
  assert (Same : (data,(A.outside false out (at_host i tau own h cmd K),0)) = z)
    by (inversion Tail;reflexivity).
  rewrite <- Same in End.
  change (Some (at_host i tau own h cmd K) = Some (at_host i rho held mem op J)) in End.
  injection End as E1 E2 E3 E4 E5. subst rho op J held mem.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as Source.
  assert (Get : fetch (memory (src own h)) p = Some (map_value T_divisions [])) by now rewrite Source.
  assert (Live : In a (map fst (memory (src own h)))).
  { unfold fetch in Get. change (root p) with a in Get.
    destruct (lookup a (memory (src own h))) as [cell|] eqn:Here;[|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  pose proof (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier (conj Path Live)) as Life.
  pose proof (proj2 (builder_rows NativeUnrTableCacheTag.launched_cache i init Ready Ow Fit
    es z (src own h) a F_divisions_ Earlier Prior Life (or_introl eq_refl))
    (fun R v back => no_field_receipt i init _ Ready Ow Fit Earlier Prior a F_divisions_ R v back
      (proj1 Clear F_divisions_ ltac:(discriminate) ltac:(discriminate))) T_divisions Get) as Known.
  left. do 4 right. left. exists p,T_divisions,[]. split.
  - exact (conj Get (or_introl (conj eq_refl (or_introl Known)))).
  - left. split;[reflexivity|]. split;[apply NativeUnrTableBuilder.divisions_owner|].
    split;[cbn;lia|]. exists [],key,k. exact (conj eq_refl (conj eq_refl (conj I Good))).
Qed.

Lemma present_division : forall E ks key p M g marks res d ns t t' N g' b f r,
  rows t = [division_row key] ->
  search_result ks (eq (Some (Keys.enc_key key))) t marks res -> Forall typed_mark marks ->
  division_change E t (division_row key) p M g res d ns t' N g' b f r ->
  N = M /\ ((exists err, r = Thrown err) \/ exists ix, r = Normal (put_answer (stamped g p) ix false)).
Proof.
  intros E ks key p M g marks [[j [|]]|e] d ns t t' N g' b f r Rows Search Marks Change.
  - destruct Change as (_ & _ & _ & -> & _ & -> & _). split;[reflexivity|]. right. now exists j.
  - exfalso. refine (typed_position _ _ _ _ _ None Search Marks _ _).
    + rewrite Rows. constructor;constructor.
    + rewrite Rows. left. destruct key as [[w s] t0]. reflexivity.
  - destruct Change as (_ & _ & _ & -> & _ & -> & _). split;[reflexivity|]. left. now exists e.
Qed.

Lemma division_hit_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own k K M c w s x y keys,
  let p := NativeUnrTableBuilder.divisions_field a in
  let key := quotient_key w s x y in
  let cmd := Invoke 136 (division_args p key) k in
  NativeKernelLinearValues.key_fits key -> fetch M p = Some (map_value T_divisions [division_row key]) ->
  guarded_result None i init es z a ([division_row key],keys) tau own (fun _ => cmd) K (State M c) (Normal (RVal VUnit)) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (exists picks f g ix, posted_answer i init es z a ([division_row key],keys) picks own k K (State M f)
    (Normal (put_answer (stamped g p) ix false))).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Good Single
    (pre & Guard & [data point] & post & out & h & Cut & Beg & Tail & Here & At).
  cbn [snd] in Here. subst point.
  destruct post as [|e post].
  { rewrite app_nil_r in Cut. subst pre.
    assert (Same : (data,(A.outside false out (at_host i tau own h cmd K),0)) = z)
      by (inversion Tail;reflexivity).
    rewrite <- Same in End.
    change (Some (at_host i tau own h cmd K) = Some (at_host i rho held mem op J)) in End.
    injection End as E1 E2 E3 E4 E5. subst rho op J held mem.
    pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as Source.
    assert (Get : fetch (memory (src own h)) p = Some (map_value T_divisions [division_row key]))
      by now rewrite Source.
    assert (Live : In a (map fst (memory (src own h)))).
    { unfold fetch in Get. change (root p) with a in Get.
      destruct (lookup a (memory (src own h))) as [cell|] eqn:Here;[|discriminate].
      exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
    pose proof (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier (conj Path Live)) as Life.
    left. do 4 right. left. exists p,T_divisions,[division_row key]. split.
    - exact (proj1 (proj2 Guard) _ Life ltac:(intros prefix pt tau0 own0 h0 K0 id args k0 Run0 Short Lower;lia) Get).
    - left. split;[reflexivity|]. split;[apply NativeUnrTableBuilder.divisions_owner|].
      split;[cbn;lia|]. exists [key],key,k. exact (conj eq_refl (conj eq_refl (conj (conj Good I) Good))). }
  right.
  destruct (division_receipt _ _ _ _ Ready Ow Fit Earlier Prior pre data _ e post _ tau own h k K M c a w s x y keys
    Cut Beg eq_refl Tail End At Good (proj1 Guard) (proj2 (proj2 Guard)))
    as (t & g & ks & marks & res & d & ns & t' & dt' & N & g' & f & answer & picks & b & site & saved & tag &
     Get & Search & Marks & Change & _ & GetN & Reply & Success).
  fold p in Get,GetN. rewrite Single in Get. injection Get as Rows.
  destruct (present_division _ _ key _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Rows) Search Marks Change)
    as [-> [(err & ->)|(ix & ->)]].
  - exfalso. exact (Success err eq_refl).
  - rewrite Single in GetN. injection GetN as Rows'. rewrite <- Rows' in Reply.
    now exists picks,f,g,ix.
Qed.

Lemma repeat_guard_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall anchor tau own p k K M n w s x y ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G (S r) St -> a < n ->
  (forall j bits code, k (accepted VUnit) <> NativeUnrLibrary.turn_number (S j) bits (fun _ => code)) ->
  division_guard None i init es z a ([division_row (quotient_key w s x y)],Linear.svarmap St) anchor /\
  division_request_for [quotient_key w s x y] anchor i init es z tau own a p k K M n w s x y ds limits G r St ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  exists picks f, guarded_result None i init es z a ([division_row (quotient_key w s x y)],Linear.svarmap St) picks own k K (State M f) (Normal (accepted VUnit)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Model Early Plain
    (Guard & N & yes & no & rest & Decl & Put & Built & One & Two & Valid & Single & Past).
  destruct (recursive_site _ _ _ Decl) as (-> & -> & tail & ->).
  set (st := frame_at a N n true) in *.
  set (j := next st).
  set (H := quotient_in (memory st) j w s x y).
  set (F := Automatic (quotient_cell j) :: division_stack n k K).
  set (guard := guard_branch (SBlock (SReturnList [])) SSkip (SSeq variable_declaration tail)).
  set (next_guard := guard_tail a p (at_cell (S n)) (RClass 9%positive) guard (exit_scope n) j).
  destruct (division_hit_in_run _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    tau own (division_cont next_guard) F H (S (key_clock j)) w s x y (Linear.svarmap St) Valid Single (guarded_read None _ _ _ _ _ _ _ _ _ _ _ _ _ Guard Past))
    as [Done|(picks & f & g & ix & Reply)].
  - now left.
  - right. exists picks,f.
    change (guarded_result None i init es z a ([division_row (quotient_key w s x y)],Linear.svarmap St) picks own (fun _ => k (accepted VUnit)) K (State M f) (Normal (accepted VUnit))).
    refine (advance_posted _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ _ _ (k (accepted VUnit)) K (State M f)
      (Normal (accepted VUnit)) [] _ End Reply _ Plain).
    exact (passed_guard (actual i) a N n M r f p tail k K (quotient_value w s x y) Early
      (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Put)) (undo_level _ _ _ _ _ _ _ _ Model Put)).
Qed.

Definition division_operand i init es z own a p k K M n w s x y ds limits G r St :=
  exists N L tail picks f,
    let st := frame_at a N n true in
    let j := next st in let q := at_cell (quotient_cell j) in
    let F := Automatic (quotient_cell j) :: division_stack n k K in
    let ret := quotient_continuation a p (at_cell (S n)) (RClass 9%positive) q tail (exit_scope n) in
    let cmd := Invoke 443 (prepared_args a p w s x y) ret in
    kernel_function 449 = Some (division_method (guard_stmt (SBlock (SReturnList []))
      SSkip (SSeq variable_declaration tail))) /\
    took_level a M (S r) N /\
    assign true (quotient_in (memory st) j w s x y) (NativeUnrTableBuilder.divisions_field a)
      (map_value T_divisions [division_row (quotient_key w s x y)]) = Some L /\
    NativeUnrTablePathGuard.division_model ds limits G St a w s x y r L /\
    fetch L q = Some (quotient_value w s x y) /\
    guarded_result None i init es z a ([division_row (quotient_key w s x y)],Linear.svarmap St) picks own (fun _ => cmd) F (State L (recursive_clock (actual i) f w s x y))
      (recursive_exit (actual i) f w s x y) /\ recursive_exit (actual i) f w s x y = Normal (RVal VUnit).

Lemma division_operand_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall anchor tau own p k K M n w s x y ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G (S r) St -> a < n -> clear_fields i init a anchor ->
  (forall pre, clear_fields i init a pre -> variable_guard i init es z a (Linear.svarmap St) pre) ->
  division_request anchor i init es z tau own a p k K M n w s x y ds limits G r St ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  division_operand i init es z own a p k K M n w s x y ds limits G r St /\
  division_table_at [quotient_key w s x y].
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Model Early Clear Variables
    (N & yes & no & rest & Decl & Put & Built & One & Two & Valid & Empty & Past).
  destruct (recursive_site _ _ _ Decl) as (-> & -> & tail & ->).
  set (st := frame_at a N n true) in *.
  set (j := next st).
  set (H := quotient_in (memory st) j w s x y).
  set (q := at_cell (quotient_cell j)).
  set (F := Automatic (quotient_cell j) :: division_stack n k K).
  set (guard := guard_branch (SBlock (SReturnList [])) SSkip (SSeq variable_declaration tail)).
  set (next_guard := guard_tail a p (at_cell (S n)) (RClass 9%positive) guard (exit_scope n) j).
  destruct (division_insertion _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    tau own (division_cont next_guard) F H (S (key_clock j)) w s x y (Linear.svarmap St) Valid Empty Variables (read_clear _ _ _ _ _ _ _ _ _ _ _ _ Clear Past))
    as [Done|(picks & f & L & g & Write & Copy & Witness & Reply)].
  - now left.
  - right. split;[|exact Witness].
    assert (Low : a < quotient_cell j) by
      (change (a < quotient_cell (S (S n)));unfold quotient_cell,arg_cell;lia).
    assert (Current : NativeKernelLinear.builder_at H a ds limits G r St).
    { exact (NativeUnrTablePathGuard.builder_above _ _ _ _ _ _ _ _ _ Built Low). }
    assert (New : NativeUnrTablePathGuard.division_model ds limits G St a w s x y r L).
    { refine (NativeUnrTablePathGuard.division_at_rank H L a ds limits G r St Leaf w s x y
        (Auto (at_cell 0)) [] 0 Current Empty Valid _ _ Write);constructor. }
    assert (Get : fetch L q = Some (quotient_value w s x y)).
    { unfold fetch. rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ (root q) Write).
      - exact (NativeCxxLogic.fetch_here _ _ _ [] _).
      - change (quotient_cell j <> a). lia. }
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ (proj2 New)) as (fields & Obj).
    exists N,L,tail,picks,f.
    split;[exact Decl|]. split;[exact Put|]. split;[exact Write|]. split;[exact New|]. split;[exact Get|].
    enough (Paid : guarded_result None i init es z a ([division_row (quotient_key w s x y)],Linear.svarmap St) picks own
      (fun _ => Invoke 443 (prepared_args a p w s x y)
        (quotient_continuation a p (at_cell (S n)) (RClass 9%positive) q tail (exit_scope n))) F
      (State L (recursive_clock (actual i) f w s x y)) (recursive_exit (actual i) f w s x y)).
    { split;[exact Paid|]. apply (guarded_forget None) in Paid. unfold recursive_exit in Paid |- *.
      destruct (serve (actual i) (S f) 0 (quotient_copy w s x y)) eqn:CopyAt.
      - exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End
          (serve_kind _ _ _ _ _ CopyAt) Paid).
      - destruct (serve (actual i) (S (S f)) 0 (vector_payment w s x y)) eqn:Make;[|reflexivity].
        exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End
          (serve_kind _ _ _ _ _ Make) Paid). }
    refine (advance_posted _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ _ _
      (Invoke 443 (prepared_args a p w s x y)
        (quotient_continuation a p (at_cell (S n)) (RClass 9%positive) q tail (exit_scope n))) F _ _
      (recursive_cost (actual i) f w s x y) _ End Reply _ ltac:(intros;discriminate)).
    exact (recurse_exact (actual i) a p (at_cell (S n)) (RClass 9%positive) q tail (exit_scope n)
      L f F w s x y fields Get Obj Copy).
Qed.

From CppL Require NativeUnrTableVariableLayout.

Lemma failed_after_insert : forall i init es z a own k K r base ty w s parts q n f idx b sf x y t cell R d ptr nested V dest,
  let M := (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: memory (frame_at a R n true) in
  let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  let next := definition_resume nested a ty q Return n f idx b sf d in
  owed i -> fit (environment i) -> calling (snd z) = Some dest ->
  a < n -> n < f -> f < idx -> idx < b -> b < sf -> a < d ->
  factor_caller a base k K ty w s parts -> NativeKernelLinearMembers.moved a base R ->
  NativeKernelLinearMembers.moved a ((d,ptr) :: M) V -> NativeKernelLinear.level_at V a r ->
  failed_definition i init es z own next (Automatic d :: F) V ->
  exists picks c answer, failed_as factor_error NativeCxxLogic.only_allocation answer /\
    index_result i init es z a picks own k K r base ty w s parts n c answer.
Proof.
  intros * Ow Fit End Low Fresh First Second Last Early Caller Moved [cl ->] Level Failure.
  unfold M,frame_at in Level,Failure. cbn [born memory NativeCxxValue.next] in Level,Failure.
  rewrite !NativeCxxHeapLogic.update_cons_ne in Level,Failure by lia.
  unfold NativeKernelLinear.level_at,fetch in Level.
  cbn [root] in Level.
  rewrite !NativeCxxHeapLogic.lookup_cons_ne in Level by lia.
  exact (failed_index i init es z a own k K r base ty w s parts q n f idx b sf x y t cell (update a cl R)
    d ptr nested _ Ow Fit End Low Caller (NativeKernelLinearMembers.moved_step _ _ _ _ Moved) Level Failure).
Qed.

Lemma restored_level : forall M a r,
  NativeKernelLinear.level_at M a r -> (Z.of_nat (S r) < 4294967296)%Z ->
  exists V, assign false M (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some V /\
    NativeKernelLinearMembers.moved a M V /\ NativeKernelLinear.level_at V a (S r).
Proof.
  intros * Current Small.
  destruct (level_raise _ _ _ Current) as (V & Up).
  exists V. split;[exact Up|]. rewrite (fuel_restored _ Small) in Up.
  exact (NativeKernelLinearMembers.level_assigned _ _ _ _ Up).
Qed.

From CppL Require Import NativeUnrTableBuildLimitRun NativeUnrTableVariableFailure
  NativeUnrTableBuildLimitText NativeUnrTableBuildWrapBound NativeUnrTableBuildFactorResult.
From CppL Require NativeUnrTablePathRemainderText.

Lemma rejected_type_result : forall E d err,
  NativeKernelInterface.core_error err ->
  failed_as rejected NativeCxxLogic.only_allocation (rejected_type E d err).
Proof.
  intros * Error. unfold rejected_type. destruct (owns_storage err);[destruct (serve _ _ _ _) as [e|] eqn:Cost|].
  - right. exists e. exact (conj eq_refl (serve_kind _ _ _ _ _ Cost)).
  - left. exists err. now split.
  - left. exists err. now split.
Qed.

Lemma finish_insert_after : forall (allow : exception_kind -> Prop) i init es z tau own a k K M n r N q v value L W f result dest,
  calling (snd z) = Some dest -> a < n -> a < q -> (Z.of_nat (S r) < 4294967296)%Z ->
  took_level a M (S r) N ->
  assign true ((q,Cell 0 v) :: memory (frame_at a N n true))
    (NativeUnrTableBuilder.divisions_field a) value = Some L ->
  NativeKernelLinearMembers.moved a L W -> NativeKernelLinear.level_at W a r ->
  failed_as rejected allow result ->
  past_result i init es z tau own (NativeUnrTablePathRemainderText.finish_quotient n)
    (Automatic q :: division_stack n k K) (State W f) result ->
  exists V, NativeKernelLinearMembers.moved a M V /\ NativeKernelLinear.level_at V a (S r) /\
    failed_definition_for allow i init es z own k K V.
Proof.
  intros * End Early Later Small Put Write [new ->] Level Kind Past.
  destruct (NativeUnrTableVariableLayout.assignment_root _ _ _ _ _ Write) as [cl Same].
  change (root (NativeUnrTableBuilder.divisions_field a)) with a in Same.
  rewrite Same,NativeCxxHeapLogic.update_update in Level,Past.
  unfold frame_at in Level,Past. cbn [born memory next] in Level,Past.
  rewrite !NativeCxxHeapLogic.update_cons_ne in Level,Past by lia.
  unfold NativeKernelLinear.level_at,fetch in Level. cbn [root] in Level.
  rewrite !NativeCxxHeapLogic.lookup_cons_ne in Level by lia.
  destruct (restored_level (update a new N) a r Level Small) as (V & Up & [cell Saved] & Restored).
  exists V. split.
  - rewrite Saved. apply NativeKernelLinearMembers.moved_step.
    apply NativeKernelLinearMembers.moved_step. exact (proj1 (NativeKernelLinearMembers.level_assigned _ _ _ _ Put)).
  - split;[exact Restored|]. exists tau,f,result.
    split;[exact Kind|].
    refine (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End Past _).
    exact (NativeUnrTablePathRemainderText.finish_division_at _ a _ n q (Cell 0 v) r f k K result V
      Early Level Up).
Qed.

Lemma release_insert_after : forall (allow : exception_kind -> Prop) i init es z tau own a k K M n r N q v value L W f e dest,
  calling (snd z) = Some dest -> a < n -> a < q -> (Z.of_nat (S r) < 4294967296)%Z ->
  took_level a M (S r) N ->
  assign true ((q,Cell 0 v) :: memory (frame_at a N n true))
    (NativeUnrTableBuilder.divisions_field a) value = Some L ->
  NativeKernelLinearMembers.moved a L W -> NativeKernelLinear.level_at W a r ->
  allow e ->
  past_result i init es z tau own (fun _ => Return (RVal VUnit)) (Automatic q :: division_stack n k K)
    (State W f) (Thrown e) ->
  exists V, NativeKernelLinearMembers.moved a M V /\ NativeKernelLinear.level_at V a (S r) /\
    failed_definition_for allow i init es z own k K V.
Proof.
  intros * End Early Later Small Put Write Move Level Allocated Past.
  refine (finish_insert_after allow i init es z tau own a k K M n r N q v value L W f (Thrown e) dest
    End Early Later Small Put Write Move Level (or_intror (ex_intro _ e (conj eq_refl Allocated))) _).
  destruct Past as (pre & x & post & out & live & Steps). now exists pre,x,post,out,live.
Qed.

Lemma release_insert : forall (allow : exception_kind -> Prop) i init es z tau own a k K M n r N q v value L f e dest,
  calling (snd z) = Some dest -> a < n -> a < q -> (Z.of_nat (S r) < 4294967296)%Z ->
  took_level a M (S r) N ->
  assign true ((q,Cell 0 v) :: memory (frame_at a N n true))
    (NativeUnrTableBuilder.divisions_field a) value = Some L ->
  allow e ->
  past_result i init es z tau own (fun _ => Return (RVal VUnit)) (Automatic q :: division_stack n k K)
    (State L f) (Thrown e) ->
  exists V, NativeKernelLinearMembers.moved a M V /\ NativeKernelLinear.level_at V a (S r) /\
    failed_definition_for allow i init es z own k K V.
Proof.
  intros * End Early Later Small Put Write Allocated Past.
  destruct (inserted_frame a N n r q v value L Early ltac:(lia)
    (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Put)) Write) as (H & Layout & Current).
  assert (Read : NativeKernelLinear.level_at L a r).
  { unfold NativeKernelLinear.level_at. rewrite Layout. cbn [frame_at born memory next].
    rewrite !NativeCxxLogic.fetch_there by (cbn [root];lia). exact Current. }
  destruct (NativeUnrTableVariableLayout.assignment_root _ _ _ _ _ Write) as [cl Same].
  refine (release_insert_after allow i init es z tau own a k K M n r N q v value L L f e dest
    End Early Later Small Put Write _ Read Allocated Past).
  exists cl. change (root (NativeUnrTableBuilder.divisions_field a)) with a in Same.
  rewrite Same,NativeCxxHeapLogic.update_update. reflexivity.
Qed.

Definition rendering_quotient i init es z own a p k K M n w s x y ds limits G r St :=
  exists N L tail picks f rest D ret,
    let j := next (frame_at a N n true) in
    let q := at_cell (quotient_cell j) in
    let F := Automatic (quotient_cell j) :: division_stack n k K in
    let back := quotient_continuation a p (at_cell (S n)) (RClass 9%positive) q tail (exit_scope n) in
    let stack := short_stack (S (S f)) (singleton_stack f back F) in
    let frame := frame_at a D (S (S f)) true in
    let V := Linear.with_div St w s (quotient w s x y) in
    let t := NativeCxxValue.member p F_type in
    kernel_function 449 = Some (division_method (guard_stmt (SBlock (SReturnList []))
      SSkip (SSeq variable_declaration tail))) /\
    took_level a M (S (S r)) N /\
    assign true (quotient_in (memory (frame_at a N n true)) j w s x y) (NativeUnrTableBuilder.divisions_field a)
      (map_value T_divisions [division_row (quotient_key w s x y)]) = Some L /\
    NativeUnrTablePathGuard.division_model ds limits G St a w s x y (S r) L /\
    fetch L q = Some (quotient_value w s x y) /\
    n < f /\ a < f /\ NativeUnrBufferHost.whole own (at_cell (S f)) = false /\
    kernel_function 443 = Some (variable_method rest) /\
    key_code a p (S f) (S (S f)) rest = render_call t (S f) ret /\
    took_level a (singleton_heap L f w s x y) (S r) D /\
    NativeKernelLinear.builder_at (memory frame) a ds limits G r V /\
    fetch (memory frame) t = Some (type_value w s) /\
    fetch (memory frame) (at_cell (S f)) = Some (singleton w s x y) /\
    guarded_result None i init es z a (map division_row (Linear.sdivs V),Linear.svarmap V) picks own (fun _ => render_call t (S f) ret) stack frame (Normal (RVal VUnit)).

Lemma division_cell_kept : forall M N a n r L q w s x y value,
  let j := next (frame_at a N n true) in
  q <> a -> q < n -> took_level a M (S r) N ->
  assign true (quotient_in (memory (frame_at a N n true)) j w s x y)
    (NativeUnrTableBuilder.divisions_field a) value = Some L ->
  lookup q L = lookup q M.
Proof.
  intros * Away Before Put Write.
  assert (Fresh : n < quotient_cell j) by
    (change (n < quotient_cell (S (S n)));unfold quotient_cell,arg_cell;lia).
  rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ q Write Away).
  unfold quotient_in,frame_at. cbn [born memory next].
  rewrite NativeCxxHeapLogic.lookup_cons_ne by exact (Nat.lt_neq _ _ (Nat.lt_trans _ _ _ Before Fresh)).
  rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
  exact (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ q Put Away).
Qed.

Lemma division_argument_kept : forall M N a n r L p v w s x y value,
  let j := next (frame_at a N n true) in
  root p <> a -> root p < n -> fetch M p = Some v ->
  took_level a M (S r) N ->
  assign true (quotient_in (memory (frame_at a N n true)) j w s x y)
    (NativeUnrTableBuilder.divisions_field a) value = Some L ->
  fetch L p = Some v.
Proof.
  intros * Away Before Prim Put Write.
  unfold fetch. rewrite (division_cell_kept _ _ _ _ _ _ _ _ _ _ _ _ Away Before Put Write). exact Prim.
Qed.

From CppL Require NativeUnrTableBuildVector.

Local Abbreviation factor_cell M n u := ((S n,Cell 0 (single_factor u)) :: M).

(* Each variable call materializes its own temporary, even if the
   corresponding key is already in the table. *)
Lemma render_temporary : forall i init es z picks own a p back F L h w s u ds limits G r St v dest,
  let t := NativeCxxValue.member p F_type in
  let cmd := Invoke 443 [RLoc (at_cell a); RLoc t; RVal (single_factor u)] back in
  let start := S (S h) in let B := singleton_stack h back F in
  calling (snd z) = Some dest -> a < h -> root p <> a ->
  NativeKernelLinear.builder_at L a ds limits G (S r) St ->
  fetch L t = Some (type_value w s) ->
  guarded_result None i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) picks own (fun _ => cmd) F (State L (S h)) (Normal v) ->
  exists rest D ret,
    let frame := frame_at a D start true in
    NativeUnrBufferHost.whole own (at_cell (S h)) = false /\
    kernel_function 443 = Some (variable_method rest) /\
    key_code a p (S h) start rest = render_call t (S h) ret /\
    took_level a (factor_cell L h u) (S r) D /\
    NativeKernelLinear.builder_at (memory frame) a ds limits G r St /\
    fetch (memory frame) t = Some (type_value w s) /\
    fetch (memory frame) (at_cell (S h)) = Some (single_factor u) /\
    guarded_result None i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) picks own (fun _ => render_call t (S h) ret)
      (short_stack start B) frame (Normal (RVal VUnit)).
Proof.
  intros * End Low Away Base Ty Past.
  set (V := factor_cell L h u).
  destruct variable_method_site as (rest & Site).
  assert (Below : NativeCxxLogic.below (S h) L).
  { destruct Past as (pre & _ & z0 & post & out & held & _ & _ & _ & _ & At).
    exact (running_below _ _ _ _ _ _ _ _ At). }
  assert (Clean : NativeUnrBufferHost.whole own (at_cell (S h)) = false).
  { destruct Past as (pre & _ & z0 & post & out & held & _ & _ & _ & _ & At).
    pose proof (projected_view i picks (fun _ => cmd) F own held L (S h) (Normal v) At) as View.
    assert (Tidy : NativeUnrBufferHost.tidy (actual i) own held)
      by (destruct At as ([_ Reader] & _);inversion Reader;assumption).
    unfold NativeUnrBufferHost.whole. cbn [root at_cell NativeCxxValue.path].
    destruct (own (S h)) eqn:Owned;[|reflexivity].
    pose proof (proj2 Tidy _ Owned) as Old.
    change (S h < next (src own held)) in Old.
    rewrite View in Old. cbn [next] in Old. lia. }
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Below) as Early.
  assert (Start : guarded_result None i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) picks own (fun _ => body_at_cell a p (S h) rest) B
    (State V start) (Normal (RVal VUnit))).
  { refine (guarded_advance None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End Past _).
    eapply pass_invoke;[reflexivity|].
    exact (passage_stack _ _ _ _ back F
      (NativeUnrTableBuildVector.vector_entry (actual i) a p u w s L h rest Site Ty)). }
  pose proof (NativeUnrTablePathGuard.builder_above _ _ _ _ _ _ _ (S h) (Cell 0 (single_factor u))
    Base ltac:(lia)) as Extended.
  destruct (nested_debit _ _ _ _ _ _ _ Extended) as (Read & Small & D & Take).
  destruct (variable_scope a V start (S r) D p (S h) rest B ltac:(unfold start;lia) Small Read Take)
    as (c & Pair & ->).
  destruct (begin_key a p (S h) start rest) as [ret Call].
  exists rest,D,ret. split;[exact Clean|]. split;[exact Site|]. split;[exact Call|]. split;[exact Take|].
  split;[exact (NativeUnrTablePathGuard.builder_scope _ _ _ _ _ _ _ start _ Extended ltac:(unfold start;lia) Take)|].
  assert (Keep : forall loc value, root loc <> a -> root loc < start -> fetch V loc = Some value ->
      fetch (memory (frame_at a D start true)) loc = Some value).
  { intros * Other Time Got. cbn [frame_at born memory next]. rewrite NativeCxxLogic.fetch_there by lia.
    unfold fetch. rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Take Other). exact Got. }
  split;[refine (Keep t _ Away ltac:(unfold start;lia) _)|].
  { unfold V. rewrite NativeCxxLogic.fetch_there by lia. exact Ty. }
  split;[refine (Keep (at_cell (S h)) _ ltac:(change (S h <> a);lia) (le_n _) _)|].
  { exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  rewrite Call in Pair.
  exact (guarded_pair None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Start Pair).
Qed.

Lemma quotient_render_in_run : forall i init es z own a p k K M n w s x y ds limits G r St dest op,
  calling (snd z) = Some dest -> a < n -> root p <> a -> root p < n ->
  NativeKernelLinear.builder_at M a ds limits G (S (S r)) St ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  Linear.sdivs St = [] ->
  division_operand i init es z own a p k K M n w s x y ds limits G (S r) St ->
  rendering_quotient i init es z own a p k K M n w s x y ds limits G r St.
Proof.
  intros * End Low Away Before Model Prim Empty (N & L & tail & picks & f & Decl & Put & Write & New & Get & Past & Granted).
  set (j := next (frame_at a N n true)) in *.
  set (q := at_cell (quotient_cell j)) in *.
  set (F := Automatic (quotient_cell j) :: division_stack n k K) in *.
  set (back := quotient_continuation a p (at_cell (S n)) (RClass 9%positive) q tail (exit_scope n)) in *.
  set (cmd := Invoke 443 (prepared_args a p w s x y) back) in *.
  set (t := NativeCxxValue.member p F_type).
  assert (Fresh : n < quotient_cell j) by
    (change (n < quotient_cell (S (S n)));unfold quotient_cell,arg_cell;lia).
  rewrite Granted in Past.
  assert (Clock : exists h, recursive_clock (actual i) f w s x y = S h).
  { unfold recursive_clock. destruct (serve _ _ _ _);eexists;reflexivity. }
  destruct Clock as (h & Clock). rewrite Clock in Past.
  assert (Ty : fetch L t = Some (type_value w s)).
  { refine (NativeCxxLogic.fetch_member L p F_type (NativeKernelLinear.enc_prim op w s [x;y]) _ _ eq_refl).
    exact (division_argument_kept _ _ _ _ _ _ _ _ _ _ _ _ _ Away Before Prim Put Write). }
  assert (Below : NativeCxxLogic.below (S h) L).
  { destruct Past as (pre & _ & z0 & post & out & held & _ & _ & _ & _ & At).
    exact (running_below _ _ _ _ _ _ _ _ At). }
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Get Below) as Earlier.
  change (quotient_cell j < S h) in Earlier.
  assert (Rows : map division_row (Linear.sdivs (Linear.with_div St w s (quotient w s x y))) =
      [division_row (quotient_key w s x y)]) by (cbn [Linear.with_div Linear.sdivs];now rewrite Empty).
  rewrite <- Rows in Past.
  destruct (render_temporary i init es z picks own a p back F L h w s (quotient w s x y)
    ds limits G r _ (RVal VUnit) _ End ltac:(lia) Away (proj2 New) Ty Past) as (rest & D & ret & Render).
  exists N,L,tail,picks,h,rest,D,ret.
  split;[exact Decl|]. split;[exact Put|]. split;[exact Write|]. split;[exact New|]. split;[exact Get|].
  split;[lia|]. split;[lia|exact Render].
Qed.

Lemma render_in_run : forall a rows i init es z tau own ty q k K M n w s op x y dest,
  let u := Syntax.Prim op w s [x;y] in
  calling (snd z) = Some dest -> NativeUnrBufferHost.whole own q = false ->
  fetch M ty = Some (type_value w s) -> root q < n -> fetch M q = Some (single_factor u) ->
  NativeCxxValue.copying (enc_of_term u) = CopyOk ->
  guarded_result None i init es z a rows tau own (fun _ => call_render ty q k) K (State M n) (Normal (RVal VUnit)) ->
  (exists err, NativeCxxLogic.only_allocation err /\
     past_result i init es z tau own k (Caller k :: K) (State M (S n)) (Thrown err)) \/
  guarded_result None i init es z a rows tau own (fun _ => k (RVal (enc_of_term u))) K
    (State M (S (S (S (S n))))) (Normal (RVal VUnit)).
Proof.
  intros * End Clean Ty Low Get Copy Past.
  destruct (render_from ty q w s op x y M n k K Ty Low Get Copy) as (c & Open & Close).
  set (cost := copy_needs (enc_of_term u)).
  set (call := Acquire cost c). set (F := Caller k :: K).
  assert (Before : guarded_result None i init es z a rows tau own (fun _ => call) F (State M n) (Normal (RVal VUnit))).
  { destruct Past as (prefix & Guard & Run).
    refine (guarded_read None _ _ _ _ _ _ _ _ _ _ _ _ _ Guard _).
    refine (client_walk_from prefix _ _ _ _ _ _ _ _ _ _ _ _ _ End Run _).
    intros held At. destruct (start_render_at _ _ _ _ _ _ _ _ Open i tau own held Clean At)
      as (events & saved & _ & Seen & _ & Walk).
    exists events,saved. exact (conj Walk Seen). }
  pose (res := match serve (actual i) n 0 cost with Some err => Thrown err | None => Normal (RVal VUnit) end).
  assert (Paid : guarded_result None i init es z a rows tau own (fun _ => c) F (State M (S n)) res).
  { refine (guarded_advance None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [(n,0,cost)] _ End Before _).
    apply pass_acquire. cbn [tick next memory]. unfold res. destruct (serve _ _ _ _);apply resting. }
  unfold res in Paid. destruct (serve (actual i) n 0 cost) as [err|] eqn:Serve.
  - left. exists err. exact (conj (serve_kind _ _ _ _ _ Serve) (guarded_forget None _ _ _ _ _ _ _ _ _ _ _ _ Paid)).
  - right. destruct Paid as (prefix & Guard & Run).
    exact (guarded_read None _ _ _ _ _ _ _ _ _ _ _ _ _ Guard
      (factors_from prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Clean Run Close)).
Qed.

Lemma release_temporary : forall E a M n N r f b cl k K e,
  a < n -> NativeKernelLinear.level_at M a r ->
  assign false M (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some ((b,cl) :: N) ->
  passage E [] (Unwound e (short_stack n (Automatic b :: Caller k :: K))
    (State (memory (frame_at a M n true)) f)) (Unwound e K (State N f)).
Proof.
  intros * Low Read Put.
  unfold short_stack.
  refine (crossing E _ (Action Destroy) _ _ [] _ _ _); [exact I|intros; reflexivity|].
  refine (passage_join E [] _ _ [] _ (release_fuel E a M n _ r f _ _ Low Read Put) _).
  refine (crossing E _ (Action Destroy) _ _ [] _ _ _).
  - split;[reflexivity|intros; exact (conj I eq_refl)].
  - intros;reflexivity.
  - unfold frame_at. cbn [born memory next]. apply pass_drop. apply pass_drop.
    refine (crossing E _ (Action Unwind) _ _ [] _ _ _);[exact I|intros;reflexivity|apply resting].
Qed.

Lemma read_in_run : forall (cache_start : option nat) i init es z a rows tau own cmd K M c,
  guarded_result cache_start i init es z a rows tau own (fun _ => cmd) K (State M c) (Normal (RVal VUnit)) <->
  read_at i init es z tau own cmd K M c (fun pre _ => division_guard cache_start i init es z a rows pre).
Proof.
  intros. split.
  - intros (prefix & Guard & [data point] & post & out & h & Cut & Beg & Tail & Here & At).
    cbn [snd] in Here. subst point.
    exists prefix,data,post,out,h. exact (conj Cut (conj Beg (conj Tail (conj At Guard)))).
  - intros (prefix & data & post & out & h & Cut & Beg & Tail & At & Guard).
    exists prefix. split;[exact Guard|]. eexists _,post,out,h. split;[exact Cut|]. split;[exact Beg|].
    exact (conj Tail (conj eq_refl At)).
Qed.

Definition temporary_state i init es z own a p k K L f w s u ds limits G r St :=
  exists tau d,
    let start := S (S f) in let top := short_stack start (singleton_stack f k K) in
    (exists ix, Linear.find_var (Linear.svarmap St) w s u = Some ix /\
      guarded_result None i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) tau own k K (State L d) (Normal (as_index ix))) \/
    (exists H b rest,
      let st := frame_at a (factor_cell H f u) start true in
      let N := (b,Cell 0 (enc_typed w s u)) :: memory st in
      let miss := missing_key a p (S f) start b rest in
      kernel_function 443 = Some (variable_method (SSeq find_stmt rest)) /\
      a < f /\ S (S start) <= b /\ b < d /\
      took_level a L (S r) H /\ NativeKernelLinear.builder_at N a ds limits G r St /\
      fetch N (NativeCxxValue.member p F_type) = Some (type_value w s) /\
      Linear.find_var (Linear.svarmap St) w s u = None /\
      guarded_result None i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) tau own (fun _ => miss) (Automatic b :: top) (State N d) (Normal (RVal VUnit))).

Definition quotient_state i init es z own a p k K L f w s x y ds limits G r St :=
  temporary_state i init es z own a p k K L f w s (quotient w s x y) ds limits G r St.

(* A borrowed factor and a temporary division key have the same find,
   end and iterator calls. Only the return stack differs on a hit. *)
Lemma guarded_key_lookup : forall (cache_start : option nat) i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own N frames b arg start tail ds limits G r St w s u,
  let after := found_after a arg start tail w s u b in
  let tables := (map division_row (Linear.sdivs St),Linear.svarmap St) in
  a < b -> NativeKernelLinear.builder_at N a ds limits G r St ->
  fetch N (at_cell b) = Some (enc_typed w s u) -> NativeKernelLinearValues.key_fits (w,s,u) ->
  guarded_result cache_start i init es z a tables tau own (fun _ => find_call a b after)
    frames (State N (S b)) (Normal (RVal VUnit)) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  exists picks clock,
    let d := S (S clock) in
    S b <= clock /\
    ((Linear.find_var (Linear.svarmap St) w s u = None /\
      guarded_result cache_start i init es z a tables picks own (fun _ => on_miss a arg start b tail) frames
        (State N d) (Normal (RVal VUnit))) \/
     exists ix gen read idx,
       let selected := NativeUnrSource.row_at (stamped gen (vars a)) ix in
       let U := holding N clock ix gen a in
       Linear.find_var (Linear.svarmap St) w s u = Some idx /\
       hit_index (after_args arg) start read /\
       fetch U (NativeCxxValue.member selected F_second) = Some (V_index idx) /\
       guarded_result cache_start i init es z a tables picks own (fun _ => read (RLoc selected))
         (Automatic clock :: frames) (State U d) (Normal (RVal VUnit))).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Fresh New Get Valid At.
  destruct (find_with _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    (fun pre _ => division_guard cache_start i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) pre)
    (fun _ _ _ _ KnownAt Flow _ => guard_reads cache_start _ _ _ _ _ _ _ _ KnownAt Flow) tau own N (S b) frames b after ds limits G r St w s u
    New Get Valid (proj1 (read_in_run cache_start _ _ _ _ _ _ _ _ _ _ _ _) At))
    as [Done|[(_ & Initial & Recover)|(picks & clock & Time & [(rs & gen & ix & Map & Bound & Correct & Read)|(err & Kind & Failed)])]];
    [now left|left;exact (Recover (variable_guard_at _ _ _ _ _ _ _ _ _ _ _ _ New (proj2 (proj2 Initial))))| |].
  2: { exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End Kind Failed). }
  pose proof (proj2 (read_in_run cache_start _ _ _ _ _ _ _ _ _ _ _ _) Read) as Found.
  destruct (branch_at a arg start tail w s u b ix gen N clock frames rs Map ltac:(lia))
    as (resume & Into & Back).
  pose proof (guarded_pair cache_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Found Into) as Mapped.
  set (it := stamped gen (vars a)) in *.
  set (U := holding N clock ix gen a).
  set (F := Automatic clock :: frames).
  set (d := S (S clock)).
  pose proof (fresh_map _ _ _ _ _ (vars a) clock (Cell 0 (VIter it ix)) d ltac:(change (a <> clock);lia) Map)
    as Later.
  assert (Saved : NativeKernelLinear.builder_at U a ds limits G r St) by
    exact (NativeUnrTablePathGuard.builder_above _ _ _ _ _ _ _ clock _ New ltac:(lia)).
  destruct (query_with _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    (fun pre _ => division_guard cache_start i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) pre)
    (fun _ _ _ _ KnownAt Flow _ => guard_reads cache_start _ _ _ _ _ _ _ _ KnownAt Flow) picks own U d F rs gen resume Later
    (proj1 (read_in_run cache_start _ _ _ _ _ _ _ _ _ _ _ _) Mapped)) as [Done|[(_ & Initial & Recover)|Replied]];
      [now left|left;exact (Recover (variable_guard_at _ _ _ _ _ _ _ _ _ _ _ _ Saved (proj2 (proj2 Initial))))|].
  pose proof (proj2 (read_in_run cache_start _ _ _ _ _ _ _ _ _ _ _ _) Replied) as Last.
  destruct (Nat.eqb ix (List.length rs)) eqn:Test.
  - right. exists picks,clock. split;[exact Time|]. left. split;[exact Correct|].
    exact (guarded_pair cache_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Last Back).
  - destruct Back as (read & ToArrow & Hit).
    destruct Correct as (idx & Known & Row).
    pose proof (guarded_pair cache_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Last ToArrow) as Ask.
    assert (Lt : ix < List.length rs) by (apply Nat.eqb_neq in Test;lia).
    destruct (arrow_with _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
      (fun pre _ => division_guard cache_start i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) pre)
    (fun _ _ _ _ KnownAt Flow _ => guard_reads cache_start _ _ _ _ _ _ _ _ KnownAt Flow) picks own N clock frames gen rs ix _ read start
      ltac:(lia) Map Lt Hit (proj1 (read_in_run cache_start _ _ _ _ _ _ _ _ _ _ _ _) Ask))
      as [Done|[(_ & Initial & Recover)|Selected]];
      [now left|left;exact (Recover (variable_guard_at _ _ _ _ _ _ _ _ _ _ _ _ Saved (proj2 (proj2 Initial))))|].
    set (selected := NativeUnrSource.row_at it ix).
    assert (Source : fetch U (NativeCxxValue.member selected F_second) = Some (V_index idx)).
    { unfold U,holding,selected. rewrite NativeCxxLogic.fetch_there by (change (a <> clock);lia).
      exact (NativeCxxLogic.fetch_member _ _ F_second _ (V_index idx) (map_row _ _ _ _ _ _ _ _ Map Row) eq_refl). }
    right. exists picks,clock. split;[exact Time|]. right. exists ix,gen,read,idx.
    exact (conj Known (conj Hit (conj Source (proj2 (read_in_run cache_start _ _ _ _ _ _ _ _ _ _ _ _) Selected)))).
Qed.

Lemma temporary_search : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own p k K L f w s o x y ds limits G r St rest D ret,
  let u := Syntax.Prim o w s [x;y] in
  let start := S (S f) in let top := short_stack start (singleton_stack f k K) in
  let st := frame_at a D start true in let t := NativeCxxValue.member p F_type in
  a < f -> NativeKernelLinearValues.key_fits (w,s,u) ->
  NativeKernelLinear.builder_at L a ds limits G (S r) St ->
  NativeUnrBufferHost.whole own (at_cell (S f)) = false ->
  kernel_function 443 = Some (variable_method rest) ->
  key_code a p (S f) start rest = render_call t (S f) ret ->
  took_level a (factor_cell L f u) (S r) D ->
  NativeKernelLinear.builder_at (memory st) a ds limits G r St ->
  fetch (memory st) t = Some (type_value w s) ->
  fetch (memory st) (at_cell (S f)) = Some (single_factor u) ->
  guarded_result None i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) tau own (fun _ => render_call t (S f) ret) top st (Normal (RVal VUnit)) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  temporary_state i init es z own a p k K L f w s u ds limits G r St.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path.
  intros * Low Valid Base Clean Site Call Paid Model Ty Get Past.
  destruct (find_stmt_site _ Site) as (tail & ->).
  set (c := S (S start)).
  set (M := memory st) in *.
  change (guarded_result None i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) tau own (fun _ => render_call t (S f) ret) top (State M c) (Normal (RVal VUnit))) in Past.
  destruct (render_in_run a _ i init es z tau own t (at_cell (S f)) ret top M c w s o x y _
    End Clean Ty ltac:(change (S f < c);unfold c,start;lia) Get
    (NativeKernelTrees.tree_copies _ (proj2 Valid)) Past) as [(err & Kind & Failed)|Rendered].
  { exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End Kind Failed). }
  set (b := S (S (S (S c)))) in *.
  destruct (resolve_key a (temporary p (S f)) start tail w s u b ret Call) as (search & Resume).
  pose proof (guarded_pair None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Rendered
    (install_key a t w s u M b ret search top Resume Ty)) as At.
  rewrite (found_with a (temporary p (S f)) start tail w s u b ret search Call Resume) in At.
  set (N := (b,Cell 0 (enc_typed w s u)) :: M).
  set (frames := Automatic b :: top).
  set (after := found_after a (temporary p (S f)) start tail w s u b).
  assert (Fresh : a < b) by (unfold b,c,start;lia).
  pose proof (NativeUnrTablePathGuard.builder_above _ _ _ _ _ _ _ b (Cell 0 (enc_typed w s u))
    Model Fresh) as New.
  destruct (guarded_key_lookup None _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    tau own N frames b (temporary p (S f)) start tail ds limits G r St w s u Fresh New
    (NativeCxxLogic.fetch_here _ _ _ [] _) Valid At) as [Done|(picks & clock & Time & Found)];[now left|].
  set (d := S (S clock)).
  destruct (NativeKernelLinearRanges.assign_below _ (S f) _ _
    (NativeKernelLinearRanges.fuel_place a) _ _ ltac:(change (a <> S f);lia) Paid) as (H & Store & Eq).
  destruct Found as [[Correct Miss]|(ix & gen & read & idx & Known & Hit & Source & Selected)].
  - right. exists picks,d. right. exists H,b,tail.
    split;[exact Site|]. split;[exact Low|]. split;[unfold b,c;lia|]. split;[unfold d;lia|].
    split;[exact Store|]. rewrite <- Eq. split;[exact New|]. split.
    { rewrite NativeCxxLogic.fetch_there;[exact Ty|].
      destruct Past as (pre & _ & z0 & post & out & live & _ & _ & _ & _ & At0).
      pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty (running_below _ _ _ _ _ _ _ _ At0)) as Size.
      change (root t <> b). unfold b. lia. }
    exact (conj Correct Miss).
  - set (selected := NativeUnrSource.row_at (stamped gen (vars a)) ix).
    right. exists picks,d. left. exists idx. split;[exact Known|].
    refine (guarded_advance None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End Selected _).
    subst D. exact (index_passage_with _ a f (single_factor u) H r L b (enc_typed w s u) clock ix gen k K read selected idx
      Low (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Store)) (undo_level _ _ _ _ _ _ _ _ Base Store)
      Hit Source ltac:(discriminate)).
Qed.

Lemma quotient_search : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own p k K L f w s x y ds limits G r St rest D ret,
  let start := S (S f) in let top := short_stack start (singleton_stack f k K) in
  let st := frame_at a D start true in let t := NativeCxxValue.member p F_type in
  a < f -> NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  NativeKernelLinear.builder_at L a ds limits G (S r) St ->
  NativeUnrBufferHost.whole own (at_cell (S f)) = false ->
  kernel_function 443 = Some (variable_method rest) ->
  key_code a p (S f) start rest = render_call t (S f) ret ->
  took_level a (singleton_heap L f w s x y) (S r) D ->
  NativeKernelLinear.builder_at (memory st) a ds limits G r St ->
  fetch (memory st) t = Some (type_value w s) ->
  fetch (memory st) (at_cell (S f)) = Some (singleton w s x y) ->
  guarded_result None i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) tau own (fun _ => render_call t (S f) ret) top st (Normal (RVal VUnit)) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  quotient_state i init es z own a p k K L f w s x y ds limits G r St.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros *.
  exact (temporary_search _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    tau own p k K L f w s Syntax.OQuot x y ds limits G r St rest D ret).
Qed.

Definition quotient_progress i init es z own a p k K M n w s x y ds limits G r St :=
  exists N L tail f,
    let j := next (frame_at a N n true) in
    let q := at_cell (quotient_cell j) in
    let F := Automatic (quotient_cell j) :: division_stack n k K in
    let back := quotient_continuation a p (at_cell (S n)) (RClass 9%positive) q tail (exit_scope n) in
    kernel_function 449 = Some (division_method (guard_stmt (SBlock (SReturnList []))
      SSkip (SSeq variable_declaration tail))) /\
    took_level a M (S (S r)) N /\
    assign true (quotient_in (memory (frame_at a N n true)) j w s x y) (NativeUnrTableBuilder.divisions_field a)
      (map_value T_divisions [division_row (quotient_key w s x y)]) = Some L /\
    NativeUnrTablePathGuard.division_model ds limits G St a w s x y (S r) L /\
    fetch L q = Some (quotient_value w s x y) /\ n < f /\ a < f /\ NativeUnrBufferHost.whole own (at_cell (S f)) = false /\
    quotient_state i init es z own a p back F L f w s x y ds limits G r
      (Linear.with_div St w s (quotient w s x y)).

Lemma quotient_in_context : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own p k K M n w s x y ds limits G r St,
  a < n -> NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  NativeKernelLinear.builder_at M a ds limits G (S (S r)) St ->
  rendering_quotient i init es z own a p k K M n w s x y ds limits G r St ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/

  quotient_progress i init es z own a p k K M n w s x y ds limits G r St.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Low Valid Base
    (N & L & tail & picks & f & rest & D & ret & Decl & Put & Write & New & Get &
     LateAt & Fresh & Clean & Site & Call & Take & Model & Ty & Got & Past).
  set (j := next (frame_at a N n true)) in *.
  set (q := at_cell (quotient_cell j)) in *.
  set (F := Automatic (quotient_cell j) :: division_stack n k K) in *.
  set (back := quotient_continuation a p (at_cell (S n)) (RClass 9%positive) q tail (exit_scope n)) in *.
  destruct (quotient_search _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    picks own p back F L f w s x y ds limits G r _ rest D ret Fresh Valid (proj2 New)
    Clean Site Call Take Model Ty Got Past)
    as [Done|Progress];[now left|].
  right. exists N,L,tail,f.
  exact (conj Decl (conj Put (conj Write (conj New (conj Get (conj LateAt (conj Fresh (conj Clean Progress)))))))).
Qed.

From CppL Require Import NativeUnrTablePathRank.
From CppL Require NativeUnrTablePathContinuation.

Lemma release_changed_temporary : forall E a L R c r b cl k K d err,
  a < c -> a < b -> (Z.of_nat (S r) < 4294967296)%Z ->
  NativeKernelLinearMembers.moved a ((b,cl)::L) R -> NativeKernelLinear.level_at R a r ->
  exists V, NativeKernelLinearMembers.moved a L V /\ NativeKernelLinear.level_at V a (S r) /\
    passage E [] (Unwound err (short_stack c (Automatic b :: Caller k :: K))
      (State (memory (frame_at a R c true)) d)) (Unwound err K (State V d)).
Proof.
  intros * Early Low Small [v Moved] Level.
  destruct (restored_level _ _ _ Level Small) as (B & Up & [cell Saved] & Restored).
  rewrite Moved,NativeCxxHeapLogic.update_update,NativeCxxHeapLogic.update_cons_ne in Saved by lia.
  subst B. exists (update a cell L). split;[now exists cell|]. split.
  - unfold NativeKernelLinear.level_at in Restored.
    rewrite NativeCxxLogic.fetch_there in Restored by (cbn [root];lia). exact Restored.
  - exact (release_temporary _ a R c _ r _ b cl k K err Early Level Up).
Qed.

Lemma failed_registration : forall i init es z a tau own k K L f w s u H r b idx xs Z v d err dest,
  let c := S (S f) in let top := short_stack c (singleton_stack f k K) in
  let st := frame_at a (factor_cell H f u) c true in
  let N := (b,Cell 0 (enc_typed w s u)) :: memory st in
  let U := new_local N idx xs in let J := Automatic idx :: Automatic b :: top in
  calling (snd z) = Some dest -> a < f -> S (S c) <= b -> S b <= idx ->
  (Z.of_nat (S r) < 4294967296)%Z -> took_level a L (S r) H ->
  (Z = U \/ assign true U (variables_at a) v = Some Z) ->
  past_result i init es z tau own Return J (State Z d) (Thrown err) ->
  exists V, NativeKernelLinearMembers.moved a L V /\ NativeKernelLinear.level_at V a (S r) /\
    past_result i init es z tau own k K (State V d) (Thrown err).
Proof.
  intros * End Low Later Last Small Paid Change Past.
  assert (Take : took_level a (factor_cell L f u) (S r) (factor_cell H f u)).
  { apply NativeCxxLogic.assign_there;[change (a <> S f);lia|exact Paid]. }
  destruct (pushed_frame_layout a _ _ c b idx w s u xs Z v r
    ltac:(unfold c;lia) Later Last Take Change) as (R & Layout & Moved & Level).
  destruct (release_changed_temporary (actual i) a L R c r (S f) (Cell 0 (single_factor u))
    k K d err ltac:(unfold c;lia) ltac:(lia) Small Moved Level) as (V & Keep & Full & Release).
  exists V. split;[exact Keep|]. split;[exact Full|].
  subst Z. refine (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End Past _).
  apply pass_drop. apply pass_drop. exact Release.
Qed.

Lemma failed_temporary : forall i init es z a tau own k K L f w s x y H r b idx xs Z v d err dest,
  let c := S (S f) in let top := short_stack c (singleton_stack f k K) in
  let st := frame_at a (singleton_heap H f w s x y) c true in
  let N := (b,Cell 0 (enc_typed w s (quotient w s x y))) :: memory st in
  let U := new_local N idx xs in let J := Automatic idx :: Automatic b :: top in
  calling (snd z) = Some dest -> a < f -> S (S c) <= b -> S b <= idx ->
  (Z.of_nat (S r) < 4294967296)%Z -> took_level a L (S r) H ->
  (Z = U \/ assign true U (variables_at a) v = Some Z) ->
  past_result i init es z tau own Return J (State Z d) (Thrown err) ->
  exists V, NativeKernelLinearMembers.moved a L V /\ NativeKernelLinear.level_at V a (S r) /\
    past_result i init es z tau own k K (State V d) (Thrown err).
Proof.
  intros *.
  exact (failed_registration i init es z a tau own k K L f w s (quotient w s x y)
    H r b idx xs Z v d err dest).
Qed.

Definition temporary_index i init es z own a p k K L f w s u ds limits G r St :=
  exists H b idx xs test ok bad result yes no Q clock tree T tau tick,
    let start := S (S f) in let top := short_stack start (singleton_stack f k K) in
    let arg := temporary p (S f) in
    let st := frame_at a (factor_cell H f u) start true in
    let N := (b,Cell 0 (enc_typed w s u)) :: memory st in
    let J := Automatic clock :: Automatic idx :: Automatic b :: top in
    let R := (clock,Cell 0 (enc_of_term u)) :: Q in
    let cont := registration_continuation a arg start b idx test ok bad result yes no clock in
    let cv := conversion_branch test ok bad in
    kernel_function 443 = Some (variable_method (SSeq find_stmt
      (index_code (SSeq (division_selection cv result yes no) final_index)))) /\
    a < f /\ S (S start) <= b /\ b < idx /\ idx < clock /\ clock < tick /\
    took_level a L (S r) H /\ NativeKernelLinear.builder_at N a ds limits G r St /\
    fetch N (NativeCxxValue.member p F_type) = Some (type_value w s) /\
    Linear.find_var (Linear.svarmap St) w s u = None /\
    fetch N (variables_at a) = Some (variables xs) /\ List.length xs = List.length (Linear.svars St) /\
    assign true (new_local N idx xs) (variables_at a) (appended xs (variable_fields w s u)) = Some Q /\
    NativeCxxLogic.below (S clock) R /\
    NativeUnrTableRegistrationFlow.recorded a b tree (enc_typed w s u) (List.length xs) R T /\
    NativeKernelLinear.builder_at T a ds limits G r (indexed_state St w s u) /\
    fetch R (at_cell b) = Some (enc_typed w s u) /\
    fetch R (at_cell idx) = Some (V_index (List.length xs)) /\
    fetch T (at_cell idx) = Some (V_index (List.length xs)) /\
    fetch T (at_cell clock) = Some (enc_of_term u) /\
    guarded_result None i init es z a (map division_row (Linear.sdivs St),Linear.svarmap (indexed_state St w s u)) tau own (fun _ => cont) J (State T tick) (Normal (RVal VUnit)).

Definition quotient_index i init es z own a p k K L f w s x y ds limits G r St :=
  temporary_index i init es z own a p k K L f w s (quotient w s x y) ds limits G r St.

Definition temporary_answer i init es z own a p k K L f w s u ds limits G r St :=
  (exists tau d ix, Linear.find_var (Linear.svarmap St) w s u = Some ix /\
    guarded_result None i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) tau own k K (State L d) (Normal (as_index ix))) \/
  temporary_index i init es z own a p k K L f w s u ds limits G r St.

Definition quotient_answer i init es z own a p k K L f w s x y ds limits G r St :=
  temporary_answer i init es z own a p k K L f w s (quotient w s x y) ds limits G r St.

(* The borrowed operand and the division temporaries have the same insertion
   site. Keep the actual continuation and the guard on the updated table. *)
Definition guarded_registration (cache_start : option nat) i init es z a own arg start top N b w s u ds limits G r St :=
  exists idx xs test ok bad result yes no Q clock tree T tau tick,
    let J := Automatic clock :: Automatic idx :: Automatic b :: top in
    let R := (clock,Cell 0 (enc_of_term u)) :: Q in
    let cont := registration_continuation a arg start b idx test ok bad result yes no clock in
    let cv := conversion_branch test ok bad in
    kernel_function 443 = Some (variable_method (SSeq find_stmt
      (index_code (SSeq (division_selection cv result yes no) final_index)))) /\
    b < idx /\ idx < clock /\ clock < tick /\ fits_index (List.length (Linear.svars St)) /\
    fetch N (variables_at a) = Some (variables xs) /\ List.length xs = List.length (Linear.svars St) /\
    assign true (new_local N idx xs) (variables_at a) (appended xs (variable_fields w s u)) = Some Q /\
    NativeCxxLogic.below (S clock) R /\
    NativeUnrTableRegistrationFlow.recorded a b tree (enc_typed w s u) (List.length xs) R T /\
    NativeKernelLinear.builder_at T a ds limits G r (indexed_state St w s u) /\
    fetch R (at_cell b) = Some (enc_typed w s u) /\
    fetch R (at_cell idx) = Some (V_index (List.length xs)) /\
    fetch T (at_cell idx) = Some (V_index (List.length xs)) /\
    fetch T (at_cell clock) = Some (enc_of_term u) /\
    guarded_result cache_start i init es z a (map division_row (Linear.sdivs St),Linear.svarmap (indexed_state St w s u)) tau own (fun _ => cont) J (State T tick) (Normal (RVal VUnit)).

Lemma register_guarded_key : forall (cache_start : option nat) i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own arg c top N b d rest w s u ds limits G r St,
  let tables := (map division_row (Linear.sdivs St),Linear.svarmap St) in
  let frames := Automatic b :: top in
  kernel_function 443 = Some (variable_method (SSeq find_stmt rest)) ->
  a < c -> S (S c) <= b -> b < d ->
  NativeKernelLinear.builder_at N a ds limits G r St ->
  fetch N (type_ref arg) = Some (type_value w s) ->
  fetch N (at_cell b) = Some (enc_typed w s u) ->
  Linear.find_var (Linear.svarmap St) w s u = None ->
  Syntax.int_ty_ok w s = true -> NativeKernelLinearValues.key_fits (w,s,u) ->
  guarded_result cache_start i init es z a tables tau own (fun _ => on_miss a arg c b rest)
    frames (State N d) (Normal (RVal VUnit)) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (~fits_index (List.length (Linear.svars St)) /\ exists fail, full_exit arg c fail /\
    guarded_result cache_start i init es z a tables tau own (fun _ => report_full fail)
      frames (State N (S d)) (Normal (RVal VUnit))) \/
  guarded_registration cache_start i init es z a own arg c top N b w s u ds limits G r St.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Site Low Later Time Model Ty
    CellKey Missing Width Key Past.
  set (dest := at_host i rho held mem op J) in *.
  set (idx := S d).
  destruct (NativeUnrTablePathContinuation.variable_command a arg c b idx)
    as (test & ok & bad & result & yes & no & Branch & Code).
  rewrite Branch in Site. injection Site as <-.
  set (cv := conversion_branch test ok bad).
  set (body := SSeq (division_selection cv result yes no) final_index).
  set (reg := registration_command a arg c b idx cv result yes no final_index).
  change (registered_at a arg c b body idx = reg) in Code.
  destruct (variables_in_builder _ _ _ _ _ _ _ Model) as (xs & Get & Sys & Size & Short).
  destruct (try_index_exact (actual i) a arg c b body N d frames xs Get
    ltac:(change (Z.of_nat (List.length xs) <= 2^63-1)%Z;lia)) as (fail & Test & Exit).
  destruct (2^32 - 1 <? Z.of_nat (List.length xs))%Z eqn:Full.
  { right;left. split.
    - apply Z.ltb_lt in Full. unfold fits_index. lia.
    - exists fail. split;[exact Exit|].
      refine (guarded_advance cache_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End Past _). exact Test. }
  apply Z.ltb_ge in Full.
  assert (Fits : fits_index (List.length xs)) by (unfold fits_index;lia).
  pose proof (declare_index (actual i) a arg c b body N idx frames xs Get Fits) as Born.
  rewrite Code in Born.
  set (U := new_local N idx xs).
  set (F := Automatic idx :: frames).
  destruct (guarded_advance cache_start i init es z a _ tau own _ frames N d _ (fun _ => reg) F
    (State U (S idx)) (Normal (RVal VUnit)) [] dest End Past (passage_join _ _ _ _ _ _ Test Born))
    as (pre & Guard & [data point] & suffix & site & h & Cut & Beg & Rem & Here & At).
  cbn [snd] in Here. subst point.
  assert (Below : NativeCxxLogic.below idx N).
  { destruct Past as (prefix & _ & z0 & post & out & live & _ & _ & _ & _ & Before).
    exact (NativeCxxLogic.below_later _ _ _ (running_below _ _ _ _ _ _ _ _ Before) (Nat.le_succ_diag_r d)). }
  assert (Extend : NativeCxxLogic.extends N U).
  { unfold U,new_local. eapply NativeCxxLogic.extends_cons;[apply NativeCxxLogic.extends_refl|exact Below|lia]. }
  assert (Start : NativeKernelLinear.builder_at U a ds limits G r St)
    by (eapply NativeKernelLinearConstraints.builder_at_extends; eassumption).
  assert (Typed : fetch U (at_cell b) = Some (enc_typed w s u)).
  { eapply NativeCxxLogic.fetch_extends;[|exact Extend]. exact CellKey. }
  assert (Ix : fetch U (at_cell idx) = Some (V_index (List.length xs))) by apply NativeCxxLogic.fetch_here.
  assert (Bound : a < b) by lia.
  assert (Last : S b <= idx) by (unfold idx;lia).
  destruct (registration_prefix i tau own h F U a arg c b idx test ok bad result yes no
    w s u ds limits G r St xs At Start (NativeCxxLogic.fetch_extends _ _ _ _ Ty Extend) Typed Ix
    (NativeCxxLogic.fetch_extends _ _ _ _ Get Extend) Fits Width Key ltac:(lia))
    as [(Q & clock & err & live & Failure & Change & events & Walk & _ & Seen)|
        (Q & clock & live & Push & After & StateR & events & Walk & Course & Seen)].
  { destruct (client_prefix _ _ _ Walk data site suffix z dest Rem End) as (R & after & Split & Go & Rest).
    exfalso. refine (no_storage_before_table _ _ _ Ready Ow Fit Earlier (pre ++ events) _ after z
      site tau own live F (State Q clock) err dest _ (routed_join _ _ _ _ _ Beg Go)
      Rest eq_refl Seen End Failure).
    now rewrite Cut,Split,app_assoc,<- length_app. }
  set (R := (clock,Cell 0 (enc_of_term u)) :: Q) in *.
  set (cont := registration_continuation a arg c b idx test ok bad result yes no clock) in *.
  set (cmd := vars_call a (at_cell idx) (at_cell b) cont) in *.
  set (stack := Automatic clock :: F) in *.
  set (picks := fun n => tau (S n)) in *.
  destruct (client_prefix _ _ _ Walk data site suffix z dest Rem End) as (D & after & Split & Go & Rest).
  destruct (registered_variables _ _ _ _ Push) as [_ Outside].
  assert (ReadIndex : fetch R (at_cell idx) = Some (V_index (List.length xs))).
  { unfold R. rewrite NativeCxxLogic.fetch_there by (change (idx <> clock);lia).
    rewrite Outside by (change (idx <> a);lia). exact Ix. }
  assert (ReadKey : fetch R (at_cell b) = Some (enc_typed w s u)).
  { unfold R. rewrite NativeCxxLogic.fetch_there by (change (b <> clock);lia).
    rewrite Outside by (change (b <> a);lia). exact Typed. }
  destruct after as [|e post].
  { set (target := at_host i picks own live cmd stack) in *.
    assert (Eq : (D,(A.outside false site target,0)) = z) by now inversion Rest.
    rewrite <- Eq in End. change (Some target = Some dest) in End.
    unfold target,dest in End. injection End as E1 E2 E3 E4 E5. subst rho op J held mem.
    pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen) as Mem.
    assert (ReadHere : fetch (memory (src own live)) (at_cell idx) = Some (V_index (List.length xs)))
      by (rewrite Mem;exact ReadIndex).
    destruct (variable_request _ _ _ _ _ Ready Ow Fit Earlier Prior (src own live) cmd b w s u
      ds limits G r (pushed_state St w s u) Path ltac:(rewrite Mem;exact StateR)
      (or_intror (ex_intro _ idx (ex_intro _ (List.length xs) (ex_intro _ cont
        (conj eq_refl (conj ReadHere Fits))))))
      ltac:(rewrite Mem;exact ReadKey) Key) as [Done|[_ Recover]];[now left|].
    left. apply Recover. rewrite Mem.
    apply (variable_guard_at i init es z a R es _ _ _ _ _ StateR).
    assert (EqLen : es = pre ++ events) by now rewrite Cut,Split,app_nil_r.
    rewrite EqLen in Guard |- *.
    exact (proj2 (proj2 (guard_reads cache_start _ _ _ _ _ _ _ _ Guard
      (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Walk)))). }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ StateR) as (fields & Read).
  pose proof (routed_join _ _ _ _ _ Beg Go) as StartCall.
  assert (Whole : es = (pre ++ events) ++ e :: post) by now rewrite Cut,Split,app_assoc.
  destruct (indexed_write_return i init (List.length es) Ready Ow Fit Earlier Prior
    (pre ++ events) D _ e post z dest picks own live stack a b idx (List.length xs) R (S clock) w s u fields cont
    ltac:(rewrite Whole,<-length_app;apply Nat.le_refl) StartCall eq_refl Rest End Seen Key Read ReadKey ReadIndex Fits
    ltac:(intros;discriminate))
    as (tree & committed & point & leftOver & out & policy & saved & T & tick & answer &
      Parts & Head & Tail & Back & Save & EndAt & Elapsed & Vars & Update & Preserve & Fields & [_ [_ Written]] & Done).
  assert (Total : es = ((pre ++ events) ++ committed) ++ leftOver) by now rewrite Whole,Parts,app_assoc.
  pose proof (routed_join _ _ _ _ _ StartCall Head) as Before.
  destruct answer as [v|err];[|contradiction].
  right. right.
  exists idx,xs,test,ok,bad,result,yes,no,Q,clock,tree,T,policy,tick.
  split;[exact Branch|]. split;[exact Last|]. split;[exact After|]. split;[exact Elapsed|].
  split;[now rewrite <- Size|].
  split;[exact Get|]. split;[exact Size|].
  split;[exact Push|]. split;[exact (running_below _ _ _ _ _ _ _ _ Seen)|]. split;[exact Update|].
  pose proof (proj2 Done _ _ _ _ _ StateR Missing Size ltac:(lia)) as Updated.
  split;[exact Updated|].
  split;[exact ReadKey|]. split;[exact ReadIndex|].
  destruct (recording_frame _ _ _ _ _ _ _ _ _ Update (running_below _ _ _ _ _ _ _ _ Seen) Read ReadKey)
    as (_ & _ & Keep & _).
  split;[rewrite Keep by lia;exact ReadIndex|]. split;[rewrite Keep by lia;apply NativeCxxLogic.fetch_here|].
  exists ((pre ++ events) ++ committed). split.
  { refine (guard_update cache_start _ _ _ _ _ _ _ _ _ (guard_reads cache_start _ _ _ _ _ _ _ _ Guard
      (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Walk)) _ _).
    - intros field Kind choose place Initial. refine (Fields place choose _ Initial).
      unfold place. destruct Kind as [->| ->];discriminate.
    - exact (variable_guard_from i init es z a _ _ _ _ _ _ _ Updated (Written es Whole eq_refl)). }
  exists point,leftOver,out,saved.
  exact (conj Total (conj Before (conj Tail (conj Back EndAt)))).
Qed.

Lemma temporary_registered : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own p k K L f w s u ds limits G r St,
  NativeKernelLinear.builder_at L a ds limits G (S r) St ->
  fits_index (List.length (Linear.svars St)) -> Syntax.int_ty_ok w s = true ->
  NativeKernelLinearValues.key_fits (w,s,u) ->
  temporary_state i init es z own a p k K L f w s u ds limits G r St ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  temporary_answer i init es z own a p k K L f w s u ds limits G r St.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Base Capacity Width Key
    (tau & d & [(ix & Known & Back)|(H & b & rest & Site & Low & Later & Time & Debit &
     Model & Ty & Missing & Past)]).
  { right. left. now exists tau,d,ix. }
  set (dest := at_host i rho held mem op J) in *.
  set (c := S (S f)) in *.
  set (top := short_stack c (singleton_stack f k K)) in *.
  set (arg := temporary p (S f)).
  set (N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a (factor_cell H f u) c true)) in *.
  destruct (register_guarded_key None i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    tau own arg c top N b d rest w s u ds limits G r St Site ltac:(unfold c;lia) Later Time Model Ty
    (NativeCxxLogic.fetch_here _ _ _ [] _) Missing Width Key Past)
    as [Done|[[Full _]|(idx & xs & test & ok & bad & result & yes & no & Q & clock & tree & T & policy & tick &
      Branch & Last & After & Elapsed & _ & Saved)]].
  - now left.
  - contradiction.
  - right;right. exists H,b,idx,xs,test,ok,bad,result,yes,no,Q,clock,tree,T,policy,tick.
    split;[exact Branch|]. split;[exact Low|]. split;[exact Later|]. split;[exact Last|].
    split;[exact After|]. split;[exact Elapsed|]. split;[exact Debit|]. split;[exact Model|].
    exact (conj Ty (conj Missing Saved)).
Qed.

Lemma quotient_registered : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own p k K L f w s x y ds limits G r St,
  NativeKernelLinear.builder_at L a ds limits G (S r) St ->
  fits_index (List.length (Linear.svars St)) -> Syntax.int_ty_ok w s = true ->
  NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  quotient_state i init es z own a p k K L f w s x y ds limits G r St ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/

  quotient_answer i init es z own a p k K L f w s x y ds limits G r St.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros *.
  exact (temporary_registered _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    own p k K L f w s (quotient w s x y) ds limits G r St).
Qed.

Definition quotient_stage own a p k K M n w s x y ds limits G r St
    (progress : (rv -> command) -> list NativeUnrMachine.frame -> NativeCxxLogic.heap -> nat -> Prop) :=
  exists N L tail f,
    let j := next (frame_at a N n true) in
    let q := at_cell (quotient_cell j) in
    let F := Automatic (quotient_cell j) :: division_stack n k K in
    let back := quotient_continuation a p (at_cell (S n)) (RClass 9%positive) q tail (exit_scope n) in
    kernel_function 449 = Some (division_method (guard_stmt (SBlock (SReturnList []))
      SSkip (SSeq variable_declaration tail))) /\
    took_level a M (S (S r)) N /\
    assign true (quotient_in (memory (frame_at a N n true)) j w s x y) (NativeUnrTableBuilder.divisions_field a)
      (map_value T_divisions [division_row (quotient_key w s x y)]) = Some L /\
    NativeUnrTablePathGuard.division_model ds limits G St a w s x y (S r) L /\
    fetch L q = Some (quotient_value w s x y) /\ n < f /\ a < f /\
    NativeUnrBufferHost.whole own (at_cell (S f)) = false /\ progress back F L f.

Definition after_quotient_search i init es z own a p k K M n w s x y ds limits G r St :=
  quotient_stage own a p k K M n w s x y ds limits G r St (fun back F L f =>
    quotient_answer i init es z own a p back F L f w s x y ds limits G r
      (Linear.with_div St w s (quotient w s x y))).

Lemma indexed_quotient_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own p k K M n w s x y ds limits G r St,
  a < n -> NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  NativeKernelLinear.builder_at M a ds limits G (S (S r)) St ->
  Syntax.int_ty_ok w s = true -> fits_index (List.length (Linear.svars St)) ->
  quotient_progress i init es z own a p k K M n w s x y ds limits G r St ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/

  after_quotient_search i init es z own a p k K M n w s x y ds limits G r St.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Low Valid Base Width Room
    (N & L & tail & f & Decl & Put & Write & New & Get & LateAt & Fresh & Clean & Progress).
  set (j := next (frame_at a N n true)) in *.
  set (q := at_cell (quotient_cell j)) in *.
  set (F := Automatic (quotient_cell j) :: division_stack n k K) in *.
  set (back := quotient_continuation a p (at_cell (S n)) (RClass 9%positive) q tail (exit_scope n)) in *.
  destruct (quotient_registered _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    own p back F L f w s x y ds limits G r _ (proj2 New) Room Width Valid Progress)
    as [Done|Later];[now left|].
  right. exists N,L,tail,f.
  exact (conj Decl (conj Put (conj Write (conj New (conj Get (conj LateAt (conj Fresh (conj Clean Later)))))))).
Qed.

From CppL Require Import NativeUnrTableBuildPoly NativeUnrTableFreshTerms NativeUnrTableExpressionFrame
  NativeUnrTableFactorBound NativeUnrTableFactorLimit NativeUnrTableConstraintRange NativeUnrTablePathEqualityCall.
From CppL Require NativeUnrTableLastCache.

Lemma initial_terms_frame : forall prefix_rows i init es a n k K ty w s parts base R f t idx y b x sf cell d u,
  let H := (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: memory (frame_at a R n true) in
  let M := (d,u) :: H in
  framed_site prefix_rows i init es a n k K ty w s parts -> factor_caller a base k K ty w s parts ->
  NativeKernelLinearMembers.moved a base R ->
  S (S n) <= f -> f < idx -> idx < b -> b < sf -> b < d ->
  exists h F, factor_declaration i init es (expression_stack h F) /\ a < h /\ S h < d /\
    lookup (S h) M = Some (Cell 0 (enc_expression [] 0)).
Proof.
  intros prefix_rows. intros * [Birth (prefix & z0 & armed & site & tau & own & mem & L & c & term & start & j & key & F & cf &
    ms & v & ds & limits & G & code & _ & _ & _ & At & _ & _ & _ & _ & _ & _ & Stack & _)]
    (arg & tick & t0 & key0 & h & P & coef & rest & value & J & -> & Same & _ & Early & _)
    [cl ->] Time Later Before Last Low.
  rewrite Stack in Same. unfold expression_stack in Same. injection Same as <- _ _.
  assert (Fresh : S c < n) by
    (exact (running_below _ _ _ _ _ _ _ _ At _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _))).
  exists c,F. rewrite Stack in Birth. split;[exact Birth|]. split;[exact Early|]. split;[lia|].
  unfold M,H,frame_at. cbn [born memory next].
  rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
  rewrite NativeCxxHeapLogic.lookup_update_other by lia. apply NativeCxxHeapLogic.lookup_cons_eq.
Qed.

Lemma tree_written : forall i init es d,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  prior_tree i init es d -> prior_tree i init es d /\ previous_write i init es.
Proof.
  intros * Ready Ow Fit Earlier Prior Before. split;[exact Before|].
  destruct Before as (pre & tail & r & st & rho & held & saved & J & k & Split & Start & Clock & Tree).
  rewrite Split. apply write_prefix.
  destruct (reads_from_launch _ _ _ Ready Ow Fit Earlier Prior _ _ _ Start
    ltac:(rewrite Split,length_app;lia) (ex_intro _ st eq_refl)) as [Done|[[_ Empty] _]].
  - exact Done.
  - exfalso. apply Tree. exact Empty.
Qed.

Lemma declared_in_prefix : forall i init es,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix post d F data site tau own h cmd K M c,
  let p := at_host i tau own h cmd K in
  let z := (data,(A.outside false site p,0)) in
  es = prefix ++ post -> factor_declaration i init es (expression_stack d F) ->
  runs (initial i init) prefix z -> client_at i p (tau,Running cmd K (State M c)) ->
  lookup (S d) M = Some (Cell 0 (enc_expression [] 0)) ->
  (prior_tree i init es d /\ previous_write i init es) \/ NativeUnrTableFreshTerms.empty_terms (fst data) (S d).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Run At Read.
  assert (Len : List.length prefix <= List.length es) by (rewrite Cut,length_app;lia).
  assert (Bound : receivers_before i init (List.length prefix)).
  { intros fs Lt. exact (Prior fs (Nat.lt_le_trans _ _ _ Lt Len)). }
  assert (Birth : factor_declaration i init prefix (expression_stack d F)).
  { intros m J Eq. unfold expression_stack in Eq. injection Eq as _ Same _. subst m.
    destruct (Beg d F eq_refl) as (pre & r & st & rho & held & saved & T & k & y & tail &
      Split & Start & Step & Clock & Born).
    set (begin := at_host i rho held saved (Begin (enc_expression [] 0) k) T).
    set (x := (r,(A.outside false st begin,0))) in *.
    change (runs (initial i init) pre x) in Start.
    assert (Lt : NativeUnrTableRouting.clock x < NativeUnrTableRouting.clock z).
    { change (next (client saved) + 0 < next (src own h) + 0).
      rewrite Clock,(NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At),!Nat.add_0_r.
      exact (running_below _ _ _ _ _ _ _ _ At _ _ Read). }
    destruct (NativeUnrTableLastCache.routed_order _ _ _ _ _ Start Run)
      as [Same|[(e & v & rest & Head & _ & Whole)|(e & v & rest & Head & Tail & Whole)]].
    - rewrite Same in Lt. lia.
    - change (stepP x = Some (BeginCell (enc_expression [] 0),y)) in Step. rewrite Step in Head. injection Head as <- <-.
      exists pre,r,st,rho,held,saved,T,k,y,rest. exact (conj Whole (conj Start (conj Step (conj Clock Born)))).
    - exfalso. assert (Back : runs z (e::rest) x) by (econstructor;eassumption).
      exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Lt
        (NativeUnrTableLastCache.routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _ Back _ Run
          ltac:(rewrite <- length_app,<- Whole,Split,length_app;lia)))). }
  destruct (declared_empty _ _ _ Ready Ow Fit (prior_dispatch _ _ _ _ Earlier Len) Bound _ _ _ _ _ _ _ _ _ _ _
    Birth Run At Read) as [Before|Done];[left|now right].
  destruct Before as (pre & tail & r & st & rho & held & saved & J & k & Split & Start & Clock & Tree).
  apply (tree_written _ _ _ _ Ready Ow Fit Earlier Prior).
  exists pre,(tail ++ post),r,st,rho,held,saved,J,k.
  split;[now rewrite Cut,Split,<-app_assoc|]. exact (conj Start (conj Clock Tree)).
Qed.

Definition guarded_limits (cache_start : option nat) i init es z own a arg start top L b w s u ds limits G r St h :=
  exists idx test ok bad result yes no clock T tau tick V ct ci cb,
    let ty := type_ref arg in let ix := List.length (Linear.svars St) in
    let J := Automatic clock :: Automatic idx :: Automatic b :: top in
    let cv := conversion_branch test ok bad in let body := SSeq (division_selection cv result yes no) SSkip in
    let cont := after_selected a arg start b final_index idx in let ret := index_exit (after_args arg) start in
    let bound := with_bound a (at_cell idx) (at_cell b) (at_cell (S start)) (RClass 9%positive)
      ty (factors_ref arg) variable_kind None body cont ret (at_cell clock) tick in
    let U := (tick,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: T in
    kernel_function 443 = Some (variable_method (SSeq find_stmt
      (index_code (SSeq (division_selection cv result yes no) final_index)))) /\
    S (S start) <= b /\ b < idx /\ idx < clock /\ clock < tick /\
    Linear.find_var (Linear.svarmap St) w s u = None /\
    T = (clock,ct)::(idx,ci)::(b,cb)::memory (frame_at a V start true) /\
    NativeKernelLinearMembers.moved a L V /\ NativeKernelLinear.level_at V a r /\
    NativeKernelLinear.builder_at T a ds limits G r (indexed_state St w s u) /\
    fetch T (at_cell idx) = Some (V_index ix) /\ fetch T (at_cell clock) = Some (enc_of_term u) /\
    fetch U ty = Some (type_value w s) /\ lookup (S h) T = Some (Cell 0 (enc_expression [] 0)) /\
    exists origin, division_guard cache_start i init es z a (map division_row (Linear.sdivs St),Linear.svarmap (indexed_state St w s u)) origin /\
    exists resume stamp fields cs,
      bound_continues a tick ty bound resume /\ lookup a U = Some (Cell stamp (around fields cs)) /\
      indexed_along origin i init es z a U tau own resume (Automatic tick :: J) fields
        (index_limits ix w s stamp cs) (fun last => stored_terms last (S h) []).

Definition temporary_limits i init es z own a p k K L f w s u ds limits G r St h :=
  exists b, guarded_limits None i init es z own a (temporary p (S f)) (S (S f))
    (short_stack (S (S f)) (singleton_stack f k K)) (factor_cell L f u) b w s u ds limits G r St h.

Definition quotient_limits i init es z own a p k K L f w s x y ds limits G r St h :=
  temporary_limits i init es z own a p k K L f w s (quotient w s x y) ds limits G r St h.

Lemma registered_limits_in_run : forall (cache_start : option nat) i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall own arg c top L H b w s u ds limits G r St h F,
  let N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a H c true) in
  factor_declaration i init es (expression_stack h F) ->
  a < h -> S h < c -> root (type_ref arg) <> a -> root (type_ref arg) < c ->
  lookup (S h) L = Some (Cell 0 (enc_expression [] 0)) ->
  took_level a L (S r) H -> S (S c) <= b -> fetch N (type_ref arg) = Some (type_value w s) ->
  Linear.find_var (Linear.svarmap St) w s u = None -> Syntax.int_ty_ok w s = true ->
  guarded_registration cache_start i init es z a own arg c top N b w s u ds limits G r St ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (prior_tree i init es h /\ previous_write i init es) \/ pending_expression i init es z \/
  guarded_limits cache_start i init es z own a arg c top L b w s u ds limits G r St h.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Birth Early Old Diff Young Read Take Later Ty Missing Width
    (idx & xs & test & ok & bad & result & yes & no & Q & clock & tree & T & tau & tick &
     Branch & Last & After & Time & Fits & Get & Size & Push &
     Below & Update & StateT & _ & _ & Index & Term & pre & Guard & [data point] & post & out & live &
     Cut & Beg & Rem & Here & At).
  cbn [snd] in Here. subst point.
  set (stack := Automatic clock :: Automatic idx :: Automatic b :: top) in *.
  set (cv := conversion_branch test ok bad) in *.
  set (body := SSeq (division_selection cv result yes no) SSkip).
  set (cont := after_selected a arg c b final_index idx).
  set (ret := index_exit (after_args arg) c).
  set (ty := type_ref arg) in *.
  set (ix := List.length (Linear.svars St)) in *.
  set (U := (tick,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: T).
  destruct (NativeUnrTableVariableLayout.recorded_layout a _ c r _ b idx (Cell 0 (enc_typed w s u))
    (Cell 0 (V_index (List.length xs))) Q _ clock (Cell 0 (enc_of_term u)) tree (enc_typed w s u)
    (List.length xs) T ltac:(lia) ltac:(lia) Last ltac:(lia) Take Push Update)
    as (V & ct & ci & cb & Layout & _ & _ & Move).
  assert (Level : NativeKernelLinear.level_at V a r).
  { pose proof (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ StateT) as Fuel.
    rewrite Layout in Fuel. unfold NativeKernelLinear.level_at,frame_at in Fuel. cbn [born memory next] in Fuel.
    rewrite !NativeCxxLogic.fetch_there in Fuel by (cbn [root];lia). exact Fuel. }
  pose proof Move as [cl Put].
  assert (CellAt : lookup (S h) T = Some (Cell 0 (enc_expression [] 0))).
  { rewrite Layout. unfold frame_at. cbn [born memory next].
    rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
    rewrite Put,NativeCxxHeapLogic.lookup_update_other by lia.
    exact Read. }
  destruct (declared_in_prefix i init es Ready Ow Fit Earlier Prior pre post h F data out tau own live _ stack
    T tick Cut Birth Beg At CellAt) as [Lost|(slot & tag & Addr & Stored)];[right;now left|].
  rewrite Size in Index.
  destruct (start_bound pre i init es z a idx ix Ready Ow Fit Earlier Prior tau own stack T tick
    (at_cell b) (at_cell (S c)) (RClass 9%positive) ty (factors_ref arg) variable_kind None body cont ret
    (at_cell clock) (S h) [] _ rho op J held mem ltac:(lia) Index Fits ltac:(lia)
    (NativeCxxHeapLogic.fetch_cell _ _ _ _ CellAt) End
    ltac:(exists pre,data,post,out,live;split;[exact Cut|];split;[exact Beg|];split;[exact Rem|];
      split;[exact At|];split;[reflexivity|];exists slot,tag,Leaf;exact (conj Addr (conj Stored eq_refl))))
    as [Done|[Pending|Next]];[now left|right;right;now left|].
  destruct (serve (actual i) (S (S tick)) 0 [Row (i_key T_terms) (i_value T_terms)]) as [err|] eqn:Cost.
  { exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End
      (serve_kind _ _ _ _ _ Cost) Next). }
  assert (Typed : fetch U ty = Some (type_value w s)).
  { change (fetch ((b,Cell 0 (enc_typed w s u)) ::
      memory (frame_at a H c true)) ty = Some (type_value w s)) in Ty.
    unfold U. rewrite Layout. unfold frame_at in Ty |- *. cbn [born memory next] in Ty |- *.
    rewrite !NativeCxxLogic.fetch_there in Ty |- * by (lia).
    unfold fetch in Ty |- *.
    rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Take Diff) in Ty.
    rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
    rewrite Put,NativeCxxHeapLogic.lookup_update_other by lia.
    exact Ty. }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ StateT) as [fields Build].
  assert (Has : fetch U (at_cell a) = Some (VObj C_Builder fields)).
  { unfold U. rewrite NativeCxxLogic.fetch_there by (change (a <> tick);lia). exact Build. }
  assert (Arr : arranged a U).
  { apply arranged_fresh;[lia|]. exact (builder_arranged _ _ _ _ _ _ _ StateT). }
  destruct (index_limits_in_run pre i init es z Ready Ow Fit Earlier Prior tau own stack T tick ix (S h) 0 [] a
    (at_cell idx) (at_cell b) (at_cell (S c)) (RClass 9%positive) ty (factors_ref arg) variable_kind None body
    cont ret (at_cell clock) w s fields rho held mem op J End ltac:(lia) ltac:(lia)
    CellAt Arr Has Typed ltac:(lia) Width Fits Next) as [Done|Bound];[now left|].
  right. right. right.
  exists idx,test,ok,bad,result,yes,no,clock,T,tau,tick,V,ct,ci,cb.
  split;[exact Branch|]. split;[exact Later|]. split;[exact Last|]. split;[exact After|].
  split;[exact Time|]. split;[exact Missing|]. split;[exact Layout|]. split;[exact Move|].
  split;[exact Level|]. split;[exact StateT|]. split;[exact Index|]. split;[exact Term|].
  split;[exact Typed|]. split;[exact CellAt|]. exists pre. exact (conj Guard Bound).
Qed.

Lemma temporary_limits_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall own p k K L f w s u ds limits G r St h F,
  factor_declaration i init es (expression_stack h F) ->
  a < h -> S h < f -> root p <> a -> root p < f ->
  lookup (S h) L = Some (Cell 0 (enc_expression [] 0)) ->
  NativeKernelLinear.builder_at L a ds limits G (S r) St ->
  fits_index (List.length (Linear.svars St)) -> Syntax.int_ty_ok w s = true ->
  temporary_index i init es z own a p k K L f w s u ds limits G r St ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (prior_tree i init es h /\ previous_write i init es) \/ pending_expression i init es z \/
  temporary_limits i init es z own a p k K L f w s u ds limits G r St h.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Birth Early Old Away Young Read Base Fits Width
    (H & b & idx & xs & test & ok & bad & result & yes & no & Q & clock & tree & T & tau & tick &
     Branch & Low & Later & Last & After & Time & Debit & Model & Ty & Missing & Rest).
  set (c := S (S f)) in *.
  set (arg := temporary p (S f)).
  set (top := short_stack c (singleton_stack f k K)).
  assert (Take : took_level a (factor_cell L f u) (S r) (factor_cell H f u)).
  { apply NativeCxxLogic.assign_there;[change (a <> S f);lia|exact Debit]. }
  destruct (registered_limits_in_run None i init es z a Ready Ow Fit Earlier Prior rho held mem op J End
    own arg c top (factor_cell L f u) (factor_cell H f u) b w s u ds limits G r St h F
    Birth Early ltac:(unfold c;lia) Away ltac:(change (root p < c);unfold c;lia)
    ltac:(rewrite NativeCxxHeapLogic.lookup_cons_ne by lia;exact Read)
    Take Later Ty Missing Width
    ltac:(exists idx,xs,test,ok,bad,result,yes,no,Q,clock,tree,T,tau,tick;
      exact (conj Branch (conj Last (conj After (conj Time (conj Fits Rest)))))))
    as [Done|[Lost|[Pending|Limits]]].
  - now left.
  - right;now left.
  - right;right;now left.
  - right;right;right. now exists b.
Qed.

Lemma quotient_limits_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall own p k K L f w s x y ds limits G r St h F,
  factor_declaration i init es (expression_stack h F) ->
  a < h -> S h < f -> root p <> a -> root p < f ->
  lookup (S h) L = Some (Cell 0 (enc_expression [] 0)) ->
  NativeKernelLinear.builder_at L a ds limits G (S r) St ->
  fits_index (List.length (Linear.svars St)) -> Syntax.int_ty_ok w s = true ->
  quotient_index i init es z own a p k K L f w s x y ds limits G r St ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (prior_tree i init es h /\ previous_write i init es) \/ pending_expression i init es z \/
  quotient_limits i init es z own a p k K L f w s x y ds limits G r St h.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros *.
  exact (temporary_limits_in_run _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End
    own p k K L f w s (quotient w s x y) ds limits G r St h F).
Qed.

Definition temporary_refusal_for (allow : exception_kind -> Prop) i init es z own a k K L r :=
  exists tau d answer V, NativeKernelLinearMembers.moved a L V /\ NativeKernelLinear.level_at V a (S r) /\
    failed_as factor_error allow answer /\
    past_result i init es z tau own k K (State V d) answer.
Definition temporary_refusal := temporary_refusal_for NativeCxxLogic.only_allocation.

Lemma normal_temporary : forall start i init es z tau own a k K L f r b cb idx ci clock ct tick cell R d v vec dest,
  let c := S (S f) in let top := short_stack c (singleton_stack f k K) in
  let J := Automatic tick :: Automatic clock :: Automatic idx :: Automatic b :: top in
  let U := (tick,cell)::(clock,ct)::(idx,ci)::(b,cb)::memory (frame_at a R c true) in
  let done := fun v => Leave (Leave (index_exit (fun z => Leave (Return z)) c (CReturn v))) in
  calling (snd z) = Some dest -> a < f -> (Z.of_nat (S r) < 4294967296)%Z ->
  NativeKernelLinearMembers.moved a ((S f,vec)::L) R -> NativeKernelLinear.level_at R a r ->
  result_at start i init es z tau own done J (State U d) (Normal v) ->
  exists W, NativeKernelLinearMembers.moved a L W /\ NativeKernelLinear.level_at W a (S r) /\
    assign false R (NativeKernelLinearRanges.fuel_place a) (V_index (S r)) = Some ((S f,vec)::W) /\
    read_result start i init es z tau own k K (State W d) (Normal v).
Proof.
  intros * End Low Small Moved Level Past.
  destruct Moved as [old Put].
  rewrite NativeCxxHeapLogic.update_cons_ne in Put by lia. subst R.
  destruct (restored_level _ _ _ Level Small) as (V & Up & [cl Save] & Restored).
  rewrite NativeCxxHeapLogic.update_cons_ne,NativeCxxHeapLogic.update_update in Save by lia.
  subst V. exists (update a cl L). split;[now exists cl|]. split.
  - unfold NativeKernelLinear.level_at,fetch in Restored. cbn [root] in Restored.
    now rewrite NativeCxxHeapLogic.lookup_cons_ne in Restored by lia.
  - split;[rewrite <- (fuel_restored _ Small);exact Up|].
    refine (advance_result_at start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End Past _).
    exact (passage_stack (actual i) [] _ _ k K (returned_temporary (actual i) a _ c r _ b cb idx ci
      clock ct tick cell d v (S f) vec ltac:(unfold c;lia) Level Up)).
Qed.

Lemma return_temporary : forall (allow : exception_kind -> Prop) i init es z tau own a k K L f r b cb idx ci clock ct tick cell R d answer vec dest,
  let c := S (S f) in let top := short_stack c (singleton_stack f k K) in
  let J := Automatic tick :: Automatic clock :: Automatic idx :: Automatic b :: top in
  let U := (tick,cell)::(clock,ct)::(idx,ci)::(b,cb)::memory (frame_at a R c true) in
  let done := fun v => Leave (Leave (index_exit (fun z => Leave (Return z)) c (CReturn v))) in
  calling (snd z) = Some dest -> a < f -> (Z.of_nat (S r) < 4294967296)%Z ->
  NativeKernelLinearMembers.moved a ((S f,vec)::L) R -> NativeKernelLinear.level_at R a r ->
  failed_as factor_error allow answer ->
  past_result i init es z tau own done J (State U d) answer ->
  temporary_refusal_for allow i init es z own a k K L r.
Proof.
  intros * End Low Small Moved Level Kind Past.
  destruct answer as [v|err].
  2: { destruct (release_changed_temporary (actual i) a L R c r (S f) vec k K d err
         ltac:(unfold c;lia) ltac:(lia) Small Moved Level) as (V & Keep & Full & Release).
       exists tau,d,(Thrown err),V. split;[exact Keep|]. split;[exact Full|]. split;[exact Kind|].
       refine (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End Past _).
       do 4 apply pass_drop. exact Release. }
  destruct Past as [origin Run].
  destruct (normal_temporary origin i init es z tau own a k K L f r b cb idx ci clock ct tick cell R d v
    vec dest End Low Small Moved Level Run) as (W & Kept & Full & _ & Next).
  exists tau,d,(Normal v),W. exact (conj Kept (conj Full (conj Kind (read_forget _ _ _ _ _ _ _ _ _ _ _ Next)))).
Qed.

Lemma quotient_refusal : forall i init es z own a p k K M n r N tail value L dest,
  let q := quotient_cell (S (S n)) in let F := Automatic q :: division_stack n k K in
  let back := quotient_continuation a p (at_cell (S n)) (RClass 9%positive) (at_cell q) tail (exit_scope n) in
  calling (snd z) = Some dest -> a < n -> (Z.of_nat (S (S r)) < 4294967296)%Z ->
  kernel_function 449 = Some (division_method (guard_stmt (SBlock (SReturnList []))
      SSkip (SSeq variable_declaration tail))) ->
  took_level a M (S (S r)) N ->
  forall v, assign true ((q,Cell 0 v) :: memory (frame_at a N n true))
    (NativeUnrTableBuilder.divisions_field a) value = Some L ->
  temporary_refusal i init es z own a back F L r ->
  exists V, NativeKernelLinearMembers.moved a M V /\ NativeKernelLinear.level_at V a (S (S r)) /\
    failed_definition i init es z own k K V.
Proof.
  intros * End Low Small Decl Put v Write (tau & d & answer & V & Moved & Level & Kind & Failed).
  assert (Late : a < q) by (unfold q,quotient_cell,arg_cell;lia).
  destruct Kind as [(err & -> & Error)|(e & -> & Allocated)].
  - destruct (NativeUnrTablePathRemainderText.checked_site a p n back
      (ex_intro _ tail (conj Decl eq_refl))) as (rest & _ & Eq).
    rewrite Eq in Failed.
    refine (finish_insert_after NativeCxxLogic.only_allocation i init es z tau own a k K M n (S r) N q v value L V
      (rejection_clock d err) (rejected_type (actual i) d err) dest End Low Late Small Put Write Moved Level _ _).
    + exact (rejected_type_result _ _ _ Error).
    + refine (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Failed _).
      exact (NativeUnrTablePathRemainderText.quotient_rejected _ a p n rest d V F err Error).
  - refine (release_insert_after NativeCxxLogic.only_allocation i init es z tau own a k K M n (S r) N q v value L V d e dest End Low Late Small
      Put Write Moved Level Allocated _).
    destruct Failed as (pre & x & post & out & live & Steps). now exists pre,x,post,out,live.
Qed.

Definition registered_choice (cache_start : option nat) i init es z own a arg start top L b w s u fs ds limits G r St :=
  exists idx test ok bad result yes no clock tau tick R ct ci cb m,
    let ty := type_ref arg in let ix := List.length (Linear.svars St) in
    let J := Automatic clock :: Automatic idx :: Automatic b :: top in
    let cv := conversion_branch test ok bad in
    let cont := after_selected a arg start b final_index idx in let ret := index_exit (after_args arg) start in
    let cell := Cell 1 (enc_expression [(ix,1%Z)] 0) in
    let N := (tick,cell)::(clock,ct)::(idx,ci)::(b,cb)::memory (frame_at a R start true) in
    let B := Automatic tick :: J in
    let V := NativeKernelLinearVariable.variable_registered St w s u in
    let rows := (map division_row (Linear.sdivs St),Linear.svarmap (indexed_state St w s u)) in
    let cmd := select_code a (at_cell idx) (at_cell b) (at_cell (S start)) (RClass 9%positive)
      ty (factors_ref arg) (at_cell clock) (at_cell tick) variable_kind None cv result yes no
      (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v))) in
    kernel_function 443 = Some (variable_method (SSeq find_stmt
      (index_code (SSeq (division_selection cv result yes no) final_index)))) /\
    S (S start) <= b /\ b < idx /\ idx < clock /\ clock < tick /\ tick < m /\
    NativeKernelLinearMembers.moved a L R /\ NativeKernelLinear.level_at R a r /\
    ((exists answer, failed_as factor_error NativeCxxLogic.only_allocation answer /\
        guarded_result cache_start i init es z a rows tau own (fun v => Leave (Leave (ret (CReturn v)))) B (State N m) answer) \/
     (NativeKernelLinear.builder_at N a ds limits G r V /\
      fetch N (at_cell idx) = Some (V_index ix) /\ fetch N (at_cell clock) = Some (enc_of_term u) /\
      fetch N (factors_ref arg) = Some (factor_vector fs) /\ fetch N ty = Some (type_value w s) /\
      guarded_result cache_start i init es z a rows tau own (fun _ => cmd) B (State N m) (Normal (accepted VUnit)))).

Lemma select_registered_in_run : forall (cache_start : option nat) i init es z own a arg c top L b w s u fs ds limits G r St h dest,
  calling (snd z) = Some dest -> a < c -> root (type_ref arg) <> a ->
  root (factors_ref arg) <> a -> root (factors_ref arg) < c ->
  fetch L (factors_ref arg) = Some (factor_vector fs) ->
  fits_index (List.length (Linear.svars St)) -> Syntax.int_ty_ok w s = true ->
  guarded_limits cache_start i init es z own a arg c top L b w s u ds limits G r St h ->
  registered_choice cache_start i init es z own a arg c top L b w s u fs ds limits G r St.
Proof.
  intros * End Low Away Diff Old Arg Fits Width
    (idx & test & ok & bad & result & yes & no & clock & T & tau & tick & V & ct & ci & cb &
     Branch & Later & Last & After & Time & Missing & Layout & Move & Level & StateT & Index & Term &
     Typed & CellAt & origin & Guard & resume & stamp & H & cs & Resume & Get & N & m & res & pre & entry & post &
     out & live & Flow & Cut & Beg & Rem & Place & At & Reply & Retained & tag & list & Change & Written).
  set (J := Automatic clock :: Automatic idx :: Automatic b :: top) in *.
  set (cv := conversion_branch test ok bad) in *.
  set (cont := after_selected a arg c b final_index idx) in *.
  set (ret := index_exit (after_args arg) c) in *.
  set (ty := type_ref arg) in *.
  set (ix := List.length (Linear.svars St)) in *.
  set (cell := Cell 1 (enc_expression [(ix,1%Z)] 0)) in *.
  set (U := (tick,cell)::T) in *.
  set (B := Automatic tick :: J) in *.
  set (R := update a (Cell tag (around H list)) V).
  assert (GetV : lookup a V = Some (Cell stamp (around H cs))).
  { unfold U in Get. rewrite Layout in Get. unfold frame_at in Get. cbn [born memory next] in Get.
    now rewrite !NativeCxxHeapLogic.lookup_cons_ne in Get by lia. }
  assert (New : N = (tick,cell)::(clock,ct)::(idx,ci)::(b,cb)::memory (frame_at a R c true)).
  { rewrite Change. unfold U. rewrite Layout. unfold frame_at. cbn [born memory next].
    now rewrite !NativeCxxHeapLogic.update_cons_ne by lia. }
  assert (More : NativeKernelLinearMembers.moved a L R)
    by (apply NativeKernelLinearMembers.moved_step;exact Move).
  assert (Fuel : NativeKernelLinear.level_at R a r).
  { destruct (completed_view a H stamp cs V 0 (State R 0) GetV
      (ex_intro _ tag (ex_intro _ list (conj eq_refl (le_n 0))))) as (_ & _ & _ & Same & _).
    exact (level_field _ _ _ _ Same Level). }
  set (rows := (map division_row (Linear.sdivs St),Linear.svarmap (indexed_state St w s u))).
  assert (Past : guarded_result cache_start i init es z a rows tau own resume B (State N m) (Normal res)).
  { exists pre. split;[exact (guard_terms cache_start _ _ _ _ _ _ _ _ Guard Flow)|].
    exists entry,post,out,live. exact (conj Cut (conj Beg (conj Rem (conj Place At)))). }
  set (done := fun v => Leave (Leave (ret (CReturn v)))).
  assert (Active : tick < m).
  { rewrite New in At. exact (running_below _ _ _ _ _ _ _ _ At _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
  destruct (resume_after_bound a (at_cell idx) (at_cell b) (at_cell (S c)) (RClass 9%positive)
    ty (factors_ref arg) cv result yes no SSkip cont ret clock tick resume Resume (actual i) B N m) as [Next Fail].
  destruct Reply as [->|(msg & -> & Kind)].
  2: { set (err := NativeKernelSubtractDiagnostic.malformed msg) in *.
       assert (Error : NativeKernelInterface.core_error err) by (exists 6%Z,msg;split;[lia|reflexivity]).
       exists idx,test,ok,bad,result,yes,no,clock,tau,tick,R,ct,ci,cb,(after err (S m)).
       split;[exact Branch|]. split;[exact Later|]. split;[exact Last|]. split;[exact After|].
       split;[exact Time|]. split;[unfold after;destruct (owns_storage err);lia|].
       split;[exact More|]. split;[exact Fuel|]. left. exists (refused_index (actual i) m err).
       split;[exact (index_refused _ _ _ Error)|]. fold ix cell. rewrite <- New.
       exact (guarded_advance cache_start _ _ _ _ _ _ _ _ _ _ _ _ _ done _ _ _ _ _ End Past (Fail err Error)). }
  specialize (Written eq_refl).
  set (St' := NativeKernelLinearVariable.variable_registered St w s u).
  assert (Built : NativeKernelLinear.builder_at N a ds limits G r St').
  { pose proof (NativeUnrTableBuildPrefix.builder_above _ _ _ _ _ _ _ tick cell StateT ltac:(lia)) as Single.
    rewrite Change. destruct w as [|w].
    - destruct Written as [-> ->]. rewrite (NativeUnrTableSites.update_same _ _ _ Get). exact Single.
    - exact (model_at_index _ _ _ _ _ _ _ _ _ _ Single Fits stamp H cs tag list Get
        (NativeKernelLinearConstraints.type_machine _ _ Width ltac:(discriminate)) Written). }
  assert (Keep : forall l, root l <> a -> fetch N l = fetch U l).
  { intros l Other. unfold fetch. rewrite Change. now rewrite NativeCxxHeapLogic.lookup_update_other by exact Other. }
  assert (Returned : fetch N (at_cell idx) = Some (V_index ix)).
  { rewrite Keep by (change (idx <> a);lia). unfold U,cell.
    now rewrite NativeCxxLogic.fetch_there by (change (idx <> tick);lia). }
  assert (Local : fetch N (at_cell clock) = Some (enc_of_term u)).
  { rewrite Keep by (change (clock <> a);lia). unfold U,cell.
    now rewrite NativeCxxLogic.fetch_there by (change (clock <> tick);lia). }
  assert (Facts : fetch N (factors_ref arg) = Some (factor_vector fs)).
  { rewrite New. unfold frame_at,fetch. cbn [born memory next].
    rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
    destruct More as [cl Put]. rewrite Put,NativeCxxHeapLogic.lookup_update_other by exact Diff.
    exact Arg. }
  assert (TypeAt : fetch N ty = Some (type_value w s)) by (now rewrite Keep by exact Away).
  exists idx,test,ok,bad,result,yes,no,clock,tau,tick,R,ct,ci,cb,(S m).
  split;[exact Branch|]. split;[exact Later|]. split;[exact Last|]. split;[exact After|].
  split;[exact Time|]. split;[lia|]. split;[exact More|]. split;[exact Fuel|].
  right. fold ix cell. rewrite <- New. split;[exact Built|]. split;[exact Returned|]. split;[exact Local|].
  split;[exact Facts|]. split;[exact TypeAt|].
  eapply (guarded_advance cache_start);[exact End|exact Past|exact Next].
Qed.

Definition temporary_selected i init es z own a p k K L f w s u ds limits G r St :=
  exists b idx test ok bad result yes no clock tau tick R ct ci cb m,
    let start := S (S f) in let top := short_stack start (singleton_stack f k K) in
    let arg := temporary p (S f) in
    let ty := type_ref arg in let ix := List.length (Linear.svars St) in
    let J := Automatic clock :: Automatic idx :: Automatic b :: top in
    let cv := conversion_branch test ok bad in
    let cont := after_selected a arg start b final_index idx in let ret := index_exit (after_args arg) start in
    let cell := Cell 1 (enc_expression [(ix,1%Z)] 0) in
    let N := (tick,cell)::(clock,ct)::(idx,ci)::(b,cb)::memory (frame_at a R start true) in
    let B := Automatic tick :: J in
    let V := NativeKernelLinearVariable.variable_registered St w s u in
    kernel_function 443 = Some (variable_method (SSeq find_stmt
      (index_code (SSeq (division_selection cv result yes no) final_index)))) /\
    S (S start) <= b /\ b < idx /\ idx < clock /\ clock < tick /\ tick < m /\
    NativeKernelLinearMembers.moved a (factor_cell L f u) R /\
    NativeKernelLinear.level_at R a (S r) /\
    NativeKernelLinear.builder_at N a ds limits G (S r) V /\
    fetch N (at_cell idx) = Some (V_index ix) /\ fetch N (at_cell clock) = Some (enc_of_term u) /\
    exists anchor, division_guard None i init es z a (map division_row (Linear.sdivs St),Linear.svarmap (indexed_state St w s u)) anchor /\
      nested_entry anchor i init es z tau own B N m a ix (at_cell idx) (at_cell b) (at_cell (S start))
      (RClass 9%positive) ty (factors_ref arg) clock (at_cell tick) variable_kind None
      test ok bad result yes no (fun env => run_statement variable_kind None env SSkip cont)
      (fun v => Leave (Leave (ret v))) w s [u] ds limits G r V.

Definition quotient_selected i init es z own a p k K L f w s x y ds limits G r St :=
  temporary_selected i init es z own a p k K L f w s (quotient w s x y) ds limits G r St.

Lemma select_temporary_in_run : forall i init es z own a p k K L f w s u ds limits G r St h dest,
  branch w s [u] <> Direct ->
  calling (snd z) = Some dest -> a < f -> root p <> a ->
  NativeUnrBufferHost.whole own (at_cell (S f)) = false ->
  fits_index (List.length (Linear.svars St)) -> Syntax.int_ty_ok w s = true ->
  (Z.of_nat (S (S r)) < 4294967296)%Z ->
  temporary_limits i init es z own a p k K L f w s u ds limits G (S r) St h ->
  temporary_refusal i init es z own a k K L (S r) \/
  temporary_selected i init es z own a p k K L f w s u ds limits G r St.
Proof.
  intros * Nested End Low Away Clean Fits Width Small (b & Limits).
  set (c := S (S f)).
  set (top := short_stack c (singleton_stack f k K)).
  set (arg := temporary p (S f)).
  destruct (select_registered_in_run None i init es z own a arg c top (factor_cell L f u) b w s u [u]
      ds limits G (S r) St h dest End ltac:(unfold c;lia) Away ltac:(change (S f <> a);lia)
      ltac:(change (S f < c);unfold c;lia) (NativeCxxLogic.fetch_here _ _ _ [] _) Fits Width Limits)
    as (idx & test & ok & bad & result & yes & no & clock & tau & tick & R & ct & ci & cb & m &
        Branch & Later & Last & After & Time & Active & More & Fuel &
        [(answer & Bad & Result)|(Built & Returned & Local & Arg & TypeAt & anchor & Guard & Actual)]).
  { left. exact (return_temporary NativeCxxLogic.only_allocation i init es z tau own a k K L f (S r)
       b cb idx ci clock ct tick _ R m answer (Cell 0 (single_factor u)) dest End Low Small More Fuel Bad
       (guarded_forget None _ _ _ _ _ _ _ _ _ _ _ _ Result)). }
  right.
  set (J := Automatic clock :: Automatic idx :: Automatic b :: top).
  set (cv := conversion_branch test ok bad).
  set (cont := after_selected a arg c b final_index idx).
  set (ret := index_exit (after_args arg) c).
  set (ty := type_ref arg).
  set (ix := List.length (Linear.svars St)).
  set (cell := Cell 1 (enc_expression [(ix,1%Z)] 0)).
  set (N := (tick,cell)::(clock,ct)::(idx,ci)::(b,cb)::memory (frame_at a R c true)).
  set (B := Automatic tick :: J).
  set (St' := NativeKernelLinearVariable.variable_registered St w s u).
  exists b,idx,test,ok,bad,result,yes,no,clock,tau,tick,R,ct,ci,cb,m.
  split;[exact Branch|]. split;[exact Later|]. split;[exact Last|]. split;[exact After|].
  split;[exact Time|]. split;[exact Active|]. split;[exact More|]. split;[exact Fuel|].
  split;[exact Built|]. split;[exact Returned|]. split;[exact Local|].
  exists anchor. split;[exact Guard|].
  refine (nested_at anchor i init es z tau own B N m a ix (at_cell idx) (at_cell b)
    (at_cell (S c)) (RClass 9%positive) ty (factors_ref arg) clock (at_cell tick) variable_kind None
    test ok bad result yes no (fun env => run_statement variable_kind None env SSkip cont)
    (fun v => Leave (Leave (ret v))) w s [u] ds limits G r St' dest End Clean Built Local Arg
    Returned Fits TypeAt Nested Actual).
Qed.

Lemma select_quotient_in_run : forall i init es z own a p k K L f w s x y ds limits G r St h dest,
  calling (snd z) = Some dest -> a < f -> root p <> a ->
  NativeUnrBufferHost.whole own (at_cell (S f)) = false ->
  fits_index (List.length (Linear.svars St)) -> Syntax.int_ty_ok w s = true ->
  (Z.of_nat (S (S r)) < 4294967296)%Z ->
  quotient_limits i init es z own a p k K L f w s x y ds limits G (S r) St h ->
  temporary_refusal i init es z own a k K L (S r) \/
  quotient_selected i init es z own a p k K L f w s x y ds limits G r St.
Proof.
  intros *.
  refine (select_temporary_in_run i init es z own a p k K L f w s (quotient w s x y)
    ds limits G r St h dest _).
  unfold quotient,branch. rewrite Nat.eqb_refl,Bool.eqb_reflx. discriminate.
Qed.

Definition limited_quotient i init es z own a p k K M n w s x y ds limits G r St h :=
  let V := Linear.with_div St w s (quotient w s x y) in
  quotient_stage own a p k K M n w s x y ds limits G r St (fun back F L f =>
    (exists tau d ix, Linear.find_var (Linear.svarmap V) w s (quotient w s x y) = Some ix /\
      guarded_result None i init es z a (map division_row (Linear.sdivs V),Linear.svarmap V) tau own back F (State L d) (Normal (as_index ix))) \/
    quotient_index i init es z own a p back F L f w s x y ds limits G r V /\
    ((prior_tree i init es h /\ previous_write i init es) \/ pending_expression i init es z \/
      match r with
      | 0 => quotient_limits i init es z own a p back F L f w s x y ds limits G 0 V h
      | S fuel => quotient_limits i init es z own a p back F L f w s x y ds limits G (S fuel) V h /\
          quotient_selected i init es z own a p back F L f w s x y ds limits G fuel V
      end)).

Lemma limited_quotient_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall own p k K M n w s x y ds limits G r St h stack,
  factor_declaration i init es (expression_stack h stack) ->
  a < h -> S h < n -> root p <> a -> root p < n ->
  lookup (S h) M = Some (Cell 0 (enc_expression [] 0)) ->
  NativeKernelLinear.builder_at M a ds limits G (S (S r)) St ->
  Syntax.int_ty_ok w s = true -> fits_index (List.length (Linear.svars St)) ->
  after_quotient_search i init es z own a p k K M n w s x y ds limits G r St ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (exists V, NativeKernelLinearMembers.moved a M V /\ NativeKernelLinear.level_at V a (S (S r)) /\
    failed_definition i init es z own k K V) \/
  limited_quotient i init es z own a p k K M n w s x y ds limits G r St h.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Birth Early Old Away Young Read Base Width Room
    (N & L & tail & f & Decl & Put & Write & New & Get & LateAt & Fresh & Clean & Progress).
  set (j := next (frame_at a N n true)) in *.
  set (q := at_cell (quotient_cell j)) in *.
  set (F := Automatic (quotient_cell j) :: division_stack n k K) in *.
  set (back := quotient_continuation a p (at_cell (S n)) (RClass 9%positive) q tail (exit_scope n)) in *.
  destruct Progress as [Hit|Miss].
  { right. right. exists N,L,tail,f.
    exact (conj Decl (conj Put (conj Write (conj New (conj Get (conj LateAt (conj Fresh (conj Clean (or_introl Hit))))))))). }
  assert (Late : n < quotient_cell j) by
    (change (n < quotient_cell (S (S n)));unfold quotient_cell,arg_cell;lia).
  assert (Here : lookup (S h) L = Some (Cell 0 (enc_expression [] 0))).
  { rewrite (division_cell_kept M N a n (S r) L (S h) w s x y _ ltac:(lia) Old Put Write). exact Read. }
  destruct (quotient_limits_in_run _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End
    own p back F L f w s x y ds limits G r _ h stack Birth Early ltac:(lia) Away ltac:(lia)
    Here (proj2 New) Room Width Miss)
    as [Done|[Lost|[Pending|Bounds]]].
  1: now left.
  3: destruct r as [|r].
  4: destruct (select_quotient_in_run i init es z own a p back F L f w s x y ds limits G r
           (Linear.with_div St w s (quotient w s x y)) h _ End Fresh Away Clean Room Width (proj1 (proj2 (nested_debit _ _ _ _ _ _ _ (proj2 New)))) Bounds)
    as [Bad|Selected].
  4: { right. left. exact (quotient_refusal i init es z own a p k K M n (S r) N tail _ L _
         End ltac:(lia) (proj1 (proj2 (nested_debit _ _ _ _ _ _ _ Base))) Decl Put _ Write Bad). }
  all: right;right;exists N,L,tail,f;split;[exact Decl|];split;[exact Put|];split;[exact Write|];
    split;[exact New|];split;[exact Get|];split;[exact LateAt|];split;[exact Fresh|];split;[exact Clean|];right;split;[exact Miss|].
  - now left.
  - right. now left.
  - right. now right.
  - right. right. now split.
Qed.

Definition temporary_return i init es z own a k K L w s u ds limits G r St :=
  exists picks d V,
    NativeKernelLinearMembers.moved a L V /\
    NativeKernelLinear.builder_at V a ds limits G (S (S r))
      (NativeKernelLinearVariable.variable_registered St w s u) /\
    guarded_result None i init es z a (map division_row (Linear.sdivs St),Linear.svarmap (indexed_state St w s u)) picks own k K (State V d) (Normal (as_index (List.length (Linear.svars St)))).

Definition quotient_return i init es z own a k K L w s x y ds limits G r St :=
  temporary_return i init es z own a k K L w s (quotient w s x y) ds limits G r St.

Lemma division_variable_back : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own p k K L f w s o x y ds limits G r St,
  let u := Syntax.Prim o w s [x;y] in
  (o = Syntax.OQuot \/ o = Syntax.ORem) ->
  a < f -> NativeKernelLinear.builder_at L a ds limits G (S (S r)) St ->
  Linear.sdivs St = [quotient_key w s x y] -> division_table_at [quotient_key w s x y] ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  temporary_selected i init es z own a p k K L f w s u ds limits G r St ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/

  temporary_return i init es z own a k K L w s u ds limits G r St.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Ops Low Base Single Header Width X Y
    (b & idx & test & ok & bad & result & yes & no & clock & tau & tick & R & ct & ci & cb & m &
     Branch & Later & Last & After & Time & Active & Move & Level & Model & Index & Term & Nested).
  set (c := S (S f)) in *.
  set (top := short_stack c (singleton_stack f k K)) in *.
  set (ix := List.length (Linear.svars St)) in *.
  set (cell := Cell 1 (enc_expression [(ix,1%Z)] 0)) in *.
  set (N := (tick,cell)::(clock,ct)::(idx,ci)::(b,cb)::memory (frame_at a R c true)) in *.
  set (B := Automatic tick :: Automatic clock :: Automatic idx :: Automatic b :: top) in *.
  set (V := NativeKernelLinearVariable.variable_registered St w s u) in *.
  set (finish := fun v => Leave (Return v)).
  set (ty := NativeCxxValue.member p F_type).
  set (q := at_cell (S f)).
  set (resume := definition_resume true a ty q finish c b idx clock tick m).
  destruct (variable_branches _ _ _ _ _ _ Branch) as (-> & -> & -> & -> & -> & ->).
  destruct Nested as (anchor & Guard & cl & Look & Apart & New & Entered).
  assert (Which : branch w s [u] = Divide o x y).
  { unfold branch,u. destruct Ops as [->| ->];now rewrite Nat.eqb_refl,Bool.eqb_reflx. }
  rewrite Which in Entered.
  set (ptr := prim_at (at_cell clock) (generation cl)) in *.
  set (H := (m,Cell 0 (VPtr (Some ptr)))::N) in *.
  set (n := selector_clock m o) in *.
  set (F := Automatic m :: B) in *.
  assert (Early : a < n) by (destruct Ops as [->| ->];unfold n,selector_clock,c in *;cbn;lia).
  assert (Known : Linear.sdivs V = [quotient_key w s x y]) by (destruct w;exact Single).
  assert (Outcome : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
     exists picks d, guarded_result None i init es z a (map division_row (Linear.sdivs St),Linear.svarmap (indexed_state St w s u)) picks own resume F (State H d) (Normal (accepted VUnit))).
  { destruct (quotient_again anchor i init es z tau own a ptr resume F H n o w s x y ds limits G r V _
      Header End New Early Known Width X Y Entered) as [(who & clk0 & err & Kind & Failed)|Request].
    - exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End Kind Failed).
    - assert (Keys : Linear.svarmap V = Linear.svarmap (indexed_state St w s u)) by (destruct w;reflexivity).
      rewrite Single,<- Keys in Guard |- *. exact (repeat_guard_in_run i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
        anchor tau own ptr resume F H n w s x y ds limits G r V New Early ltac:(intros;discriminate) (conj Guard Request)). }
  pose proof (proj1 (proj2 (nested_debit _ _ _ _ _ _ _ Base))) as Small.
  destruct Outcome as [Done|(picks & d & Returned)];[now left|right].
  destruct Returned as (entry & Seen & Run).
  assert (Finished : read_result entry i init es z picks own
      (fun v => Leave (Leave (index_exit finish c (CReturn v)))) B (State N (S d)) (Normal (as_index ix))).
  { refine (advance_result_at entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End Run _).
    exact (defined_success (actual i) true a ty q finish c b idx clock tick m
      (Cell 0 (VPtr (Some ptr))) N d B ix Index). }
  destruct Finished as (atEnd & Ending & Completed).
  destruct (normal_temporary atEnd i init es z picks own a k K L f (S r) b cb idx ci clock ct tick cell R
    (S d) (as_index ix) (Cell 0 (single_factor u)) _ End Low Small Move Level
    Completed) as (W & Kept & Full & Up & Back).
  exists picks,(S d),W. split;[exact Kept|]. split;[|exact (guarded_read None _ _ _ _ _ _ _ _ _ _ _ _ _ (guard_reads None _ _ _ _ _ _ _ _ Seen Ending) Back)].
  assert (Old : a < c) by (unfold c;lia).
  unfold N,frame_at in Model. cbn [born memory next] in Model.
  do 5 (apply NativeKernelLinearConstraints.builder_at_pop in Model;[|lia]).
  pose proof (proj2 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Base))) as Bound.
  pose proof (proj1 (NativeKernelLinearRanges.builder_fuel_set _ _ _ _ _ _ _ _ _ Model Bound Up)) as Restored.
  exact (NativeKernelLinearConstraints.builder_at_pop _ _ _ _ _ _ _ _ _ Restored ltac:(lia)).
Qed.

Lemma quotient_back_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own p k K L f w s x y ds limits G r St,
  a < f -> NativeKernelLinear.builder_at L a ds limits G (S (S r)) St ->
  Linear.sdivs St = [quotient_key w s x y] -> division_table_at [quotient_key w s x y] ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  quotient_selected i init es z own a p k K L f w s x y ds limits G r St ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/

  quotient_return i init es z own a k K L w s x y ds limits G r St.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros *.
  exact (division_variable_back _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    own p k K L f w s Syntax.OQuot x y ds limits G r St (or_introl eq_refl)).
Qed.

Definition variable_choice St w s u :=
  match Linear.find_var (Linear.svarmap St) w s u with
  | Some ix => (St,ix)
  | None => (NativeKernelLinearVariable.variable_registered St w s u,List.length (Linear.svars St))
  end.

Definition quotient_choice St w s x y :=
  let u := quotient w s x y in variable_choice (Linear.with_div St w s u) w s u.

(* A second lookup of the same division cannot recursively register it
   again. Lookup and registration both return to the original caller,
   with all changes confined to the Builder cell. *)
Lemma division_variable_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own p k K L f w s o x y ds limits G r St h stack,
  let u := Syntax.Prim o w s [x;y] in
  let chosen := variable_choice St w s u in
  let ty := NativeCxxValue.member p F_type in
  let cmd := Invoke 443 [RLoc (at_cell a);RLoc ty;RVal (single_factor u)] k in
  (o = Syntax.OQuot \/ o = Syntax.ORem) ->
  factor_declaration i init es (expression_stack h stack) ->
  a < h -> S h < f -> root p <> a -> root p < f ->
  lookup (S h) L = Some (Cell 0 (enc_expression [] 0)) ->
  NativeKernelLinear.builder_at L a ds limits G (S (S r)) St ->
  fetch L ty = Some (type_value w s) ->
  fits_index (List.length (Linear.svars St)) -> Syntax.int_ty_ok w s = true ->
  NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  Linear.sdivs St = [quotient_key w s x y] -> division_table_at [quotient_key w s x y] ->
  guarded_result None i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) tau own (fun _ => cmd) K (State L (S f)) (Normal (RVal VUnit)) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (prior_tree i init es h /\ previous_write i init es) \/ pending_expression i init es z \/
  temporary_refusal i init es z own a k K L (S r) \/
  exists picks d W,
    NativeKernelLinearMembers.moved a L W /\
    NativeKernelLinear.builder_at W a ds limits G (S (S r)) (fst chosen) /\
    guarded_result None i init es z a (map division_row (Linear.sdivs St),Linear.svarmap (fst chosen)) picks own k K (State W d) (Normal (as_index (snd chosen))).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path.
  intros * Ops Birth Early Old Away Young Read Base TypeAt Room Width X Y Single Header Past.
  assert (Low : a < f) by lia.
  assert (Valid : NativeKernelLinearValues.key_fits (w,s,u)) by
    exact (quotient_fits _ _ _ _ Width X Y).
  pose proof (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Base) as Same.
  destruct (render_temporary i init es z tau own a p k K L f w s u ds limits G (S r) St
    (RVal VUnit) _ End Low Away Base TypeAt Past)
    as (rest & D & ret & Clean & Site & Call & Take & Model & Ty & Got & Render).
  destruct (temporary_search _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    tau own p k K L f w s o x y ds limits G (S r) St rest D ret Low Valid Base Clean Site Call
    Take Model Ty Got Render)
    as [Done|Progress].
  1: now left.
  destruct (temporary_registered _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    own p k K L f w s u ds limits G (S r) St Base Room Width Valid Progress)
    as [Done|[(picks & d & ix & Found & Back)|Miss]].
  1: now left.
  { do 4 right. unfold chosen,variable_choice. rewrite Found.
    exists picks,d,L. exact (conj Same (conj Base Back)). }
  destruct (temporary_limits_in_run _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End
    own p k K L f w s u ds limits G (S r) St h stack Birth Early Old Away Young Read Base Room Width Miss)
    as [Done|[Lost|[Pending|Bounds]]].
  1: now left.
  1: do 1 right;now left.
  1: do 2 right;now left.
  assert (Nested : branch w s [u] <> Direct).
  { unfold branch,u. destruct Ops as [->| ->];rewrite Nat.eqb_refl,Bool.eqb_reflx;discriminate. }
  destruct (select_temporary_in_run i init es z own a p k K L f w s u ds limits G r St h _
    Nested End Low Away Clean Room Width (proj1 (proj2 (nested_debit _ _ _ _ _ _ _ Base))) Bounds)
    as [Bad|Selected];[do 3 right;now left|].
  destruct (division_variable_back _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    own p k K L f w s o x y ds limits G r St Ops Low Base Single Header Width X Y Selected)
    as [Done|Returned];[now left|].
  destruct Bounds as (b & idx & test & ok & bad & result & yes & no & clock & T & tau' & tick &
    V & ct & ci & cb & _ & _ & _ & _ & _ & Absent & _).
  do 4 right. unfold chosen,variable_choice. rewrite Absent. destruct w;exact Returned.
Qed.

Definition completed_quotient i init es z own a p k K M n w s x y ds limits G r St :=
  let chosen := quotient_choice St w s x y in
  quotient_stage own a p k K M n w s x y ds limits G (S r) St (fun back F L _ =>
    exists picks d W,
      NativeKernelLinearMembers.moved a L W /\
      NativeKernelLinear.builder_at W a ds limits G (S (S r)) (fst chosen) /\
      guarded_result None i init es z a (map division_row (Linear.sdivs (fst chosen)),Linear.svarmap (fst chosen)) picks own back F (State W d) (Normal (as_index (snd chosen)))).

Lemma complete_quotient_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own p k K M n w s x y ds limits G r St h,
  a < n -> NativeKernelLinear.builder_at M a ds limits G (S (S (S r))) St ->
  Linear.sdivs St = [] -> division_table_at [quotient_key w s x y] ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  limited_quotient i init es z own a p k K M n w s x y ds limits G (S r) St h ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/

  (prior_tree i init es h /\ previous_write i init es) \/ pending_expression i init es z \/
  completed_quotient i init es z own a p k K M n w s x y ds limits G r St.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Low Base Empty Header Width X Y
    (N & L & tail & f & Decl & Put & Write & New & Get & LateAt & Fresh & Clean & Progress).
  set (j := next (frame_at a N n true)) in *.
  set (q := at_cell (quotient_cell j)) in *.
  set (F := Automatic (quotient_cell j) :: division_stack n k K) in *.
  set (back := quotient_continuation a p (at_cell (S n)) (RClass 9%positive) q tail (exit_scope n)) in *.
  set (u := quotient w s x y) in *.
  set (V := Linear.with_div St w s u) in *.
  destruct Progress as [(picks & d & ix & Found & At)|(Miss & [Lost|[Pending|[Paid Selected]]])].
  - do 3 right. unfold completed_quotient,quotient_choice,variable_choice. cbv zeta. fold u V. fold u in Found. rewrite Found.
    exists N,L,tail,f. split;[exact Decl|]. split;[exact Put|]. split;[exact Write|]. split;[exact New|].
    split;[exact Get|]. split;[exact LateAt|]. split;[exact Fresh|]. split;[exact Clean|].
    exists picks,d,L. exact (conj (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ (proj2 New))
      (conj (proj2 New) At)).
  - do 1 right. now left.
  - do 2 right. now left.
  - assert (Single : Linear.sdivs V = [quotient_key w s x y]).
    { change (Linear.sdivs St ++ [(w,s,u)] = [quotient_key w s x y]). now rewrite Empty. }
    destruct (quotient_back_in_run i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
      own p back F L f w s x y ds limits G r V Fresh (proj2 New) Single Header Width X Y Selected)
      as [Done|Returned];[now left|].
    do 3 right.
    destruct Paid as (b' & idx' & test' & ok' & bad' & result' & yes' & no' & clock' & T & tau' & tick' &
      V' & ct' & ci' & cb' & _ & _ & _ & _ & _ & Absent & _).
    unfold completed_quotient,quotient_choice,variable_choice. cbv zeta. fold u V. fold u V in Absent. rewrite Absent.
    exists N,L,tail,f. split;[exact Decl|]. split;[exact Put|]. split;[exact Write|]. split;[exact New|].
    split;[exact Get|]. split;[exact LateAt|]. split;[exact Fresh|]. split;[exact Clean|].
    destruct w;exact Returned.
Qed.

Import NativeUnrTablePathRemainderText.

Definition remainder_start i init es z own a p k K M n w s x y ds limits G r St :=
  let chosen := quotient_choice St w s x y in
  quotient_stage own a p k K M n w s x y ds limits G (S r) St (fun back F L _ =>
    exists picks d W rest,
      let v := VInt (KU 32) (NativeCxxInteger.convert (KU 32) (Z.of_nat (snd chosen))) in
      let H := quotient_store W d v in let J := Automatic d :: F in
      let t := NativeUnrTableFactory.return_slot (S (remainder_order d)) in
      remainder_site rest /\ back = checked_callback a p n rest /\
      NativeKernelLinearMembers.moved a L W /\ a < d /\ root p < d /\ n < d /\
      NativeKernelLinear.builder_at W a ds limits G (S (S r)) (fst chosen) /\
      NativeKernelLinear.builder_at H a ds limits G (S (S r)) (fst chosen) /\
      guarded_result None i init es z a (map division_row (Linear.sdivs (fst chosen)),Linear.svarmap (fst chosen)) picks own
        (fun _ => Invoke 443 (remainder_arguments a p w s x y) (remainder_callback a p n d rest))
        J (State H (S t)) (Normal (RVal VUnit))).

Lemma remainder_in_run : forall i init es z own a p k K M n w s x y ds limits G r St op dest,
  calling (snd z) = Some dest -> a < n -> root p <> a -> root p < n ->
  NativeKernelLinear.builder_at M a ds limits G (S (S (S r))) St ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  completed_quotient i init es z own a p k K M n w s x y ds limits G r St ->
  (exists V, NativeKernelLinearMembers.moved a M V /\ NativeKernelLinear.level_at V a (S (S (S r))) /\
    failed_definition i init es z own k K V) \/
  remainder_start i init es z own a p k K M n w s x y ds limits G r St.
Proof.
  intros * End Low Away Before Base Prim Width X Y
    (N & L & tail & f & Decl & Put & Write & New & Get & LateAt & Fresh & Clean &
     picks & d & W & Moved & Model & Past).
  set (q := quotient_address n) in *.
  set (F := Automatic q :: division_stack n k K).
  set (back := quotient_continuation a p (at_cell (S n)) (RClass 9%positive) (at_cell q) tail (exit_scope n)).
  set (chosen := quotient_choice St w s x y) in *.
  set (v := VInt (KU 32) (NativeCxxInteger.convert (KU 32) (Z.of_nat (snd chosen)))).
  change (guarded_result None i init es z a (map division_row (Linear.sdivs (fst chosen)),Linear.svarmap (fst chosen)) picks own back F (State W d) (Normal (quotient_result true v))) in Past.
  destruct (checked_site a p n back (ex_intro _ tail (conj Decl eq_refl))) as (rest & Site & Eq).
  rewrite Eq in Past.
  pose proof (division_argument_kept _ _ _ _ _ _ _ _ _ _ _ _ _ Away Before Prim Put Write) as Arg.
  assert (Kept : fetch W p = Some (NativeKernelLinear.enc_prim op w s [x;y])).
  { destruct Moved as [cl ->]. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away.
    exact Arg. }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (cls & Obj).
  assert (Below : NativeCxxLogic.below d W).
  { destruct Past as (pre & _ & z0 & post & out & held & _ & _ & _ & _ & At).
    exact (running_below _ _ _ _ _ _ _ _ At). }
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Kept Below) as Early.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Below) as Born.
  change (a < d) in Born.
  assert (Later : n < d).
  { set (j := next (frame_at a N n true)) in *.
    assert (Late : n < quotient_cell j) by
      (change (n < quotient_cell (S (S n)));unfold quotient_cell,arg_cell;lia).
    assert (KeptQ : fetch W (at_cell (quotient_cell j)) = Some (quotient_value w s x y)).
    { destruct Moved as [cl ->]. unfold fetch.
      rewrite NativeCxxHeapLogic.lookup_update_other by (change (quotient_cell j <> a);lia). exact Get. }
    exact (Nat.lt_trans _ _ _ Late (NativeCxxLogic.fetch_root _ _ _ _ KeptQ Below)). }
  set (H := quotient_store W d v). set (J := Automatic d :: F).
  set (cost := remainder_order d). set (t := NativeUnrTableFactory.return_slot (S cost)).
  assert (Ready : guarded_result None i init es z a (map division_row (Linear.sdivs (fst chosen)),Linear.svarmap (fst chosen)) picks own (fun _ => quotient_code a p n rest d) J
    (State H (S d)) (Normal (RVal VUnit))).
  { refine (guarded_advance None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End Past _).
    exact (quotient_begin _ _ _ _ _ _ _ _ _). }
  destruct (remainder_factory i a p n rest d W F v w s x y cls op
    (eq_trans (NativeCxxLogic.fetch_there d _ W p (Nat.lt_neq _ _ Early)) Kept)
    (eq_trans (NativeCxxLogic.fetch_there d _ W (at_cell a) (Nat.lt_neq _ _ Born)) Obj) X Y Width)
    as (resume & Text & Copy).
  assert (Bad : forall (cmd : rv -> command) tick e,
    NativeCxxLogic.only_allocation e ->
    past_result i init es z picks own cmd J (State H tick) (Thrown e) ->
    exists V, NativeKernelLinearMembers.moved a M V /\ NativeKernelLinear.level_at V a (S (S (S r))) /\
      failed_definition i init es z own k K V).
  { intros * Allocated Failed. refine (release_insert_after NativeCxxLogic.only_allocation i init es z picks own a k K M n (S (S r)) N q
      (quotient_value w s x y) _ L W tick e _ End Low ltac:(unfold q,quotient_address,quotient_cell,arg_cell;lia)
      (proj1 (proj2 (nested_debit _ _ _ _ _ _ _ Base))) Put Write Moved
      (proj1 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Model))) Allocated _).
    refine (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End Failed _).
    apply pass_drop. apply resting. }
  pose proof (guarded_advance None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Ready Text) as Paid.
  unfold granted in Paid. destruct (serve _ _ _ _) as [err|] eqn:Cost1;
    [left;exact (Bad _ _ _ (serve_kind _ _ _ _ _ Cost1) (guarded_forget None _ _ _ _ _ _ _ _ _ _ _ _ Paid))|clear Cost1].
  pose proof (guarded_pair None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Paid
    (NativeUnrTableFactory.build_primitive H (S cost) J resume Syntax.ORem w s [x;y])) as Made.
  pose proof (guarded_advance None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Made Copy) as Hit.
  unfold granted in Hit. destruct (serve _ _ _ _) as [err|] eqn:Cost2;
    [left;exact (Bad _ _ _ (serve_kind _ _ _ _ _ Cost2) (guarded_forget None _ _ _ _ _ _ _ _ _ _ _ _ Hit))|].
  right. exists N,L,tail,f. split;[exact Decl|]. split;[exact Put|]. split;[exact Write|]. split;[exact New|].
  split;[exact Get|]. split;[exact LateAt|]. split;[exact Fresh|]. split;[exact Clean|].
  exists picks,d,W,rest. split;[exact Site|]. split;[exact Eq|]. split;[exact Moved|].
  split;[exact Born|]. split;[exact Early|]. split;[exact Later|]. split;[exact Model|]. split;[|exact Hit].
  exact (NativeUnrTablePathGuard.builder_above _ _ _ _ _ _ _ d _ Model Born).
Qed.

From CppL Require NativeUnrTableBuildRemainder.
Local Abbreviation index_word ix := (VInt (KU 32) (NativeCxxInteger.convert (KU 32) (Z.of_nat ix))).

Definition dividend_start_with
    (progress : nat -> nat -> stmt -> nat -> bool -> (nat -> nat) -> place -> place -> (rv -> command) -> list NativeUnrMachine.frame -> NativeCxxValue.state -> Prop)
    own a p k K M n w s x y ds limits G r St :=
  let first := quotient_choice St w s x y in
  let second := variable_choice (fst first) w s (remainder_term w s x y) in
  quotient_stage own a p k K M n w s x y ds limits G (S r) St (fun _ F L _ =>
    exists d j W picks tail cl ret,
      let H := quotient_store (quotient_store W d (index_word (snd first))) j (index_word (snd second)) in
      let J := Automatic j :: Automatic d :: F in
      let arg := NativeUnrTablePathConvertText.first_operand p cl in
      let ty := NativeCxxValue.member p F_type in
      remainder_site (NativeUnrTableBuildRemainder.dividend_prefix tail) /\
      NativeUnrTableBuildRemainder.dividend_callback a p n d j tail ret /\
      NativeKernelLinearMembers.moved a L W /\ n < d /\ d < j /\
      NativeKernelLinear.builder_at H a ds limits G (S (S r)) (fst second) /\
      lookup (root p) H = Some cl /\ current p cl = true /\
      fetch H arg = Some (enc_of_term x) /\ fetch H ty = Some (type_value w s) /\
      (exists tag, fetch H p = Some (NativeKernelLinear.enc_prim tag w s [x;y])) /\
      progress d j tail w s picks arg ty ret J (State H (S (S j)))).

Definition dividend_start i init es z own a p k K M n w s x y ds limits G r St :=
  let first := quotient_choice St w s x y in
  let second := variable_choice (fst first) w s (remainder_term w s x y) in
  dividend_start_with (fun _ _ _ _ _ tau term ty ret K st =>
    guarded_result None i init es z a (map division_row (Linear.sdivs (fst second)),Linear.svarmap (fst second))
      tau own (fun _ => builder_value a term ty ret) K st (Normal (RVal VUnit)))
    own a p k K M n w s x y ds limits G r St.

Lemma dividend_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own p k K M n tag w s x y ds limits G r St h stack,
  factor_declaration i init es (expression_stack h stack) ->
  a < h -> S h < n -> root p <> a -> root p < n ->
  lookup (S h) M = Some (Cell 0 (enc_expression [] 0)) ->
  NativeKernelLinear.builder_at M a ds limits G (S (S (S r))) St ->
  fetch M p = Some (NativeKernelLinear.enc_prim tag w s [x;y]) ->
  Linear.sdivs St = [] -> division_table_at [quotient_key w s x y] ->
  fits_index (List.length (Linear.svars (fst (quotient_choice St w s x y)))) ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  remainder_start i init es z own a p k K M n w s x y ds limits G r St ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/

  (prior_tree i init es h /\ previous_write i init es) \/ pending_expression i init es z \/
  (exists V, NativeKernelLinearMembers.moved a M V /\ NativeKernelLinear.level_at V a (S (S (S r))) /\
    failed_definition i init es z own k K V) \/
  dividend_start i init es z own a p k K M n w s x y ds limits G r St.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path.
  intros * Birth Early Old Away Young Read Base Prim Empty Header Room Width X Y
    (N & L & rest & f & Decl & Put & Write & New & Get & LateAt & Fresh & Clean &
     picks & d & W & code & Site & _ & Moved & Born & Before & Later & Model & Built & Past).
  destruct (NativeUnrTableBuildRemainder.dividend_site _ Site) as (tail & ->).
  set (q := quotient_address n) in *.
  set (F := Automatic q :: division_stack n k K).
  set (first := quotient_choice St w s x y) in *.
  set (second := variable_choice (fst first) w s (remainder_term w s x y)).
  set (v := index_word (snd first)) in *.
  set (H := quotient_store W d v) in *.
  set (t := NativeUnrTableFactory.return_slot (S (remainder_order d))) in *.
  set (back := remainder_callback a p n d (NativeUnrTableBuildRemainder.dividend_prefix tail)).
  assert (Time : d < t) by
    (unfold t,NativeUnrTableFactory.return_slot,NativeUnrTableFactory.param_slot,remainder_order;lia).
  assert (Keep : forall loc, loc <> a -> loc < n -> lookup loc H = lookup loc M).
  { intros loc Other Low. unfold H,quotient_store. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    destruct Moved as [cl ->]. rewrite NativeCxxHeapLogic.lookup_update_other by exact Other.
    exact (division_cell_kept _ _ _ _ _ _ _ _ _ _ _ _ Other Low Put Write). }
  assert (Here : lookup (S h) H = Some (Cell 0 (enc_expression [] 0))) by (now rewrite Keep by lia).
  assert (Arg : fetch H p = Some (NativeKernelLinear.enc_prim tag w s [x;y])).
  { unfold fetch. rewrite Keep by assumption. exact Prim. }
  assert (Single : Linear.sdivs (fst first) = [quotient_key w s x y]).
  { unfold first,quotient_choice,variable_choice. cbv zeta.
    assert (Stored : Linear.sdivs (Linear.with_div St w s (quotient w s x y)) = [quotient_key w s x y]).
    { change (Linear.sdivs St ++ [quotient_key w s x y] = [quotient_key w s x y]). now rewrite Empty. }
    destruct (Linear.find_var _ _ _ _);[exact Stored|destruct w;exact Stored]. }
  destruct (division_variable_in_run i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    picks own p back (Automatic d :: F) H t w s Syntax.ORem x y ds limits G r (fst first) h stack
    (or_intror eq_refl) Birth Early ltac:(lia) Away ltac:(lia) Here Built
    (proj1 (primitive_parts _ _ _ _ _ _ _ Arg)) Room Width X Y Single Header Past)
    as [Done|[Lost|[Pending|[Bad|Back]]]].
  1: now left.
  1: do 1 right;now left.
  1: do 2 right;now left.
  - do 3 right. left.
    destruct Bad as (tau & j & answer & V & [cl ->] & Level & Kind & Failed).
    unfold H,quotient_store in Level,Failed.
    rewrite NativeCxxHeapLogic.update_cons_ne in Level,Failed by lia.
    unfold NativeKernelLinear.level_at in Level.
    rewrite NativeCxxLogic.fetch_there in Level by (change (a <> d);lia).
    pose proof (NativeKernelLinearMembers.moved_step a cl _ _ Moved) as Changed.
    pose proof (proj1 (proj2 (nested_debit _ _ _ _ _ _ _ Base))) as Small.
    assert (Late : a < q) by (unfold q,quotient_address,quotient_cell,arg_cell;lia).
    destruct Kind as [(err & -> & Error)|(e & -> & Allocated)].
    + refine (finish_insert_after NativeCxxLogic.only_allocation i init es z tau own a k K M n (S (S r)) N q
        (quotient_value w s x y) _ L _ (rejection_clock j err) (rejected_type (actual i) j err)
        _ End ltac:(lia) Late Small Put Write Changed Level _ _).
      * exact (rejected_type_result _ _ _ Error).
      * refine (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Failed _).
        exact (NativeUnrTableBuildRemainder.rest_rejected _ a p n d _ tail j _ F err Error).
    + refine (release_insert_after NativeCxxLogic.only_allocation i init es z tau own a k K M n (S (S r)) N q
        (quotient_value w s x y) _ L _ j e _ End ltac:(lia) Late Small Put Write Changed Level Allocated _).
      refine (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End Failed _).
      apply pass_drop. apply resting.
  - do 4 right.
    destruct Back as (tau & j & V & [saved ->] & Active & Returned).
    unfold H,quotient_store in Active,Returned.
    rewrite NativeCxxHeapLogic.update_cons_ne in Active,Returned by lia.
    set (U := quotient_store (update a saved W) d v) in *.
    set (P := quotient_store U j (index_word (snd second))).
    assert (Bound : NativeCxxLogic.below j U).
    { destruct Returned as (pre & _ & z0 & post & out & live & _ & _ & _ & _ & At).
      exact (running_below _ _ _ _ _ _ _ _ At). }
    assert (High : d < j) by exact (Bound _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)).
    assert (HereP : fetch P p = Some (NativeKernelLinear.enc_prim tag w s [x;y])).
    { unfold P,U,quotient_store. rewrite !NativeCxxLogic.fetch_there by lia.
      unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away.
      unfold H,quotient_store in Arg. now rewrite NativeCxxLogic.fetch_there in Arg by lia. }
    destruct (primitive_parts _ _ _ _ _ _ _ HereP) as (TypeAt & Args).
    pose proof HereP as Version. unfold fetch in Version.
    destruct (lookup (root p) P) as [cl|] eqn:Found;[|discriminate].
    destruct (current p cl) eqn:Current;[|discriminate].
    assert (Live : NativeKernelLinear.builder_at P a ds limits G (S (S r)) (fst second))
      by exact (NativeUnrTablePathGuard.builder_above _ _ _ _ _ _ _ j _ Active ltac:(lia)).
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Live) as (fields & Obj).
    destruct (NativeUnrTableBuildRemainder.read_dividend (actual i) a p n d tail j U
      (Automatic d :: F) (index_word (snd second)) x y cl fields Args Found Current Obj)
      as (ret & Callback & Text).
    exists N,L,rest,f. split;[exact Decl|]. split;[exact Put|]. split;[exact Write|]. split;[exact New|].
    split;[exact Get|]. split;[exact LateAt|]. split;[exact Fresh|]. split;[exact Clean|].
    exists d,j,(update a saved W),tau,tail,cl,ret. split;[exact Site|]. split;[exact Callback|].
    split;[exact (NativeKernelLinearMembers.moved_step _ _ _ _ Moved)|].
    split;[exact Later|]. split;[exact High|]. split;[exact Live|]. split;[exact Found|]. split;[exact Current|].
    split;[eapply NativeCxxLogic.fetch_extend;[exact Found|exact Args|reflexivity]|].
    split;[exact TypeAt|]. split;[now exists tag|]. destruct Returned as (entry & Guard & Run).
    lazymatch type of Text with
    | passage _ _ _ (Running ?cmd ?frames ?st) =>
      destruct (advance_result_at entry _ _ _ _ _ _ _ _ _ _ _ (fun _ => cmd) frames st
        (Normal (RVal VUnit)) [] _ End Run Text)
        as (nextAt & Flow & Seen)
    end.
    assert (KeepDiv : Linear.sdivs (fst second) = Linear.sdivs (fst first)).
    { unfold second,variable_choice. destruct (Linear.find_var _ _ _ _);[reflexivity|destruct w;reflexivity]. }
    exists nextAt. split;[|exact Seen].
    change (division_guard None i init es z a (map division_row (Linear.sdivs (fst second)),Linear.svarmap (fst second)) nextAt).
    rewrite KeepDiv. exact (guard_reads None _ _ _ _ _ _ _ _ Guard Flow).
Qed.

From CppL Require NativeUnrTableBuildBoundary NativeUnrTablePathConverted
  NativeUnrTableBuildRemainderInsert.


Lemma choice_values : forall St w s x,
  Linear.svalues (fst (variable_choice St w s x)) = Linear.svalues St.
Proof.
  intros. unfold variable_choice. destruct (Linear.find_var _ _ _ _);[reflexivity|destruct w;reflexivity].
Qed.

Definition value_declined i init es z own k K M :=
  exists tau d answer, early_value answer /\
    past_result i init es z tau own k K (State M d) answer.

(* The read-only lookup carries the actual caller stack and its one fuel
   write. A returned expression can then resume only this invocation. *)
Definition value_caller a M r k K ds limits G St arg w sign F L key :=
  key = (w,sign,Normalize.norm (signature_of ds) (NativeKernelInterface.body_of ds) (S (max_term_depth limits)) arg) /\
  NativeKernelLinear.builder_at L a ds limits G (Nat.pred r) St /\
  exists n f t N,
    took_level a M r N /\
    F = prepared_stack f (key_cell t f) (division_stack n k K) /\
    L = prepared_memory (memory (frame_at a N n true)) f w sign t.

Definition value_continued_from (before : list event -> Prop) i init es z a own r St ty k K st ds limits G arg w sign :=
  r <= fuel_bound /\ Linear.svalues St = [] /\
  expression_from (fun pre F L u => before pre /\ value_caller a (memory st) r k K ds limits G St arg w sign F L u)
    i init es z a ty (Nat.pred r) St
    (fun who n F L => who = own /\
      NativeUnrTableBuildBoundary.return_lookup (actual i) n F L k K (memory st) early_value /\
      NativeUnrTableBuildBoundary.value_frame a n F L).
Definition value_continued i init es z a own r St ty k K st :=
  exists ds limits G arg w sign,
    value_continued_from (fun _ => True) i init es z a own r St ty k K st ds limits G arg w sign.

Definition lost_lookup i init es z a op s :=
  (exists key k w sign t,
    op = cache_find a key k /\ NativeKernelLinearValues.key_fits (w,sign,t) /\
    fetch (memory s) (at_cell key) = Some (enc_typed w sign t)) /\
  fetch (memory s) (cache_field a) = Some (map_value T_values []) /\
  NativeUnrTableLastCache.cache_write i init es z s a.

(* A recursive value call uses the caller's actual return command.  At
   either exit the current prefix is extended, including the two table
   reads and the release of the normalization and key temporaries. *)
Definition past_lookup i init es z a own k K M term ty ds limits G r St x w sign pre :=
  exists prefix entry e tail picks live F resume key t L,
    let cmd := cache_find a key resume in
    let first := at_host i picks own live cmd F in
    es = prefix ++ e :: tail /\ runs (initial i init) prefix entry /\ runs entry (e::tail) z /\
    calling (snd entry) = Some first /\
    client_at i first (picks,Running cmd F (State L (S key))) /\
    NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch L (at_cell key) = Some (enc_typed w sign t) /\
    List.length pre <= List.length prefix /\ only_reads i init pre prefix /\
    fetch L (values_field a) = fetch M (values_field a) /\
    (exists n f, resume = cache_resume (prepared_env a term ty n f key) (prepared_exit n) /\
      fetch L (at_cell f) = Some (norm_value t) /\ fetch L ty = Some (type_value w sign) /\
      root ty <> a /\ NativeUnrTableBuildBoundary.value_frame a n F L /\
      forall d answer, passage (actual i) []
        (ends (fun v => prepared_exit n (CReturn v)) F (State L d) answer) (ends k K (State M d) answer)) /\
    value_caller a M r k K ds limits G St x w sign F L (w,sign,t).

Lemma recursive_lookup_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall pre tau own k K M n term ty ds limits G r St x w sign,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M term = Some (enc_of_term x) -> root term <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w sign) -> root ty <> a -> fits_width w ->
  result_at pre i init es z tau own (fun _ => builder_value a term ty k) K (State M n) (Normal (RVal VUnit)) ->
  let s := src held mem in
  value_declined i init es z own k K M \/
  (runs (initial i init) es z /\ only_reads i init pre es /\ NativeUnrTableLastCache.builder_lifetime i init es z s a /\
    fetch (memory s) (values_field a) = fetch M (values_field a) /\
    exists key resume t, op = cache_find a key resume /\
      NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch (memory s) (at_cell key) = Some (enc_typed w sign t)) \/
  past_lookup i init es z a own k K M term ty ds limits G r St x w sign pre.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path.
  intros * Model Term Away Good Ty Apart Width ([r0 point] & post & out & h & Cut & Beg & Rest & Here & At) s.
  cbn [snd] in Here. subst point.
  set (dest := at_host i rho held mem op J) in *.
  change (client_at i (at_host i tau own h (builder_value a term ty k) K)
    (tau,Running (builder_value a term ty k) K (State M n))) in At.
  destruct (value_before_table i tau own h k K M n a term ty ds limits G r St x w sign
    Ow Fit At Model Term Away Good Ty Apart Width)
    as [(events & picks & live & d & result & steps & Walk & _ & Seen & _ & _ & Error)|
        (events & picks & live & f & t & N & steps & Walk & _ & Seen & Later & Fresh &
         Take & Active & Valid & Key & Norm & Eq & TypeAt & Restore)].
  - left. exists picks,d,result. split;[exact Error|].
    destruct (client_prefix _ _ _ Walk r0 out post z dest Rest End) as (data & suffix & Parts & Skip & Rem).
    eexists (pre ++ events),_,suffix,out,live.
    split;[now rewrite Cut,Parts,app_assoc|].
    split;[exact (routed_join _ _ _ _ _ Beg Skip)|]. exact (conj Rem (conj eq_refl Seen)).
  - set (key := key_cell t f) in *.
    set (L := prepared_memory (memory (frame_at a N n true)) f w sign t) in *.
    set (resume := cache_resume (prepared_env a term ty n f key) (prepared_exit n)) in *.
    set (F := prepared_stack f key (division_stack n k K)) in *.
    set (call := at_host i picks own live (cache_find a key resume) F) in *.
    destruct (client_prefix _ _ _ Walk r0 out post z dest Rest End) as (data & suffix & Parts & Skip & Rem).
    set (pt := (data,(A.outside false out call,0))) in *.
    assert (Whole : es = (pre ++ events) ++ suffix) by now rewrite Cut,Parts,app_assoc.
    pose proof (routed_join _ _ _ _ _ Beg Skip) as Reach.
    assert (Read : only_reads i init pre (pre ++ events)).
    { exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ out eq_refl) Walk). }
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj (running_below _ _ _ _ _ _ _ _ At)) as Low.
    assert (Cache : fetch L (values_field a) = fetch M (values_field a)).
    { change (a < n) in Low. change (f < key_cell t f) in Fresh.
      unfold L,prepared_memory,norm_memory,frame_at. cbn [memory next born].
      rewrite !NativeCxxLogic.fetch_there by (change (root _) with a;lia).
      destruct r as [|r];[now rewrite Take|].
      exact (NativeUnrTablePathStep.plain_sibling (values_field a) (NativeKernelLinearRanges.fuel_place a)
        _ _ _ _ eq_refl eq_refl eq_refl Take). }
    right.
    assert (Call : calling (snd pt) = Some call) by reflexivity.
    destruct suffix as [|e tail].
    + assert (Same : pt = z) by now inversion Rem.
      assert (EqCall : Some dest = Some call) by (rewrite <- End,<- Same;exact Call).
      injection EqCall as E1 E2 E3 E4 E5. subst rho op J held mem. unfold s.
      pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen) as Source.
      assert (Run : runs (initial i init) es z) by (rewrite Whole;exact (routed_join _ _ _ _ _ Reach Rem)).
      assert (Life : NativeUnrTableLastCache.builder_lifetime i init es z (src own live) a).
      { apply (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier). split;[exact Path|].
        destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ Active) as [cl Stored].
        rewrite Source. exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Stored)). }
      left. split;[exact Run|]. rewrite app_nil_r in Whole. split;[now rewrite Whole|]. split;[exact Life|].
      split;[rewrite Source;exact Cache|]. exists key,resume,t. split;[reflexivity|]. split;[exact Valid|now rewrite Source].
    + right. exists (pre ++ events),pt,e,tail,picks,live,F,resume,key,t,L.
      split;[exact Whole|]. split;[exact Reach|]. split;[exact Rem|]. split;[exact Call|].
      split;[exact Seen|]. split;[exact Valid|]. split;[exact Key|]. split;[rewrite length_app;lia|].
      split;[exact Read|]. split;[exact Cache|]. split.
      * exists n,f. split;[reflexivity|]. split;[exact Norm|]. split;[exact TypeAt|].
        split;[exact Apart|]. split;[|exact Restore].
        exists f,w,sign,t,k,K,N. exact (conj Low (conj Later (conj eq_refl eq_refl))).
      * split;[now rewrite Eq|]. split;[exact Active|].
        exists n,f,t,N. exact (conj Take (conj eq_refl eq_refl)).
Qed.

From CppL Require NativeUnrTableBuildCacheModel NativeUnrTableCache.
Local Opaque cache_resume cache_missing prepared_exit.

Lemma recorded_request : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall s op pre M rs, declaration_path i init es z s a ->
  recorded_cache i init es z a M pre -> only_reads i init pre es ->
  fetch (memory s) (values_field a) = fetch M (values_field a) ->
  fetch (memory s) (values_field a) = Some (map_value T_values rs) ->
  uses_cache s op a -> row_origin i init (List.length es) (fst (fst z)) op s.
Proof.
  intros * Ready Ow Fit Earlier. intros * Path Recorded Flow Eq Get Use.
  left. right. exists a. split;[|exact Use]. left. left. left.
  refine (cache_through_terms _ _ _ _ _ _ _ _ Recorded (reads_terms_only _ _ _ _ Flow) s _ _ Eq).
  - apply (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier). split;[exact Path|].
    unfold fetch in Get. change (root (values_field a)) with a in Get.
    destruct (lookup a (memory s)) as [cl|] eqn:Here;[|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)).
  - intros prefix x tau own h K id args k Beg Short From. lia.
Qed.

From CppL Require NativeUnrTableSubtractText NativeKernelLinearValueModel.

(* Use the selected row and the actual copy charge, then release the
   iterator, key and fuel guard through their caller's continuation. *)
Lemma cached_caller : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest, calling (snd z) = Some dest ->
  forall a M n k K L F d rows g ix key ys v follow prefix picks own,
  let sel := NativeUnrSource.row_at (stamped g (values_field a)) ix in
  let c := NativeUnrTableSubtractText.copied_clock (S (S d)) ys v in
  let answer := NativeUnrTableSubtractText.successful ys v in
  a < d -> map_at T_values rows g (State L d) (values_field a) ->
  nth_error rows ix = Some (key,enc_expression ys v) ->
  reads_cached (prepared_exit n) follow ->
  (forall paid result, passage (actual i) []
    (ends (fun v => prepared_exit n (CReturn v)) F (State L paid) result)
    (ends k K (State M paid) result)) ->
  result_at prefix i init es z picks own follow (Automatic d::F)
    (cache_clock L d a g ix) (Normal (RLoc sel)) ->
  NativeUnrTableSubtractText.copy_refusal (actual i) (S (S d)) ys v = None /\
  exists later, only_reads i init prefix later /\
    result_at later i init es z picks own k K (State M c) (Normal answer).
Proof.
  intros * Ready Ow Fit Earlier dest End. intros * Low Map Row Read Return Start.
  assert (Seen : fetch (cache_memory L d a g ix) sel = Some (VPair key (enc_expression ys v))).
  { unfold cache_memory. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Low).
    exact (NativeUnrTableAgreement.map_row _ _ _ _ _ _ _ _ Map Row). }
  pose proof (NativeUnrTableCache.cache_return (actual i) L (S (S d)) d
    (Cell 0 (cached_value a g ix)) sel follow (prepared_exit n) F key ys v Read Seen) as Run.
  set (bill := NativeUnrTableSubtractText.copy_questions (S (S d)) ys v) in *.
  unfold NativeUnrTableCache.cache_result in Run.
  pose proof (advance_result_at prefix i init es z picks own follow (Automatic d::F)
    (cache_memory L d a g ix) (S (S d)) (Normal (RLoc sel))
    (fun v => prepared_exit n (CReturn v)) F (State L c)) as Step.
  destruct (NativeUnrTableSubtractText.copy_refusal (actual i) (S (S d)) ys v) as [err|] eqn:Cost.
  - destruct (Step (Thrown err) bill dest End Start Run) as (at_failure & _ & Failed).
    exfalso. apply (no_thrown_result _ _ _ _ Ready Ow Fit Earlier picks own
      (fun v => prepared_exit n (CReturn v)) F (State L c) err dest End
      (refusal_allocation _ (enc_expression ys v) _ _ Cost)).
    exists at_failure. exact Failed.
  - split;[reflexivity|].
    destruct (Step (Normal answer) bill dest End Start Run) as (paid & First & Done).
    destruct (advance_result_at paid i init es z picks own (fun v => prepared_exit n (CReturn v))
      F L c (Normal answer) k K (State M c) (Normal answer) [] dest End Done (Return _ _))
      as (later & More & Final).
    exists later. exact (conj (through_join _ _ _ _ _ _ First More) Final).
Qed.

(* The order comparison and the continuation of find come from one
   receipt. The end iterator and operator-> use that same generation. *)
Definition lookup_returned i init es z a own k K M term ty ds limits G r St x w sign pre :=
  exists picks F L resume key n f t d rows g prefix,
    let env := prepared_env a term ty n f key in
    let fresh := State L (S (S d)) in
    only_reads i init pre prefix /\
    recorded_cache i init es z a L prefix /\
    S key <= d /\ a < S key /\
    resume = cache_resume env (prepared_exit n) /\
    NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch L (at_cell key) = Some (enc_typed w sign t) /\
    fetch L (at_cell f) = Some (norm_value t) /\ fetch L ty = Some (type_value w sign) /\
    root ty <> a /\ NativeUnrTableBuildBoundary.return_lookup (actual i) n F L k K M early_value /\
    NativeUnrTableBuildBoundary.value_frame a n F L /\
    value_caller a M r k K ds limits G St x w sign F L (w,sign,t) /\
    map_at T_values rows g (State L d) (values_field a) /\
    ((Linear.find_value (Linear.svalues St) w sign t = None /\
      result_at prefix i init es z picks own (fun _ => NativeUnrTableCache.cache_missing env (prepared_exit n))
        F fresh (Normal (RVal VUnit))) \/
     exists ix ys v expr next,
       ix < List.length rows /\ nth_error rows ix = Some (enc_typed w sign t,enc_expression ys v) /\
       Linear.find_value (Linear.svalues St) w sign t = Some expr /\ expr_same ys v expr /\
       NativeUnrTableCache.reads_cached (prepared_exit n) next /\
       result_at prefix i init es z picks own next (Automatic d::F)
         (NativeUnrTableCache.cache_clock L d a g ix)
         (Normal (RLoc (NativeUnrSource.row_at (stamped g (values_field a)) ix))) /\
       NativeKernelLinearMembers.value_good ds limits G St x w sign (enc_expression ys v) St /\
       NativeUnrTableSubtractText.copy_refusal (actual i) (S (S d)) ys v = None /\
       exists later, only_reads i init prefix later /\ recorded_cache i init es z a M later /\
         result_at later i init es z picks own k K
           (State M (NativeUnrTableSubtractText.copied_clock (S (S d)) ys v))
           (Normal (NativeUnrTableSubtractText.successful ys v))).

Lemma lookup_after_save : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall pre own k K M term ty ds limits G r St x w sign,
  recorded_cache i init es z a M pre ->
  past_lookup i init es z a own k K M term ty ds limits G r St x w sign pre ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  lookup_returned i init es z a own k K M term ty ds limits G r St x w sign pre.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Recorded
    (prefix & [data pt] & e & tail & tau & live & F & resume & key & t & L & Cut & Beg & Rest &
     Call & At & Valid & Key & Len & Reads & Cache & Prepared & Caller).
  destruct Prepared as (n & f & Eq & Norm & Ty & Apart & Frame & Return).
  pose proof (proj1 (proj2 Caller)) as Built.
  assert (Restore : NativeUnrTableBuildBoundary.return_lookup (actual i) n F L k K M early_value).
  { intros d answer Early. exists [],d,answer. exact (conj (Nat.le_refl _) (conj Early (Return d answer))). }
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Built)
    as (gen & pc & pl & lv & hints & vt & xt & dt & rt & Obj & Parts & _).
  destruct Parts as (_ & _ & Values & _ & _ & StateFits & Fits & _).
  set (rows := map value_row xt).
  assert (Get : fetch L (values_field a) = Some (map_value T_values rows)).
  { unfold fetch. change (root (values_field a)) with a. rewrite Obj. reflexivity. }
  assert (Lt : List.length prefix < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as Source.
  set (dest := at_host i rho held mem op J) in *.
  set (start := at_host i tau own live (cache_find a key resume) F) in *.
  destruct (read_rows _ _ _ Ready Ow Fit Earlier Prior prefix data pt e tail z dest tau own live F
    135 [RLoc (values_field a);RLoc (at_cell key)] resume L (S key) (values_field a) T_values rows
    Lt Beg Call Rest End Source eq_refl eq_refl Get)
    as (_ & site & slot & tag & fs & mid & post & out & back & tree &
        Split & Head & Tail & Found & Text & Back & _ & _ & _).
  destruct (prior_link (storage_at_launch NativeUnrTableCacheTag.launched_cache)
    _ _ _ Ready Ow Fit Earlier Prior prefix data pt tau own live F
    135 [RLoc (values_field a);RLoc (at_cell key)] resume Lt Beg Call) as (_ & _ & _ & _ & Link).
  rewrite Source in Link.
  pose proof (through_member i init prefix (data,pt) start site fs out back tau own live F
    135 [RLoc (values_field a);RLoc (at_cell key)] resume _ Beg Call eq_refl
    (or_introl eq_refl) Found Text : only_reads i init prefix (prefix ++ fs)) as Read.
  destruct (typed_back_at T_values i (fst data) tau own live F (values_field a) key resume L (S key)
    w sign t rows site fs out back eq_refl eq_refl At Link Get Key Valid Found Text)
    as (picks & h & d & reply & g & Time & Map & -> & Seen & Result).
  assert (Receipt : result_at (prefix ++ fs) i init es z picks own resume F (State L d) reply).
  { exists mid,post,out,h. split;[now rewrite Cut,Split,app_assoc|].
    exact (conj (routed_join _ _ _ _ _ Beg Head) (conj Tail (conj Back Seen))). }
  destruct Result as [(ix & Bound & -> & tr & ms & res & Keys & Count & Search & Pos & Typed)|(err & Kind & ->)].
  2: { exfalso. apply (no_thrown_result _ _ _ _ Ready Ow Fit Earlier picks own resume F (State L d) err dest End Kind).
       exists (prefix ++ fs). exact Receipt. }
  assert (Low : a < S key).
  { exact (NativeCxxLogic.fetch_root _ _ _ _ Get (running_below _ _ _ _ _ _ _ _ At)). }
  assert (Early : a < d) by lia.
  assert (FoundKey : if Nat.eqb ix (List.length rows)
    then Linear.find_value (Linear.svalues St) w sign t = None
    else exists ys v expr, nth_error rows ix = Some (enc_typed w sign t,enc_expression ys v) /\
      Linear.find_value (Linear.svalues St) w sign t = Some expr /\ expr_same ys v expr /\
      NativeKernelLinearMembers.value_good ds limits G St x w sign (enc_expression ys v) St).
  { unfold rows in Keys. rewrite NativeKernelLinearValues.value_rows_keys in Keys.
    destruct res as [[j hit]|err];[|discriminate].
    pose proof (NativeUnrTableBuildCacheModel.cache_position _ _ _ _ _ _ _ _ _ _
      Values Keys Valid (NativeKernelLinearValues.value_keys_fit _ _ _ _ Fits) Search Typed) as Meaning.
    destruct hit;cbn [location] in Pos;injection Pos as <-.
    - destruct Meaning as (ys & v & expr & Row & Value & Same).
      assert (Before : j < List.length rows).
      { unfold rows. rewrite length_map. apply (proj1 (nth_error_Some xt j)).
        intro Missing. pose proof (eq_trans (eq_sym Row) Missing) as Bad. discriminate Bad. }
      rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Before)).
      exists ys,v,expr. split;[unfold rows;rewrite nth_error_map,Row;reflexivity|].
      split;[exact Value|]. split;[exact Same|].
      destruct StateFits as (_ & _ & _ & _ & _ & _ & _ & _ & Supported & _).
      split;[exact (Supported w sign t expr Value)|].
      destruct Fits as (_ & Terms & _). rewrite every_forall in Terms.
      pose proof (proj1 (Forall_forall _ _) Terms _ (nth_error_In _ _ Row)) as Range.
      destruct Range as (_ & _ & FitsRows & Wide).
      exists ys,v,expr. split;[reflexivity|]. split;[exact Same|].
      split;[exact FitsRows|]. split;[exact Wide|]. exists 1. intros [|fuel] Paid;[lia|].
      assert (Normalized : t = Normalize.norm (signature_of ds) (NativeKernelInterface.body_of ds)
            (S (max_term_depth limits)) x) by exact (f_equal (@snd (nat*bool) Syntax.term) (proj1 Caller)).
      change (Linear.value (signature_of ds) (NativeKernelInterface.body_of ds) G
        (S (max_term_depth limits)) (S fuel) St x w sign = Some (St,expr)).
      rewrite NativeKernelLinearValueModel.value_unfolded. cbv zeta.
      rewrite <- Normalized,Value. reflexivity.
    - rewrite <- Count,Nat.eqb_refl. exact (proj1 Meaning). }
  pose proof (map_clock _ _ _ _ _ d Map) as AtD.
  set (U := cache_memory L d a g ix) in *.
  set (top := Automatic d::F) in *.
  assert (Fresh : map_at T_values rows g (State U (S (S d))) (values_field a)).
  { unfold U,cache_memory. eapply fresh_map;[exact (Nat.lt_neq _ _ Early)|exact AtD]. }
  destruct (cache_branch (actual i) a ty term (at_cell (S n)) (at_cell f) key (RClass 9%positive)
    (normalized_type (frame_env a term ty n)) (prepared_exit n) L d F rows g ix AtD Early)
    as (next & Into & Branch).
  subst resume.
  destruct (advance_result_at (prefix ++ fs) i init es z picks own
    (cache_resume (prepared_env a term ty n f key) (prepared_exit n)) F L d
    (Normal (RVal (cached_value a g ix))) (fun _ => cache_end a next) top
    (State U (S (S d))) (Normal (RVal VUnit)) [] dest End Receipt Into)
    as (q & ToEnd & [R P] & suffix & prior & last & Split1 & Begin & More & Here & Live).
  cbn [snd] in Here. subst P.
  set (keep := fun later (_ : NativeUnrTableStorage.heap) => only_reads i init pre later).
  assert (Carry : forall earlier later R out, keep earlier R -> only_reads i init earlier later ->
      memory (node_store out) = memory (space R) -> keep later (save R out)).
  { intros * Flow MoreReads _. exact (through_join _ _ _ _ _ _ Flow MoreReads). }
  assert (Active : read_at i init es z picks own (cache_end a next) top U (S (S d)) keep).
  { exists q,R,suffix,prior,last. split;[exact Split1|]. split;[exact Begin|]. split;[exact More|].
    split;[exact Live|]. exact (through_join _ _ _ _ _ _ Reads (through_join _ _ _ _ _ _ Read ToEnd)). }
  assert (Use : forall s cmd, s = State U (S (S d)) -> only_reads i init pre es ->
       declaration_path i init es z s a -> observed_receiver s cmd = Some (values_field a) ->
       row_origin i init (List.length es) (fst (fst z)) cmd s).
  { intros * StateEq Flow Decl Recv.
    refine (recorded_request _ _ _ _ _ Ready Ow Fit Earlier s cmd pre M rows Decl Recorded Flow _ _ (or_introl Recv)).
    - rewrite StateEq. cbn [memory]. unfold U,cache_memory. rewrite NativeCxxLogic.fetch_there;[exact Cache|].
      exact (Nat.lt_neq _ _ Early).
    - rewrite StateEq. exact (map_fetch _ _ _ _ _ Fresh). }
  destruct (end_with i init es z Ready Ow Fit Earlier Prior dest End keep Carry picks own U (S (S d)) top
    T_values (values_field a) rows g next Fresh Active)
    as [(data1 & site1 & h1 & EndEq & StateEq & Flow)|(q1 & data1 & post1 & site1 & h1 & Split2 & Beg1 & Rest1 & Seen1 & Flow)].
  { rewrite EndEq in End. change (Some (at_host i picks own h1 (cache_end a next) top) = Some dest) in End.
    unfold dest in End. injection End as E1 E2 E3 E4 E5. subst rho op J held mem.
    left. exact (Use _ (cache_end a next) StateEq Flow Path eq_refl). }
  assert (AtEnd : result_at q1 i init es z picks own next top (State U (S (S d)))
    (Normal (RVal (cached_value a g (List.length rows))))).
  { exists (data1,(A.outside false site1
       (at_host i picks own h1 (next (RVal (cached_value a g (List.length rows)))) top),0)),post1,site1,h1.
    exact (conj Split2 (conj Beg1 (conj Rest1 (conj eq_refl Seen1)))). }
  assert (Saved : forall later, only_reads i init pre later -> recorded_cache i init es z a L later).
  { intros later Flow1. exact (cache_in_memory _ _ _ _ _ _ _ _
       (cache_through_terms _ _ _ _ _ _ _ _ Recorded (reads_terms_only _ _ _ _ Flow1)) Cache). }
  destruct (Nat.eqb ix (List.length rows)) eqn:Test.
  - destruct (advance_result_at q1 i init es z picks own next top U (S (S d))
      (Normal (RVal (cached_value a g (List.length rows))))
      (fun _ => cache_missing (prepared_env a term ty n f key) (prepared_exit n)) F
      (State L (S (S d))) (Normal (RVal VUnit)) [] dest End AtEnd Branch)
      as (prefix1 & Skip & Sent).
    pose proof (through_join _ _ _ _ _ _ Flow Skip) as All.
    right. exists picks,F,L,(cache_resume (prepared_env a term ty n f key) (prepared_exit n)),
      key,n,f,t,d,rows,g,prefix1.
    split;[exact All|]. split;[exact (Saved _ All)|]. split;[exact Time|]. split;[exact Low|].
    split;[reflexivity|]. split;[exact Valid|]. split;[exact Key|]. split;[exact Norm|].
    split;[exact Ty|]. split;[exact Apart|]. split;[exact Restore|]. split;[exact Frame|].
    split;[exact Caller|]. split;[exact AtD|]. left. exact (conj FoundKey Sent).
  - destruct Branch as (follow & ToArrow & Cached).
    destruct FoundKey as (ys & v & expr & Row & Value & Same & Good).
    assert (Before : ix < List.length rows) by (apply Nat.eqb_neq in Test;lia).
    destruct (advance_result_at q1 i init es z picks own next top U (S (S d))
      (Normal (RVal (cached_value a g (List.length rows))))
      (fun _ => cached_arrow d follow) top (State U (S (S d))) (Normal (RVal VUnit))
      [] dest End AtEnd ToArrow)
      as (prefix1 & Skip & [D pt1] & tail1 & out1 & mem1 & Cut1 & Start1 & Rest2 & Here1 & Live1).
    cbn [snd] in Here1. subst pt1.
    assert (Member : forall l, exists load, follow (RLoc l) = Load (NativeCxxValue.member l F_second) load).
    { intros l. destruct (Cached l) as (load & Select & _). now exists load. }
    assert (Current : read_at i init es z picks own (cached_arrow d follow) top U (S (S d)) keep).
    { exists prefix1,D,tail1,out1,mem1. split;[exact Cut1|]. split;[exact Start1|]. split;[exact Rest2|].
      split;[exact Live1|]. exact (through_join _ _ _ _ _ _ Flow Skip). }
    destruct (follow_with i init es z a Ready Ow Fit Earlier Prior rho held mem op J End keep Carry
      picks own L d F g rows ix F_values_ T_values follow Early AtD Before Member Current)
      as [(StateEq & Recv & Total)|(prefix2 & D2 & tail2 & site2 & h2 & Split3 & Beg2 & Rest3 & Seen2 & Total)].
    + left. exact (Use _ _ StateEq Total Path Recv).
    + right. exists picks,F,L,(cache_resume (prepared_env a term ty n f key) (prepared_exit n)),
        key,n,f,t,d,rows,g,prefix2.
      split;[exact Total|]. split;[exact (Saved _ Total)|]. split;[exact Time|]. split;[exact Low|].
      split;[reflexivity|]. split;[exact Valid|]. split;[exact Key|]. split;[exact Norm|].
      split;[exact Ty|]. split;[exact Apart|]. split;[exact Restore|]. split;[exact Frame|].
      split;[exact Caller|]. split;[exact AtD|]. right.
      exists ix,ys,v,expr,follow. split;[exact Before|]. split;[exact Row|]. split;[exact Value|].
      split;[exact Same|]. split;[exact Cached|].
      assert (Chosen : result_at prefix2 i init es z picks own follow top (State U (S (S d)))
        (Normal (RLoc (NativeUnrSource.row_at (stamped g (values_field a)) ix)))).
      { exists (D2,(A.outside false site2 (at_host i picks own h2
          (follow (RLoc (NativeUnrSource.row_at (stamped g (values_field a)) ix))) top),0)),tail2,site2,h2.
        exact (conj Split3 (conj Beg2 (conj Rest3 (conj eq_refl Seen2)))). }
      split;[exact Chosen|]. split;[exact Good|].
      destruct (cached_caller i init es z Ready Ow Fit Earlier dest End a M n k K L F d rows g
        ix (enc_typed w sign t) ys v follow prefix2 picks own Early AtD Row Cached Return Chosen)
        as (Copy & later & ReadBack & Final).
      split;[exact Copy|]. exists later. split;[exact ReadBack|]. split;[|exact Final].
      exact (cache_through_terms _ _ _ _ _ _ _ _ Recorded
        (reads_terms_only _ _ _ _ (through_join _ _ _ _ _ _ Total ReadBack))).
Qed.

Lemma value_after_save : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall pre tau own k K M n term ty ds limits G r St x w sign,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  recorded_cache i init es z a M pre ->
  fetch M term = Some (enc_of_term x) -> root term <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w sign) -> root ty <> a -> fits_width w ->
  result_at pre i init es z tau own (fun _ => builder_value a term ty k) K (State M n) (Normal (RVal VUnit)) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  value_declined i init es z own k K M \/
  lookup_returned i init es z a own k K M term ty ds limits G r St x w sign pre.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path.
  intros * Model Recorded Term Away Good Ty Apart Width Run.
  destruct (recursive_lookup_in_run _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    pre tau own k K M n term ty ds limits G r St x w sign Model Term Away Good Ty Apart Width Run)
    as [Failed|[(_ & Reads & Life & Cache & key & resume & t & Eq & Valid & Key)|Sent]];
    [right;now left| |].
  2: { destruct (lookup_after_save _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
         pre own k K M term ty ds limits G r St x w sign Recorded Sent) as [Done|Later].
       - now left.
       - right. now right. }
  left. left. right. exists a. split.
  - left. left. left.
    refine (cache_through_terms _ _ _ _ _ _ _ _ Recorded (reads_terms_only _ _ _ _ Reads)
      _ Life _ Cache).
    intros prefix x0 tau0 own0 h0 K0 id args k0 Beg Short From. lia.
  - right. left. exists key,w,sign,t,resume. exact (conj Eq (conj Valid Key)).
Qed.

Local Transparent cache_resume cache_missing prepared_exit.

Lemma recursive_value_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall pre tau own k K M n term ty ds limits G r St x w sign,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  Linear.svalues St = [] ->
  fetch M term = Some (enc_of_term x) -> root term <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w sign) -> root ty <> a -> fits_width w ->
  result_at pre i init es z tau own (fun _ => builder_value a term ty k) K (State M n) (Normal (RVal VUnit)) ->
  forall before : list event -> Prop, (forall later, only_reads i init pre later -> before later) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  value_declined i init es z own k K M \/
  (lost_lookup i init es z a op (src held mem) /\ ~ calls_before (reads_field (cache_field a)) i init a (List.length pre)) \/
  value_continued_from before i init es z a own r St ty k K (State M n) ds limits G x w sign.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path.
  intros * Model Empty Term Away Good Ty Apart Width Run before Keep.
  pose proof (no_saved_values _ _ _ _ _ _ _ Model Empty) as Free.
  destruct (recursive_lookup_in_run _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    pre tau own k K M n term ty ds limits G r St x w sign Model Term Away Good Ty Apart Width Run)
    as [Failed|[(Full & Reads & Life & Cache & key & resume & t & Eq & Valid & Key)|
       (prefix0 & pt & e & tail & picks & live & F & resume & key & t & L & Whole & Reach & Rem & Call & Seen &
        Valid & Key & Size & Reads & Cache & Prepared & Parent)]];[right;now left| |].
  - destruct (NativeUnrTableLastCache.cache_at_builder NativeUnrTableCacheTag.launched_cache
      _ _ Ready Ow Fit _ _ _ _ Full Earlier Prior Life) as [History|Lost].
    + left. left. right. exists a. split;[left;left;now left|].
      right. left. exists key,w,sign,t,resume. exact (conj Eq (conj Valid Key)).
    + right. right. left. split.
      * split;[|exact (conj (eq_trans Cache Free) Lost)].
        exists key,resume,w,sign,t. exact (conj Eq (conj Valid Key)).
      * intro Clear. refine (cache_not_written i init es z (src held mem) a Ready Ow Fit Earlier _ (eq_trans Cache Free) Lost).
        exact (other_fields _ _ _ _ (reads_terms_only _ _ _ _ Reads) a F_values_ ltac:(discriminate) Clear).
  - destruct Prepared as (n0 & f & Eq & Norm & TypeAt & Apart0 & Frame & Restore).
    assert (Prep : NativeUnrTableBuildBoundary.prepared_lookup_for a key L resume w sign t
      (actual i) F k K M (Nat.pred r) St early_value term ty).
    { exists n0,f,ds,limits,G. split;[exact Eq|]. split;[exact (proj1 (proj2 Parent))|].
      split;[exact Norm|]. split;[exact TypeAt|]. split;[exact Apart0|]. split;[|exact Frame].
      intros d answer Early. exists [],d,answer. exact (conj (Nat.le_refl _) (conj Early (Restore d answer))). }
    destruct (empty_lookup_with i init es z a Ready Ow Fit Earlier Prior prefix0 pt e tail
      picks own live F resume key w sign t L rho held mem op J k K M (List.length pre) (Nat.pred r) St
      early_value term ty Whole Reach Rem Call End Seen (eq_trans Cache Free) Valid Key Size Prep
        (fun later F0 L0 u => only_reads i init pre later /\ value_caller a M r k K ds limits G St x w sign F0 L0 u)
        (fun later Flow => conj (through_join _ _ _ _ _ _ Reads Flow) Parent))
      as [Done|Miss];[now left|].
    destruct (polynomial_result_with _
        (fun later F0 L0 u => before later /\ value_caller a M r k K ds limits G St x w sign F0 L0 u) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ow Fit End Miss
        (fun _ later _ _ _ First Next => conj (Keep later (through_join _ _ _ _ _ _ (proj1 First) Next))
          (proj2 First)))
      as [(prefix & entry & rest & sigma & saved & d & answer & Shape & Start & Remain & _ & _ &
           [site Actual] & Back & Error)|[Advanced _]].
    * right. left. exists sigma,d,answer. split;[exact Error|].
      exists prefix,entry,rest,site,saved. exact (conj Shape (conj Start (conj Remain (conj Actual Back)))).
    * right. right. right. split;[|exact (conj Empty Advanced)].
      exact (proj2 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Model))).
Qed.

From CppL Require Import NativeUnrTableBuildMonomials NativeUnrTableSave.
From CppL Require NativeUnrTablePathCoverage.

Lemma next_operand_room : forall M a ds limits G r St arg w sign v U,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  Linear.svalues St = [] -> 0 < List.length (Linear.svars St) ->
  NativeKernelLinearMembers.value_good ds limits G St arg w sign v U ->
  NativeUnrTablePathCoverage.cache_room 0 U.
Proof.
  intros * Built Empty Enough (_ & ys & c & e & _ & _ & _ & _ & fuel & Compute).
  destruct (NativeKernelLinearConstraints.builder_state_fits _ _ _ _ _ _ _ Built)
    as (_ & _ & _ & _ & _ & _ & _ & Valid & _).
  pose proof (proj2 (proj1 (NativeUnrTablePathCoverage.translation_accounts
    (signature_of ds) (NativeKernelInterface.body_of ds) G (S (max_term_depth limits)) fuel)
      St arg w sign U e (Compute fuel (Nat.le_refl _)) Valid)) as Growth.
  unfold NativeUnrTablePathCoverage.value_growth in Growth.
  rewrite Empty in Growth. cbn [List.length] in Growth.
  unfold NativeUnrTablePathCoverage.cache_room. lia.
Qed.

(* A literal uses the same insertion and release even if the caller has
   already cached another operand. The saved frame fixes both continuations. *)
Lemma constant_to_caller : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest pre pt e tail picks own out F d term ty n f key V M tick
    ds limits G level St w sign t value ret K (st : state) arg,
  let x := Semantics.twrap w sign value in
  let U := Linear.with_value St w sign t (Linear.enone x) in
  let env := prepared_env a term ty n f key in
  let cmd := save_call a key (S d) (save_resume (expression_names env d) (fun u => Leave (prepared_exit n u))) in
  let start := at_host i picks own out cmd (expression_stack d F) in
  calling (snd z) = Some dest -> es = pre ++ e :: tail ->
  runs (initial i init) pre pt -> runs pt (e :: tail) z ->
  calling (snd pt) = Some start ->
  client_at i start (picks,Running cmd (expression_stack d F) (State (save_heap (S d) 0 [] x ((d,V)::M)) tick)) ->
  a < d -> key < d -> S level <= fuel_bound ->
  NativeUnrTableBuildBoundary.value_frame a n F M ->
  value_caller a (memory st) (S level) ret K ds limits G St arg w sign F M (w,sign,t) ->
  cache_space St ->
  fetch M (at_cell key) = Some (enc_typed w sign t) -> NativeKernelLinearValues.key_fits (w,sign,t) ->
  Linear.find_value (Linear.svalues St) w sign t = None ->
  Normalize.read w sign t = ([],value) -> Syntax.int_ty_ok w sign = true -> fits_wide value ->
  read_exit i init es z a own n F M [] x d key /\
  caller_read_at level i init es z a own n F M [] x
    (fun k' K' R origin choices c => k' = ret /\ K' = K /\ NativeKernelLinearMembers.moved a (memory st) R /\
      through_calls i init pre origin (cache_put a) /\ recorded_cache i init es z a R origin /\
      NativeKernelLinearMembers.value_good ds limits G St arg w sign (enc_expression [] x) U /\
      NativeKernelLinear.builder_at R a ds limits G (S level) U).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Whole Reach Ended Call Done Low Time Amount Frame
    (Name & Model & Base) Room Key Valid Missing Shape Width Bound.
  assert (Normalized : t = Normalize.norm (signature_of ds) (NativeKernelInterface.body_of ds)
    (S (max_term_depth limits)) arg) by exact (f_equal (@snd (nat*bool) Syntax.term) Name).
  destruct (literal_saved_in_run_with i init es z a Ready Ow Fit Earlier Prior _ pre pt e tail picks own out F d term ty n f key V M tick
    ds limits G level St w sign t value
    (fun _ _ R later _ _ => through_calls i init pre later (cache_put a) /\ recorded_cache i init es z a R later /\
       NativeKernelObjects.fits_wide x /\ expr_same [] x (Linear.enone x) /\
      NativeKernelLinear.builder_at R a ds limits G (S level) (Linear.with_value St w sign t (Linear.enone x)))
    End Whole Reach Ended Call Done Low Time
    Amount Frame Model Room Key Valid Shape Width Bound
    (fun _ _ _ _ _ _ _ _ _ _ _ _ Wide Same New _ _ _ _ Writes Recorded => conj Writes (conj Recorded (conj Wide (conj Same New)))))
    as (Back & f1 & w1 & s1 & t1 & k1 & K1 & L1 & choices & N1 & c & R & Old & Order & Stack &
      Heap & Move & LevelR & Retained & Rows & origin & Returned & Carry & Write & Recorded & Wide & SameExpr & New).
  destruct Base as (n0 & f0 & t0 & N0 & Take & From & Memory).
  rewrite Stack in From. rewrite Heap in Memory.
  pose proof (f_equal (@skipn NativeUnrMachine.frame 4) From) as Same.
  change (Caller k1 :: K1 = Caller ret :: K) in Same. injection Same as -> ->.
  pose proof (f_equal (@skipn (nat * cell) 3) Memory) as Tail.
  change (L1 = N0) in Tail. subst L1.
  assert (Changed : NativeKernelLinearMembers.moved a (memory st) R).
  { destruct Move as [cl ->]. apply NativeKernelLinearMembers.moved_step.
    exact (proj1 (NativeKernelLinearMembers.level_assigned _ _ _ _ Take)). }
  assert (GoodValue : NativeKernelLinearMembers.value_good ds limits G St arg w sign (enc_expression [] x)
    (Linear.with_value St w sign t (Linear.enone x))).
  { split;[exact Width|]. exists [],x,(Linear.enone x).
    split;[reflexivity|]. split;[exact SameExpr|]. split;[constructor|]. split;[exact Wide|].
    exists 1. intros [|l] Large;[lia|].
    exact (NativeKernelLinearValueModel.value_constant_model _ _ _ _ _ _ _ _ _
      Normalized Missing l value Shape). }
  split;[exact Back|]. exists f1,w1,s1,t1,ret,K,N0,choices,N1,c,R.
  split;[exact Old|]. split;[exact Order|]. split;[exact Stack|]. split;[exact Heap|].
  split;[exact Move|]. split;[exact LevelR|]. split;[exact Retained|]. split;[exact Rows|].
  exists origin. split;[exact Returned|]. split;[exact Carry|]. split;[reflexivity|]. split;[reflexivity|].
  exact (conj Changed (conj Write (conj Recorded (conj GoodValue New)))).
Qed.

(* The second argument can reuse the first argument's row, insert a
   constant of its own, or enter a factor at the original call depth. *)
Definition operand_delivery :=
  NativeCxxLogic.heap -> list event -> (nat -> nat) -> nat -> list (nat * Z) -> Z -> Prop -> Prop.

Definition second_operand_cases (finish : operand_delivery) i init es z a own ret K M term ty ds limits G level St arg w sign pre
    (resume : list event -> (nat -> nat) -> nat -> nat -> nat -> nat -> nat -> Normalize.poly ->
       list Syntax.term -> list NativeUnrMachine.frame -> NativeCxxLogic.heap -> Prop) :=
  (exists later picks c ys v,
    only_reads i init pre later /\ recorded_cache i init es z a M later /\
    NativeKernelLinearMembers.value_good ds limits G St arg w sign (enc_expression ys v) St /\
    finish M later picks c ys v (result_at later i init es z picks own ret K (State M c)
      (Normal (NativeUnrTableSubtractText.successful ys v)))) \/
  exists F L key n f t d,
    let poly := Normalize.read w sign t in
    let env := prepared_env a term ty n f key in let J := expression_stack d F in
    let cells := expression_cells L d w sign poly 0 [] 0 in
    a < S key /\ S key < d /\ NativeCxxLogic.below d L /\
    NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch L (at_cell key) = Some (enc_typed w sign t) /\
    fetch L (at_cell f) = Some (norm_value t) /\ fetch L ty = Some (type_value w sign) /\
    NativeUnrTableBuildBoundary.return_lookup (actual i) n F L ret K M early_value /\
    NativeUnrTableBuildBoundary.value_frame a n F L /\
    value_caller a M (S level) ret K ds limits G St arg w sign F L (w,sign,t) /\
    Linear.find_value (Linear.svalues St) w sign t = None /\
    Syntax.int_ty_ok w sign = true /\ NativeKernelLinear.polynomial_fits w sign poly /\
    factor_declaration i init es J /\
    match fst poly with
    | [] =>
      let x := Semantics.twrap w sign (snd poly) in
      let U := Linear.with_value St w sign t (Linear.enone x) in
      (prior_tree i init es d /\ previous_write i init es) \/
      exists start, only_reads i init pre start /\
        read_exit i init es z a own n F L [] x d key /\
        caller_read_at level i init es z a own n F L [] x
          (fun k' K' R origin choices c => k' = ret /\ K' = K /\ NativeKernelLinearMembers.moved a M R /\
            through_calls i init start origin (cache_put a) /\ recorded_cache i init es z a R origin /\
            NativeKernelLinearMembers.value_good ds limits G St arg w sign (enc_expression [] x) U /\
            finish R origin choices c [] x (NativeKernelLinear.builder_at R a ds limits G (S level) U))
    | (fs,_) :: _ =>
      exists start picks tick,
        S (S d) <= tick /\ only_reads i init pre start /\ recorded_cache i init es z a cells start /\
        NativeKernelLinear.builder_at cells a ds limits G level St /\
        fetch cells ty = Some (type_value w sign) /\
        resume start picks tick n f key d poly fs J cells
    end.

Definition second_operand_from i init es z a own ret K M term ty ds limits G level St arg w sign pre
    (resume : list event -> (nat -> nat) -> nat -> nat -> nat -> nat -> nat -> Normalize.poly ->
       list Syntax.term -> list NativeUnrMachine.frame -> NativeCxxLogic.heap -> Prop) :=
  value_declined i init es z own ret K M \/
  second_operand_cases (fun _ _ _ _ _ _ H => H) i init es z a own ret K M term ty ds limits G level St arg w sign pre resume.

Definition second_operand_read i init es z a own ret K M term ty ds limits G level St arg w sign pre :=
  second_operand_from i init es z a own ret K M term ty ds limits G level St arg w sign pre
    (fun start picks tick n f key d poly _ J cells =>
      result_at start i init es z picks own (fun _ => next_operand a term ty n f key d w poly)
        J (State cells tick) (Normal (RVal VUnit))).

Lemma second_operand_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own ret K M term ty ds limits G level St arg w sign pre,
  S level <= fuel_bound -> cache_space St ->
  value_declined i init es z own ret K M \/
    lookup_returned i init es z a own ret K M term ty ds limits G (S level) St arg w sign pre ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  second_operand_read i init es z a own ret K M term ty ds limits G level St arg w sign pre.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Amount Room
    [Failed|(picks & F & L & resume & key & n & f & t & c & rows & g & prefix & Flow & Recorded & Time & Low &
      _ & Valid & Key & Norm & Ty & Apart & Restore & Frame & Caller & Map & Reply)].
  { right. left. exact Failed. }
  destruct Reply as [[Missing (entry & suffix & site & h & Cut & Beg & Rest & Point & At)]|
     (ix & ys & v & expr & follow & _ & _ & _ & _ & _ & _ & Good & _ & later & More & Saved & Done)].
  2: { right. right. left. eexists later,picks,_,ys,v.
       exact (conj (through_join _ _ _ _ _ _ Flow More) (conj Saved (conj Good Done))). }
  pose proof (proj1 (proj2 Caller)) as Model.
  change (NativeKernelLinear.builder_at L a ds limits G level St) in Model.
  destruct (polynomial_walk i init es z a _ own ret K M (List.length prefix) early_value prefix entry suffix
    picks h F L key term ty n f w sign t ds limits G level St c site Ow Fit End Cut Beg Rest Point At
    Model Low Time Valid Norm Ty Restore (Nat.le_refl _)) as
    [(last & y & post & sigma & live & d & answer & Shape & Start & Remain & _ & _ & Back & Seen & Error)|
     (Width & Poly & d & tau & events & last & y & post & sigma & tick & trail & out & call & tail &
       Later & Below & Walk & Back & Active & Read & Parts & Skip & Rem & Suffix & Steps & Ended & AtCall &
       Late & More & Done & Declared & Birth & Exit)].
  { right. left. exists sigma,d,answer. split;[exact Error|].
    destruct Back as [st Back]. exists last,y,post,st,live.
    exact (conj Shape (conj Start (conj Remain (conj Back Seen)))). }
  set (start := prefix ++ events ++ trail).
  set (stack := expression_stack d F) in *.
  set (poly := Normalize.read w sign t) in *.
  set (action := next_operand a term ty n f key d w poly) in *.
  set (first := at_host i sigma own out action stack) in *.
  assert (Whole : es = start ++ tail) by (unfold start;now rewrite Cut,Parts,Suffix,!app_assoc).
  pose proof (routed_join _ _ _ _ _ Skip Steps) as Reach.
  pose proof (routed_join _ _ _ _ _ Beg Reach) as Here.
  pose proof (walks_together _ _ _ Walk _ _ More) as Trace.
  pose proof (unarmed_gap _ _ _ Trace entry site call Point Reach) as Arrived.

  assert (Origin : on_client entry (at_host i picks own h
    (cache_missing (prepared_env a term ty n f key) (prepared_exit n)) F)) by (exists site;now rewrite Point).
  assert (Reads : only_reads i init prefix start).
  { exact (through_client _ _ _ _ _ _ _ _ Beg Origin Trace). }
  pose proof (through_join _ _ _ _ _ _ Flow Reads) as Total.
  pose proof (cache_through_terms _ _ _ _ _ _ _ _ Recorded (reads_terms_only _ _ _ _ Reads)) as LaterCache.
  assert (Continue : (match fst poly with
    | [] =>
      let x := Semantics.twrap w sign (snd poly) in
      let U := Linear.with_value St w sign t (Linear.enone x) in
      (prior_tree i init es d /\ previous_write i init es) \/
      exists start0, only_reads i init pre start0 /\
        read_exit i init es z a own n F L [] x d key /\
        caller_read_at level i init es z a own n F L [] x
          (fun k' K' R origin choices clock => k' = ret /\ K' = K /\ NativeKernelLinearMembers.moved a M R /\
            through_calls i init start0 origin (cache_put a) /\ recorded_cache i init es z a R origin /\
            NativeKernelLinearMembers.value_good ds limits G St arg w sign (enc_expression [] x) U /\
            NativeKernelLinear.builder_at R a ds limits G (S level) U)
    | (_,_) :: _ =>
      let cells := expression_cells L d w sign poly 0 [] 0 in
      exists start0 picks0 tick0, S (S d) <= tick0 /\ only_reads i init pre start0 /\
        recorded_cache i init es z a cells start0 /\
        NativeKernelLinear.builder_at cells a ds limits G level St /\
        fetch cells ty = Some (type_value w sign) /\
        result_at start0 i init es z picks0 own (fun _ => action) stack (State cells tick0) (Normal (RVal VUnit))
    end) -> second_operand_read i init es z a own ret K M term ty ds limits G level St arg w sign pre).
  { intro Run. right. right. exists F,L,key,n,f,t,d.
    split;[exact Low|]. split;[lia|]. split;[exact Below|]. split;[exact Valid|]. split;[exact Key|].
    split;[exact Norm|]. split;[exact Ty|]. split;[exact Restore|]. split;[exact Frame|].
    split;[exact Caller|]. split;[exact Missing|]. exact (conj Width (conj Poly (conj Declared Run))). }
  unfold action,poly in *. clear action poly.
  destruct (Normalize.read w sign t) as [[|[fs0 cf0] items] v] eqn:Shape.
  - assert (Call : calling (snd call) = Some first) by (rewrite Arrived;reflexivity).
    destruct tail as [|e tail].
    + rewrite app_nil_r in Whole.
      destruct (literal_history _ _ _ Ready Ow Fit Earlier start call sigma own out _ stack d
        ltac:(rewrite <- Whole;reflexivity) Call (Birth eq_refl)) as [History|Known].
      { right. apply Continue. left. apply (tree_written _ _ _ _ Ready Ow Fit Earlier Prior). now rewrite Whole. }
      assert (Same : call = z) by (inversion Ended;reflexivity).
      assert (EqCall : Some (at_host i rho held mem op J) = Some first) by (rewrite <- End,<- Same;exact Call).
      injection EqCall as E1 E2 E3 E4 E5. subst rho op J held mem.
      pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Done) as Source.
      assert (Access : cache_access i init (List.length es) (fst (fst z)) (src own out) a).
      { left. left. left. refine (LaterCache _ _ _ _).
        - apply (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier). split;[exact Path|].
          destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ Active) as [cl Stored].
          rewrite Source. exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Stored)).
        - intros p x tau0 own0 h0 K0 id args k0 Beg0 Short From. rewrite Whole in Short.
          exact (False_rect _ (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ From Short))).
        - rewrite Source. unfold operand_cells,expression_cells. cbn [memory].
          rewrite !NativeCxxLogic.fetch_there by (change (root _) with a;lia). reflexivity. }
      left. right. right. left. rewrite Same in Known. rewrite Source in Known,Access |- *.
      exact (literal_saving_with _ _ _ _ a L key term ty n f w sign t ds limits G level St d tick v
        Below Model Ty Room Valid ltac:(lia) Key Access (or_introl Known)).
    + right. apply Continue. right. exists start. split;[exact Total|].
      refine (constant_to_caller i init es z a Ready Ow Fit Earlier Prior _ start call e tail sigma own out F d
        term ty n f key (Cell 0 (NativeUnrTablePathValue.read_object w sign ([],v))) L tick ds limits G
        level St w sign t v ret K (State M 0) arg End Whole Here Ended Call Done ltac:(lia) ltac:(lia)
        Amount Frame Caller Room Key Valid Missing Shape Width (NativeKernelLinearSteps.residue_wide _ _ _ Width (proj1 (proj2 Poly)))).
  - right. apply Continue. exists start,sigma,tick. split;[exact Late|]. split;[exact Total|].
    split.
    + refine (cache_in_memory _ _ _ _ _ _ _ _ LaterCache _).
      unfold expression_cells. rewrite !NativeCxxLogic.fetch_there by (change (root _) with a;lia). reflexivity.
    + split;[exact Active|]. split;[exact Read|]. exists call,tail,site,out.
      exact (conj Whole (conj Here (conj Ended (conj Arrived Done)))).
Qed.

Definition reading_value i init es z own a state op r St tau term ty ret K st :=
  value_started i init es z own a tau term ty ret K st /\
  (lost_lookup i init es z a op state \/ value_continued i init es z a own r St ty ret K st).


(* The recursive variable call borrows its factor vector.  A hit restores
   the same expression stack and fuel cell.  A miss keeps the debit and
   the map history at the actual registration command. *)
Definition borrowed_result (cache_start : option nat) (finish : nat -> Prop) i init es z a own ty q k K L c w s fs ds limits G r St :=
  let u := Normalize.rfactors w s fs in
  let tables := (map division_row (Linear.sdivs St),Linear.svarmap St) in
  exists picks d,
    (exists idx, Linear.find_var (Linear.svarmap St) w s u = Some idx /\
       guarded_result cache_start i init es z a tables picks own k K (State L d) (Normal (as_index idx))) \/
    (exists P b rest,
       let N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true) in
       kernel_function 443 = Some (variable_method (SSeq find_stmt rest)) /\
       a < c /\ S (S c) <= b /\ b < d /\ took_level a L (S r) P /\
       NativeKernelLinearValues.key_fits (w,s,u) /\
       NativeKernelLinear.builder_at N a ds limits G r St /\
       Linear.find_var (Linear.svarmap St) w s u = None /\
       guarded_result cache_start i init es z a tables picks own (fun _ => on_miss a (borrowed ty q) c b rest)
         (Automatic b :: division_stack c k K) (State N d) (Normal (RVal VUnit)) /\
       ((~fits_index (List.length (Linear.svars St)) /\
         guarded_result cache_start i init es z a tables picks own k K
           (State L (NativeUnrTablePathRepeat.diagnostic_clock (actual i) (S d) full_message))
           (NativeUnrTableVariableInsertion.full_failure (actual i) (S d))) \/
        guarded_registration cache_start i init es z a own (borrowed ty q) c (division_stack c k K) N b w s u ds limits G r St /\ finish b)).

Lemma recursive_factor : forall (cache_start : option nat) i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall pre data site suffix tau own h k K L c ty q w s fs ds limits G r St,
  let cmd := borrow_call a ty q k in let first := at_host i tau own h cmd K in
  let x := (data,(A.outside false site first,0)) in
  es = pre ++ suffix -> runs (initial i init) pre x -> runs x suffix z ->
  client_at i first (tau,Running cmd K (State L c)) ->
  NativeKernelLinear.builder_at L a ds limits G (S r) St ->
  fetch L ty = Some (type_value w s) -> root ty <> a ->
  fetch L q = Some (NativeUnrTablePathProduct.factor_vector fs) ->
  root q <> a -> NativeCxxValue.path q <> [] ->
  Syntax.int_ty_ok w s = true -> fs <> [] -> fits_size (List.length fs) ->
  every NativeKernelTrees.term_fits fs ->
  division_guard cache_start i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) pre ->
  forall finish : nat -> Prop,
  (forall P b, let u := Normalize.rfactors w s fs in
    let N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true) in
    took_level a L (S r) P -> S (S c) <= b -> fetch N ty = Some (type_value w s) ->
    Linear.find_var (Linear.svarmap St) w s u = None ->
    guarded_registration cache_start i init es z a own (borrowed ty q) c (division_stack c k K) N b w s u ds limits G r St ->
    row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/ finish b) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  borrowed_result cache_start finish i init es z a own ty q k K L c w s fs ds limits G r St.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path.
  intros * Cut Beg Rem At Active Ty Away Arg Other Proper Width Nonempty Size Good Guard finish Continue.
  destruct (factor_key i init es z Ready Ow Fit Earlier _ pre data site suffix tau own h k K L c
    a ty q w s fs ds limits G r St End Cut Beg Rem At Active Ty Away Arg Other Proper Width Nonempty Size Good)
    as (frontier & D & later & picks & live & P & b & rest & Split & Go & Rest & Seen & Full &
      Route & Site & Old & Later & Debit & Key & New).
  set (u := Normalize.rfactors w s fs) in *.
  set (after := found_after a (borrowed ty q) c rest w s u b).
  set (frames := Automatic b :: division_stack c k K).
  set (N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true)).
  assert (Find : guarded_result cache_start i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St)
    picks own (fun _ => find_call a b after) frames (State N (S b)) (Normal (RVal VUnit))).
  { exists (pre ++ frontier). split.
    - exact (guard_reads cache_start _ _ _ _ _ _ _ _ Guard
        (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Full)).
    - eexists _,later,site,live. split;[now rewrite Cut,Split,app_assoc|].
      split;[exact (routed_join _ _ _ _ _ Beg Go)|]. exact (conj Rest (conj eq_refl Seen)). }
  destruct (guarded_key_lookup cache_start _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    picks own N frames b (borrowed ty q) c rest ds limits G r St w s u ltac:(lia) New
    (NativeCxxLogic.fetch_here _ _ _ [] _) Key Find)
    as [Done|(sigma & clock & Time & Found)];[now left|].
  destruct Found as [[Correct Miss]|(ix & gen & read & idx & Known & Hit & Source & Selected)].
  - assert (Typed : fetch N ty = Some (type_value w s)).
    { pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty (running_below _ _ _ _ _ _ _ _ At)) as Below.
      destruct (proj1 (NativeKernelLinearMembers.level_assigned _ _ _ _ Debit)) as [cl Change].
      unfold N,frame_at. cbn [born memory next].
      rewrite !NativeCxxLogic.fetch_there by lia.
      rewrite Change. unfold fetch. now rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. }
    destruct (register_guarded_key cache_start i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
      sigma own (borrowed ty q) c (division_stack c k K) N b (S (S clock)) rest w s u ds limits G r St
      Site Old Later ltac:(lia) New Typed (NativeCxxLogic.fetch_here _ _ _ [] _) Correct Width Key Miss)
      as [Done|Next];[now left|].
    enough (Processed : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
      let tables := (map division_row (Linear.sdivs St),Linear.svarmap St) in
      let d := S (S clock) in
       ((~fits_index (List.length (Linear.svars St)) /\
         guarded_result cache_start i init es z a tables sigma own k K
           (State L (NativeUnrTablePathRepeat.diagnostic_clock (actual i) (S d) full_message))
           (NativeUnrTableVariableInsertion.full_failure (actual i) (S d))) \/
        guarded_registration cache_start i init es z a own (borrowed ty q) c (division_stack c k K) N b w s u ds limits G r St /\ finish b)).
    { destruct Processed as [Done|Reply];[now left|right].
      exists sigma,(S (S clock)). right. exists P,b,rest.
      split;[exact Site|]. split;[exact Old|]. split;[exact Later|]. split;[lia|].
      split;[exact Debit|]. split;[exact Key|]. split;[exact New|]. split;[exact Correct|]. exact (conj Miss Reply). }
    destruct Next as [(Limit & fail & Exit & Refusal)|Registered].
    2: { destruct (Continue P b Debit Later Typed Correct Registered) as [Done|Reply];[now left|right].
         right. exact (conj Registered Reply). }
    right;left.
    split;[exact Limit|].
    refine (guarded_advance cache_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (NativeUnrTablePathRepeat.diagnostic_cost (S (S (S clock))) full_message) _ End Refusal _).
    exact (NativeUnrTableVariableInsertion.full_return (actual i) a L c P r b (enc_typed w s u)
      (S (S (S clock))) k K fail Old (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Debit))
      (undo_level _ _ _ _ _ _ _ _ Active Debit) Exit).
  - right. exists sigma,(S (S clock)). left. exists idx. split;[exact Known|].
    set (selected := NativeUnrSource.row_at (stamped gen (vars a)) ix).
    refine (guarded_advance cache_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End Selected _).
    exact (return_reference (actual i) a c P r L b (enc_typed w s u) clock ix gen k K read selected idx Old
      (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Debit))
      (undo_level _ _ _ _ _ _ _ _ Active Debit) Hit Source ltac:(discriminate)).
Qed.

From CppL Require Import NativeUnrTableBuildMonomials NativeUnrTableSave.

From CppL Require NativeUnrTableScaleReturn NativeUnrTableSubtractReference.
Local Abbreviation opening_trace :=
  (@NativeUnrTableClientPath.following BeforeGive event NativeUnrTableSubtractReference.ask_event
    NativeUnrTableSubtractReference.write_event).

(* The returned Expression is taken by the operand. The next local
   Expression starts with no tree in transit, even after a cache write. *)
Lemma opened_terms : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest pre choices own ret K R c rows x d,
  calling (snd z) = Some dest ->
  result_at pre i init es z choices own ret K (State R c)
    (Normal (NativeUnrTableSubtractText.successful rows x)) ->
  (exists take F U k,
    let v := NativeUnrTablePathConverted.operand_box true (enc_expression rows x) in
    ret (RVal v) = Begin v take /\
    opening_trace (actual i) [] (Running (Begin v take) K (State R c))
      (Running (Begin (enc_expression [] 0) k) F (State U (S d)))) ->
  factor_declaration i init es (expression_stack d []) /\ ~ prior_tree i init es d.
Proof.
  intros * Ready Ow Fit Earlier. intros * End
    ([data point] & post & site & h & Cut & Start & Rem & Here & At)
    (take & F & U & k & Head & Trace).
  set (v := NativeUnrTablePathConverted.operand_box true (enc_expression rows x)) in *.
  set (first := at_host i choices own h (Begin v take) K).
  change (point = (A.outside false site
    (at_host i choices own h (ret (RVal v)) K),0)) in Here.
  change (client_at i (at_host i choices own h (ret (RVal v)) K)
    (choices,Running (ret (RVal v)) K (State R c))) in At.
  rewrite Head in Here,At. subst point.
  destruct (Trace (turn (actual i))) as (front & Enter & Quiet).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Enter
    by (generalize (actual i);intros [];reflexivity).
  set (mid := Begin (enc_expression [] 0) k).
  destruct (NativeUnrTableScaleReturn.traced_client i choices own h (Begin v take) K R c front mid F U (S d)
    At (before_give_client _ _ _ _ Enter)) as (live & Walk & Seen).
  destruct (client_prefix _ _ _ Walk data site post z dest Rem End) as (r & tail & Split & Prefix & Rest).
  set (next_call := at_host i choices own live mid F) in *.
  set (y := (r,(A.outside false site next_call,0))) in *.
  pose proof (routed_join _ _ _ _ _ Start Prefix) as Middle.
  assert (Len : es = (pre ++ front) ++ tail) by now rewrite Cut,Split,app_assoc.
  split;[exact (NativeUnrTableWrapRegistration.declared_at i init es z (pre ++ front) r site choices own live F k U d
    dest tail Len Middle Rest End Seen [])|].
  assert (NoTree : outgoing (fst r) = None).
  { destruct At as ((_ & Visible) & (_ & _ & _ & Tags) & _).
    destruct (replayed _ _ _ _ Enter I choices own h Visible Tags) as (raw & Flow & _).
    refine (opened_expression_consumed i choices own h K take data site front y _ v
      (NativeCxxValue.member (extend 0 (at_cell (next (client h))) PSome) F_terms)
      (match rows with [] => true | _ => false end) Prefix Flow Quiet _ _).
    - intros ->. inversion Enter.
    - destruct rows;reflexivity. }
  assert (Clock : next (client live) = S d).
  { rewrite <- (NativeUnrBufferHost.view_next own live). change (next (src own live) = S d).
    rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen). reflexivity. }
  intros (old & more & other & mark & picks & owner & saved & J & cb & History & Prior & Time & Pending).
  pose proof (routed_join _ _ _ _ _ Middle Rest) as Full.
  rewrite <- Len,History in Full.
  pose proof (drop_walk _ _ _ _ _ Prior _ _ Full) as Steps.
  destruct tail as [|e tail].
  { inversion Rest;subst. discriminate End. }
  inversion Rest as [|? ev [t w] ? ? One _];subst ev.
  inversion Steps as [|? ev [t' w'] ? ? Two _];subst ev.
  assert (Short : List.length (pre ++ front) <= List.length es) by (rewrite Len,!length_app;lia).
  assert (Early : List.length old <= List.length es) by (rewrite History,length_app;lia).
  destruct r as [A1 B1],other as [A2 B2].
  destruct (NativeUnrTableLastCache.same_advancing_step _ _ _ Ready Ow Fit Earlier _ _ _ _ Middle Prior Short Early
    _ _ _ _ One Two) as [Same _].
  - change (next (client live) + 0 = next (client saved) + 0). now rewrite Clock,Time.
  - change (next (client live) + 0 < NativeUnrTablePosted.clock w). rewrite Nat.add_0_r.
    exact (declaration_time _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ One).
  - change (next (client saved) + 0 < NativeUnrTablePosted.clock w'). rewrite Nat.add_0_r.
    exact (declaration_time _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Two).
  - apply Pending. cbn [fst] in NoTree.
    pose proof (f_equal (fun state : NativeUnrTableRouting.point => fst (fst state)) Same) as Eq.
    change (A1 = A2) in Eq. change (detached A2 = Leaf). subst A2. unfold detached. now rewrite NoTree.
Qed.

Definition insertion_returned i init es z choices own at_call f key ix k K L :=
  let clock := S (S f) in
  let body := (f,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: L in
  let after := State body (S clock) in
  let answer := Normal (put_answer (stamped 1 (terms f)) 0 true) in
  serve (actual i) clock 0 [Row (i_key T_terms) (i_value T_terms)] = None /\
  exists prefix entry suffix out h,
    let target := response_point (actual i) choices own h (fun _ => k) K answer 0 in
    terms_only i init at_call prefix /\
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\ runs entry suffix z /\
    snd entry = (A.outside false out target,0) /\
    client_at i target (choices,Running k K after) /\
    stored_terms (fst (fst entry)) f [(ix,1%Z)] /\
    fetch L key = Some (V_index ix).

Lemma insert_return_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall at_call choices own d key ix k K L,
  let f := S d in let M := (f,Cell 0 (enc_expression [] 0)) :: L in
  let cmd := single_call f key k in
  factor_declaration i init es (expression_stack d []) -> ~ prior_tree i init es d ->
  fetch L key = Some (V_index ix) -> root key < f -> fits_index ix ->
  result_at at_call i init es z choices own (fun _ => cmd) K (State M (S (S f))) (Normal (RVal VUnit)) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  insertion_returned i init es z choices own at_call f key ix k K L.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Beg Clear Read Low Size
    ([data point] & post & site & h & Cut & Start & Rem & Here & At).
  set (request := at_host i choices own h cmd K).
  change (point = (A.outside false site request,0)) in Here. subst point.
  change (client_at i request (choices,Running cmd K (State M (S (S f))))) in At.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as View.
  assert (Ix : fetch M key = Some (V_index ix)).
  { unfold M. now rewrite NativeCxxLogic.fetch_there by lia. }
  destruct post as [|e rest].
  { left. rewrite app_nil_r in Cut. subst at_call.
    set (pt := (data,(A.outside false site request,0))) in *.
    assert (Eq : pt = z) by now inversion Rem.
    rewrite <- Eq in End. change (Some request = Some (at_host i rho held mem op J)) in End. unfold request in End.
    injection End as Eq1 Eq2 Eq3 Eq4 Eq5. subst rho op J held mem.
    destruct (declared_empty _ _ _ Ready Ow Fit Earlier Prior d [] data site choices own h cmd K M
      (S (S f)) Beg Start At (NativeCxxHeapLogic.lookup_cons_eq _ _ _)) as [Bad|(slot & tag & Addr & Stored)].
    - contradiction.
    - left. left. intros _ _ _ _. rewrite <- Eq,View.
      assert (Wide : NativeKernelObjects.fits_wide 1) by (unfold NativeKernelObjects.fits_wide;lia).
      refine (NativeUnrTableScaleReturn.append_link (fst data) f 0 ix M (S (S f)) [] 0 key
        (RVal (V_wide 1)) 1 (fun _ => k) (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Ix Size Wide _ _ _).
      + apply NativeUnrTableNaturalInsert.EmplaceValue. exact (simple_wide _ Wide).
      + exact (ordered_keys [] ltac:(constructor) I).
      + exists slot,tag,Leaf. exact (conj Addr (conj Stored eq_refl)). }
  assert (Lt : List.length at_call < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
  assert (Empty : fetch M (terms f) = Some (map_value T_terms [])).
  { unfold M,terms. eapply NativeCxxLogic.fetch_member;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity]. }
  destruct (single_return_place i init (List.length es) Ready Ow Fit Earlier Prior at_call data site e rest z _
    choices own h K k L f key ix Lt Start Rem End View Ix Size Empty)
    as (events & y & post & out & saved & Split & Head & Tail & Back & Save & Seen & Update &
       (slot & tag & tree & stamp & Addr & Stored & Map) & from & Found & Text).
  assert (Len : es = (at_call ++ events) ++ post) by now rewrite Cut,Split,app_assoc.
  pose proof (routed_join _ _ _ _ _ Start Head) as Before.
  unfold single_result in Back,Seen,Map.
  destruct (serve (actual i) (S (S f)) 0 [Row (i_key T_terms) (i_value T_terms)]) as [err|] eqn:Cost.
  { exfalso. refine (no_thrown_result _ _ _ _ Ready Ow Fit Earlier choices own (fun _ => k) K
      (State M (S (S (S f)))) err _ End (serve_kind _ _ _ _ _ Cost) _).
    exists (at_call ++ events),y,post,out,saved. exact (conj Len (conj Before (conj Tail (conj Back Seen)))). }
  right. split;[exact Cost|]. exists (at_call ++ events),y,post,out,saved.
  split.
  { refine (through_member i init at_call _ _ from events out _ choices own h K 137
      [RLoc (terms f);RLoc key;RVal (V_wide 1)] (fun _ => k)
      terms_receiver Start eq_refl eq_refl _ Found Text).
    right. exists f. eexists. reflexivity. }
  split;[exact Len|]. split;[exact Before|]. split;[exact Tail|]. split;[exact Back|].
  split;[exact Seen|]. split;[|exact Read].
  exists slot,tag,tree. split;[rewrite Save;exact Addr|]. split;[exact Stored|].
  pose proof (map_fetch _ _ _ _ _ Map) as Fetch.
  unfold fetch in Fetch. change (root (terms f)) with f in Fetch.
  cbn [fst memory] in Fetch. rewrite NativeCxxHeapLogic.lookup_cons_eq in Fetch.
  change (Some (map_value T_terms (enc_terms [(ix,1%Z)])) = Some (map_value T_terms (rows tree))) in Fetch.
  injection Fetch as E. exact (eq_sym E).
Qed.

Local Abbreviation insert_position :=
  (nat -> NativeCxxLogic.heap -> NativeCxxValue.value ->
    nat * place * nat * command * list NativeUnrMachine.frame * NativeCxxLogic.heap)%type.

Definition insertion_ready E ret K c R v (resume : insert_position) :=
  let '(d,key,ix,k,F,L) := resume c R v in
  let start := NativeUnrTablePathConverted.operand_box true v in
  let next := single_call (S d) key k in
  let N := State ((S d,Cell 0 (enc_expression [] 0)) :: L) (S (S (S d))) in
  passage E [] (Running (ret (RVal start)) K (State R c)) (Running next F N) /\
  fetch L key = Some (V_index ix) /\ root key < S d /\
  exists take J U cb, ret (RVal start) = Begin start take /\
    opening_trace E [] (Running (Begin start take) K (State R c))
      (Running (Begin (enc_expression [] 0) cb) J (State U (S d))).

(* Keep the particular table given back by the recursive call. The
   insertion that follows creates a second Expression in a different cell. *)
Definition installed_operand i init es depth c start :=
  exists pre data site choices own h k K post,
    let pt := (data,(A.outside false site (at_host i choices own h (Begin start k) K),0)) in
    es = pre ++ post /\ runs (initial i init) pre pt /\
    next (client h) = c /\ installed_count (fst data) c start (NativeUnrTableExpressionFrame.terms_at depth c) 0.

Definition delivered_operand i init es c v :=
  exists x, v = enc_expression [] x /\
    installed_operand i init es 1 c (NativeUnrTablePathConverted.operand_box true v).

Lemma delivered_at_begin : forall i init es z choices own origin ret K R c x resume,
  result_at origin i init es z choices own ret K (State R c)
    (Normal (NativeUnrTableSubtractText.successful [] x)) ->
  carried_at i init origin [] ->
  insertion_ready (actual i) ret K c R (enc_expression [] x) resume ->
  delivered_operand i init es c (enc_expression [] x).
Proof.
  intros * ([data point] & post & site & h & Cut & Beg & Rest & Here & At)
    (y & tree & Run & Off & Rows).
  assert (Same : y = (data,point)).
  { rewrite <- (List.app_nil_r origin) in Beg.
    pose proof (drop_walk _ _ _ _ _ Run _ _ Beg) as Empty. now inversion Empty. }
  subst y. unfold insertion_ready.
  destruct (resume c R (enc_expression [] x)) as [[[[[d key] ix] k] F] L].
  intros (_ & _ & _ & take & J & U & cb & Call & _).
  set (v := NativeUnrTablePathConverted.operand_box true (enc_expression [] x)) in *.
  change (point = (A.outside false site (at_host i choices own h (ret (RVal v)) K),0)) in Here.
  change (client_at i (at_host i choices own h (ret (RVal v)) K)
    (choices,Running (ret (RVal v)) K (State R c))) in At.
  rewrite Call in Here,At. subst point.
  exists x. split;[reflexivity|]. exists origin,data,site,choices,own,h,take,K,post. split;[exact Cut|].
  split;[exact Beg|]. split.
  - rewrite <- (NativeUnrBufferHost.view_next own h). change (next (src own h) = c).
    now rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At).
  - unfold installed_count. change (NativeUnrTableExpressionFrame.terms_at 1 c =
      NativeUnrTableExpressionFrame.terms_at 1 c /\
      match outgoing (fst data) with Some t => 0 = List.length (cells t) | None => true = true /\ 0 = 0 end).
    split;[reflexivity|]. change (outgoing (fst data) = Some tree) in Off.
    now rewrite Off,<- NativeUnrTableInsert.rows_cells,Rows.
Qed.

Definition insertion_progress i init es z choices own origin c R v (resume : insert_position) :=
  let '(d,key,ix,k,F,L) := resume c R v in
  let cmd := single_call (S d) key k in
  let N := State ((S d,Cell 0 (enc_expression [] 0)) :: L) (S (S (S d))) in
  exists later, only_reads i init origin later /\
    result_at later i init es z choices own (fun _ => cmd) F N (Normal (RVal VUnit)) /\
    (fits_index ix -> insertion_returned i init es z choices own later (S d) key ix k F L).

Lemma resumed_insertion : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall origin choices own ret K R c rows x resume,
  result_at origin i init es z choices own ret K (State R c)
    (Normal (NativeUnrTableSubtractText.successful rows x)) ->
  insertion_ready (actual i) ret K c R (enc_expression rows x) resume ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  insertion_progress i init es z choices own origin c R (enc_expression rows x) resume.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Returned.
  unfold insertion_ready,insertion_progress.
  destruct (resume c R (enc_expression rows x)) as [[[[[d key] ix] k] F] L].
  intros (Go & Read & Low & Start).
  destruct (opened_terms i init es z Ready Ow Fit Earlier _ origin choices own ret K R c rows x d
    End Returned Start) as [Birth Clear].
  set (cmd := single_call (S d) key k).
  set (N := State ((S d,Cell 0 (enc_expression [] 0)) :: L) (S (S (S d)))).
  destruct (advance_result_at origin _ _ _ _ _ _ _ _ _ _ _ (fun _ => cmd) F N
    (Normal (RVal VUnit)) [] _ End Returned Go) as (later & Flow & Seen).
  destruct (Z_lt_dec (Z.of_nat ix) (2^32)) as [Size|Invalid].
  - destruct (insert_return_in_run i init es z Ready Ow Fit Earlier Prior rho held mem op J End
      later choices own d key ix k F L Birth Clear Read Low Size Seen) as [Done|After];[now left|right].
    exists later. exact (conj Flow (conj Seen (fun _ => After))).
  - right. exists later. split;[exact Flow|]. split;[exact Seen|]. intro FitIndex. contradiction.
Qed.

(* The physical return and the source continuation share the same prefix,
   allocator choices and clock. No table outside the new terms was touched. *)
Local Abbreviation inserted f ix L :=
  (State (((f : nat),Cell 1 (enc_expression [(ix,1%Z)] 0)) :: L) (S (S (S f)))).
Definition reached_from_insert i init es z choices own origin cmd K S0 :=
  exists prefix, terms_only i init origin prefix /\
    result_at prefix i init es z choices own (fun _ => cmd) K S0 (Normal (RVal VUnit)).

Lemma advance_insert : forall i init es z choices own origin at_call f key ix k K L dest,
  calling (snd z) = Some dest -> only_reads i init origin at_call ->
  insertion_returned i init es z choices own at_call f key ix k K L ->
  forall cmd J N,
  passage (actual i) [] (Running k K (inserted f ix L)) (Running cmd J N) ->
  reached_from_insert i init es z choices own origin cmd J N.
Proof.
  intros * End Lead (_ & prefix & entry & suffix & out & h & Cost & Cut & Start & Rem & Here & At & _).
  intros cmd J N Step.
  set (reply := Normal (put_answer (stamped 1 (terms f)) 0 true)).
  assert (Seen : result_at prefix i init es z choices own (fun _ => k) K (inserted f ix L) reply).
  { exists entry,suffix,out,h. exact (conj Cut (conj Start (conj Rem (conj Here At)))). }
  destruct (advance_result_at prefix _ _ _ _ _ _ _ _ _ _ _ (fun _ => cmd) J N (Normal (RVal VUnit))
    [] _ End Seen Step) as (later & Reads & Next).
  exists later. split;[|exact Next].
  exact (through_join _ _ _ _ _ _ (reads_terms_only _ _ _ _ Lead)
    (through_join _ _ _ _ _ _ Cost (reads_terms_only _ _ _ _ Reads))).
Qed.

Local Abbreviation following_insert :=
  ((nat -> nat) -> list event -> nat -> NativeCxxLogic.heap -> NativeCxxValue.value -> Prop)%type.

Local Ltac expose_operand :=
  lazymatch goal with
  | |- opening_trace ?E [] (Running ?cmd ?frames ?u) ?last =>
    let head := eval hnf in cmd in change (opening_trace E [] (Running head frames u) last)
  end.

Definition borrowed_limits (cache_start : option nat) i init es z a own ty q k K L c w s fs ds limits G r St h b :=
  (prior_tree i init es h /\ previous_write i init es) \/ pending_expression i init es z \/
  fits_index (List.length (Linear.svars St)) /\
  let ix := List.length (Linear.svars St) in
  let u := Normalize.rfactors w s fs in
  let V := NativeKernelLinearVariable.variable_registered St w s u in
  let rows := (map division_row (Linear.sdivs St),Linear.svarmap (indexed_state St w s u)) in
  (exists tau d W answer,
    NativeKernelLinearMembers.moved a L W /\ NativeKernelLinear.level_at W a (S r) /\
    guarded_result cache_start i init es z a rows tau own k K (State W d) answer /\
    (failed_as factor_error NativeCxxLogic.only_allocation answer \/
     (branch w s fs = Direct /\ answer = Normal (as_index ix) /\
      NativeKernelLinear.builder_at W a ds limits G (S r) V /\
      NativeUnrTableVariableState.live_index_at ix i init es k K c W d))) \/
  (branch w s fs <> Direct /\
   exists idx test ok bad result yes no clock tau tick R ct ci cb m,
    let arg := borrowed ty q in
    let B := Automatic tick :: Automatic clock :: Automatic idx :: Automatic b :: division_stack c k K in
    let cv := conversion_branch test ok bad in
    let cont := after_selected a arg c b final_index idx in let ret := index_exit Return c in
    let cell := Cell 1 (enc_expression [(ix,1%Z)] 0) in
    let N := (tick,cell)::(clock,ct)::(idx,ci)::(b,cb)::memory (frame_at a R c true) in
    let back := fun env => run_statement variable_kind None env SSkip cont in
    let done := fun v => Leave (Leave (ret v)) in
    kernel_function 443 = Some (variable_method (SSeq find_stmt
      (index_code (SSeq (division_selection cv result yes no) final_index)))) /\
    S (S c) <= b /\ b < idx /\ idx < clock /\ clock < tick /\ tick < m /\
    NativeKernelLinearMembers.moved a L R /\ NativeKernelLinear.level_at R a r /\
    NativeKernelLinear.builder_at N a ds limits G r V /\
    fetch N (at_cell idx) = Some (V_index ix) /\
    exists anchor, division_guard cache_start i init es z a rows anchor /\
    match r with
    | 0 => result_at anchor i init es z tau own
        (fun _ => select_code a (at_cell idx) (at_cell b) (at_cell (S c)) (RClass 9%positive)
          ty q (at_cell clock) (at_cell tick) variable_kind None cv result yes no back done)
        B (State N m) (Normal (accepted VUnit))
    | S fuel => nested_entry anchor i init es z tau own B N m a ix (at_cell idx) (at_cell b)
        (at_cell (S c)) (RClass 9%positive) ty q clock (at_cell tick) variable_kind None
        test ok bad result yes no back done w s fs ds limits G fuel V
    end).

Lemma borrowed_selection : forall (cache_start : option nat) i init es z a own ty q k K L c w s fs ds limits G r St h b dest,
  calling (snd z) = Some dest -> a < c -> NativeCxxValue.path q <> [] ->
  NativeKernelLinear.builder_at L a ds limits G (S r) St ->
  fs <> [] -> fits_size (List.length fs) -> every NativeKernelTrees.term_fits fs ->
  fits_index (List.length (Linear.svars St)) ->
  registered_choice cache_start i init es z own a (borrowed ty q) c (division_stack c k K) L b
    w s (Normalize.rfactors w s fs) fs ds limits G r St ->
  borrowed_limits cache_start i init es z a own ty q k K L c w s fs ds limits G r St h b.
Proof.
  intros * End Low Path Base Nonempty Size Good Fits
    (idx & test & ok & bad & result & yes & no & clock & tau & tick & R & ct & ci & cb & m &
      Body & Later & Last & After & Time & Active & Move & Level & Choice).
  right. right. split;[exact Fits|].
  set (ix := List.length (Linear.svars St)) in *.
  set (u := Normalize.rfactors w s fs) in *.
  set (V := NativeKernelLinearVariable.variable_registered St w s u) in *.
  set (rows := (map division_row (Linear.sdivs St),Linear.svarmap (indexed_state St w s u))) in *.
  set (cell := Cell 1 (enc_expression [(ix,1%Z)] 0)) in *.
  set (N := (tick,cell)::(clock,ct)::(idx,ci)::(b,cb)::memory (frame_at a R c true)) in *.
  set (B := Automatic tick :: Automatic clock :: Automatic idx :: Automatic b :: division_stack c k K) in *.
  set (cv := conversion_branch test ok bad) in *.
  set (cont := after_selected a (borrowed ty q) c b final_index idx) in *.
  set (ret := index_exit Return c).
  pose proof (proj1 (proj2 (nested_debit _ _ _ _ _ _ _ Base))) as Small.
  destruct (restored_level _ _ _ Level Small) as (W & Up & [cl Save] & Restored).
  assert (Kept : NativeKernelLinearMembers.moved a L W)
    by (rewrite Save;exact (NativeKernelLinearMembers.moved_step _ _ _ _ Move)).
  destruct Choice as [(answer & Bad & pre & Guard & Run)|(Model & Index & Term & Facts & TypeAt & pre & Guard & Run)].
  { left. exists tau,m,W,answer. split;[exact Kept|]. split;[exact Restored|]. split;[|now left].
    exact (guarded_read cache_start _ _ _ _ _ _ _ _ _ _ _ _ _ Guard
      (release_index_in_run pre i init es z a tau own k K r c b idx clock tick ct ci cb cell R m answer W dest
        End Low Level Up Run)). }
  assert (Kind : branch w s fs = Direct \/ branch w s fs <> Direct)
    by (destruct (branch w s fs);[now left|right;discriminate|right;discriminate]).
  destruct Kind as [DirectCase|Nested].
  - destruct (direct_in_run pre i init es z tau own a ty q c b idx clock tick cv result yes no N m B w s fs ix dest
      End Path Term Facts Index Fits TypeAt Nonempty Size Good DirectCase Run)
      as (d & middle & Flow & Returned).
    left. exists tau,d,W,(Normal (as_index ix)). split;[exact Kept|]. split;[exact Restored|]. split.
    { exact (guarded_read cache_start _ _ _ _ _ _ _ _ _ _ _ _ _ (guard_reads cache_start _ _ _ _ _ _ _ _ Guard Flow)
        (release_index_in_run middle i init es z a tau own k K r c b idx clock tick ct ci cb cell R d
         (Normal (as_index ix)) W dest End Low Level Up Returned)). }
    right. split;[exact DirectCase|]. split;[reflexivity|]. split.
    + unfold N,frame_at in Model. cbn [born memory next] in Model.
      do 5 (apply NativeKernelLinearConstraints.builder_at_pop in Model;[|lia]).
      pose proof (proj2 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Base))) as Bound.
      rewrite (fuel_restored _ Small) in Up.
      exact (proj1 (NativeKernelLinearRanges.builder_fuel_set _ _ _ _ _ _ _ _ _ Model Bound Up)).
    + exact (NativeUnrTableVariableState.record_index_at ix i init es z a tau own k K c b idx clock tick
        ct ci cb cell R r W d Low Level Up (ex_intro _ middle Returned)).
  - right. split;[exact Nested|]. exists idx,test,ok,bad,result,yes,no,clock,tau,tick,R,ct,ci,cb,m.
    split;[exact Body|]. split;[exact Later|]. split;[exact Last|]. split;[exact After|].
    split;[exact Time|]. split;[exact Active|]. split;[exact Move|]. split;[exact Level|].
    split;[exact Model|]. split;[exact Index|]. exists pre. split;[exact Guard|].
    destruct r as [|r];[exact Run|].
    assert (Clean : NativeUnrBufferHost.whole own q = false).
    { unfold NativeUnrBufferHost.whole. destruct (NativeCxxValue.path q);[contradiction|apply Bool.andb_false_r]. }
    exact (nested_at pre i init es z tau own B N m a ix (at_cell idx) (at_cell b)
      (at_cell (S c)) (RClass 9%positive) ty q clock (at_cell tick) variable_kind None
      test ok bad result yes no (fun env => run_statement variable_kind None env SSkip cont)
      (fun v => Leave (Leave (ret v))) w s fs ds limits G r V dest End Clean Model Term Facts
      Index Fits TypeAt Nested Run).
Qed.

(* The same factor invocation runs after the first or any later cache
   miss. Its key is looked up against the Builder at this exact prefix. *)
Lemma operand_factor : forall cache_start i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall pre picks own F M term ty n f key t d w sign fs cf ms value tick ds limits G fuel St,
  let poly := ((fs,cf)::ms,value) in
  let env := prepared_env a term ty n f key in let stack := expression_stack d F in
  let L := expression_cells M d w sign poly 0 [] 0 in
  let q := factor_slot (NativeUnrTablePathValue.item_at d 0 0) in
  let k := factor_callback env (prepared_exit n) d w 0 (first_route poly d) in
  a < d -> S (S d) <= tick -> root ty <> a ->
  Normalize.read w sign t = poly -> Syntax.int_ty_ok w sign = true ->
  NativeKernelLinear.polynomial_fits w sign poly ->
  NativeKernelLinear.builder_at L a ds limits G (S fuel) St ->
  fetch L ty = Some (type_value w sign) -> factor_declaration i init es stack ->
  division_guard cache_start i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) pre ->
  result_at pre i init es z picks own (fun _ => next_operand a term ty n f key d w poly)
    stack (State L tick) (Normal (RVal VUnit)) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  borrowed_result cache_start
    (borrowed_limits cache_start i init es z a own ty q k stack L tick w sign fs ds limits G fuel St d)
    i init es z a own ty q k stack L tick w sign fs ds limits G fuel St.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Low Late Apart Shape Width Poly Active Read
    Declared Current ([D node] & post & site & out & Whole & Reach & Ended & At & Done).
  cbn [snd] in At. subst node.
  set (p := NativeUnrTablePathValue.item_at d 0 0).
  assert (Look : lookup d L = Some (Cell 0 (NativeUnrTablePathValue.read_object w sign poly))).
  { unfold L,expression_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Pos : nth_error (fst poly) 0 = Some (fs,cf)) by reflexivity.
  pose proof (NativeUnrTablePathValue.read_item _ _ _ _ _ _ _ _ Look Pos) as Mono.
  assert (Arg : fetch L q = Some (NativeUnrTablePathProduct.factor_vector fs))
    by (eapply NativeCxxLogic.fetch_member;[exact Mono|reflexivity]).
  assert (Nonempty : fs <> []).
  { apply (NativeKernelLinearValueModel.read_monomial w sign t fs cf). rewrite Shape. now left. }
  destruct (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Poly))) Pos) as (Size & Good & _).
  set (finish := borrowed_limits cache_start i init es z a own ty q k stack L tick w sign fs ds limits G fuel St d).
  assert (Old : root ty < tick) by exact (NativeCxxLogic.fetch_root _ _ _ _ Read (running_below _ _ _ _ _ _ _ _ Done)).
  assert (CellAt : lookup (S d) L = Some (Cell 0 (enc_expression [] 0))) by apply NativeCxxHeapLogic.lookup_cons_eq.
  assert (Step : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
    borrowed_result cache_start finish i init es z a own ty q k stack L tick w sign fs ds limits G fuel St).
  { refine (recursive_factor cache_start _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    pre D site post picks own out k stack L tick ty q w sign fs ds limits G fuel St
    Whole Reach Ended Done Active Read Apart Arg ltac:(change (d <> a);lia) ltac:(discriminate)
    Width Nonempty Size Good Current finish _).
    intros P b u0 N0 Debit Later TyKey NoKey Registered.
    destruct (registered_limits_in_run cache_start i init es z a Ready Ow Fit Earlier Prior rho held mem op J End
        own (borrowed ty q) tick (division_stack tick k stack) L P b w sign (Normalize.rfactors w sign fs)
        ds limits G fuel St d F Declared ltac:(lia) ltac:(lia) Apart Old CellAt Debit Later TyKey NoKey Width Registered)
      as [Solved|[Prev|[Pend|Limits]]];[now left|right;now left|right;right;now left|].
    destruct Registered as (idx & xs & test & ok & bad & result & yes & no & Q & clock & tree & T & tau0 & tick0 &
      _ & _ & _ & _ & Fits & _).
    right. refine (borrowed_selection cache_start i init es z a own ty q k stack L tick w sign fs ds limits G fuel St d b _
      End ltac:(lia) ltac:(discriminate) Active Nonempty Size Good Fits _).
    exact (select_registered_in_run cache_start i init es z own a (borrowed ty q) tick (division_stack tick k stack)
      L b w sign (Normalize.rfactors w sign fs) fs ds limits G fuel St d _ End ltac:(lia) Apart
      ltac:(change (d <> a);lia) ltac:(change (d < tick);lia) Arg Fits Width Limits). }
  exact Step.
Qed.

Definition second_factor_with (finish : operand_delivery) i init es z a own ret K M term ty ds limits G fuel St arg w sign pre base :=
  second_operand_cases finish i init es z a own ret K M term ty ds limits G (S fuel) St arg w sign pre
    (fun start picks tick n f key d poly fs J cells =>
      let q := factor_slot (NativeUnrTablePathValue.item_at d 0 0) in
      let k := factor_callback (prepared_env a term ty n f key) (prepared_exit n) d w 0 (first_route poly d) in
      result_at start i init es z picks own (fun _ => next_operand a term ty n f key d w poly)
        J (State cells tick) (Normal (RVal VUnit)) /\
      borrowed_result (Some base)
        (borrowed_limits (Some base) i init es z a own ty q k J cells tick w sign fs ds limits G fuel St d)
        i init es z a own ty q k J cells tick w sign fs ds limits G fuel St).

Definition second_factor_read i init es z a own ret K M term ty ds limits G fuel St arg w sign pre base :=
  value_declined i init es z own ret K M \/
  second_factor_with (fun _ _ _ _ _ _ H => H) i init es z a own ret K M term ty ds limits G fuel St arg w sign pre base.

Lemma second_factor_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own ret K M term ty ds limits G fuel St arg w sign pre base,
  root ty <> a ->
  division_guard (Some base) i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) pre ->
  second_operand_read i init es z a own ret K M term ty ds limits G (S fuel) St arg w sign pre ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  second_factor_read i init es z a own ret K M term ty ds limits G fuel St arg w sign pre base.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Away Guard
    [Failed|[Returned|(F & L & key & n & f & t & d & Low & High & Below & Valid & Key & Norm &
      Ty & Restore & Frame & Caller & Missing & Width & Poly & Declared & Next)]].
  - right. left. exact Failed.
  - right. right. left. exact Returned.
  - unfold second_factor_read,second_factor_with,second_operand_cases. cbv zeta.
    destruct (Normalize.read w sign t) as [[|[fs cf] ms] v] eqn:Shape.
    + right. right. right. exists F,L,key,n,f,t,d. rewrite Shape.
      exact (conj Low (conj High (conj Below (conj Valid (conj Key (conj Norm (conj Ty
        (conj Restore (conj Frame (conj Caller (conj Missing (conj Width (conj Poly (conj Declared Next)))))))))))))).
    + destruct Next as (start & picks & tick & Late & Reads & Cache & Active & Read & At).
      destruct (operand_factor (Some base) i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
        start picks own F L term ty n f key t d w sign fs cf ms v tick ds limits G fuel St ltac:(lia)
        Late Away Shape Width Poly Active Read Declared (guard_reads _ _ _ _ _ _ _ _ _ Guard Reads) At)
        as [Done|Progress];[now left|].
      right. right. right. exists F,L,key,n,f,t,d. rewrite Shape.
      split;[exact Low|]. split;[exact High|]. split;[exact Below|]. split;[exact Valid|].
      split;[exact Key|]. split;[exact Norm|]. split;[exact Ty|]. split;[exact Restore|].
      split;[exact Frame|]. split;[exact Caller|]. split;[exact Missing|].
      split;[exact Width|]. split;[exact Poly|]. split;[exact Declared|].
      exists start,picks,tick. exact (conj Late (conj Reads (conj Cache (conj Active (conj Read (conj At Progress)))))).
Qed.

Definition recursive_result i init es z a own r St ty ret K st ds limits G arg w sign
    (resume : insert_position) (follow : following_insert) :=
  exists F M key term n f t d,
    let poly := Normalize.read w sign t in
    let env := prepared_env a term ty n f key in
    let J := expression_stack d F in
    let L := expression_cells M d w sign poly 0 [] 0 in
    a < S key /\ S key < d /\ NativeKernelLinear.builder_at M a ds limits G (S r) St /\
    NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch M (at_cell key) = Some (enc_typed w sign t) /\
    fetch M (at_cell f) = Some (norm_value t) /\ fetch M ty = Some (type_value w sign) /\
    NativeUnrTableBuildBoundary.return_lookup (actual i) n F M ret K (memory st) early_value /\
    NativeUnrTableBuildBoundary.value_frame a n F M /\
    Syntax.int_ty_ok w sign = true /\ NativeKernelLinear.polynomial_fits w sign poly /\
    NativeCxxLogic.below d M /\ factor_declaration i init es J /\
    value_caller a (memory st) (S (S r)) ret K ds limits G St arg w sign F M (w,sign,t) /\
    match fst poly with
    | [] => (prior_tree i init es d /\ previous_write i init es) \/
        read_exit i init es z a own n F M [] (Semantics.twrap w sign (snd poly)) d key /\
        caller_read_at (S r) i init es z a own n F M [] (Semantics.twrap w sign (snd poly))
          (fun k' K' R origin choices c => k' = ret /\ K' = K /\ NativeKernelLinearMembers.moved a (memory st) R /\
            NativeKernelLinearMembers.value_good ds limits G St arg w sign
              (enc_expression [] (Semantics.twrap w sign (snd poly)))
              (Linear.with_value St w sign t (Linear.enone (Semantics.twrap w sign (snd poly)))) /\
            NativeKernelLinear.builder_at R a ds limits G (S (S r))
            (Linear.with_value St w sign t (Linear.enone (Semantics.twrap w sign (snd poly)))) /\
            insertion_progress i init es z choices own origin c R (enc_expression [] (Semantics.twrap w sign (snd poly))) resume /\
            follow choices origin c R (enc_expression [] (Semantics.twrap w sign (snd poly))))
    | (fs,_) :: _ =>
        let q := factor_slot (NativeUnrTablePathValue.item_at d 0 0) in
        let k := factor_callback env (prepared_exit n) d w 0 (first_route poly d) in
        exists tick, S (S d) <= tick /\
          borrowed_result None (borrowed_limits None i init es z a own ty q k J L tick w sign fs ds limits G r St d)
            i init es z a own ty q k J L tick w sign fs ds limits G r St
    end.

Lemma recursive_expression : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own r St ty ret K st fuel ds limits G arg w sign
    (resume : insert_position) (follow : following_insert) start,
  Nat.pred r = S fuel -> root ty <> a ->
  (forall c R v, NativeKernelLinearMembers.moved a (memory st) R -> NativeCxxLogic.below c R ->
    insertion_ready (actual i) ret K c R v resume) ->
  (forall choices origin c R v,
    NativeKernelLinearMembers.moved a (memory st) R -> NativeCxxLogic.below c R ->
    Syntax.int_ty_ok w sign = true ->
    through_calls i init start origin (cache_put a) -> recorded_cache i init es z a R origin ->
    (exists U, NativeKernelLinearMembers.value_good ds limits G St arg w sign v U /\
      Linear.sranges U = Linear.sranges St /\ Linear.svars U = Linear.svars St /\
        division_guard (Some (List.length origin)) i init es z a
          (map division_row (Linear.sdivs U),Linear.svarmap U) origin /\
        NativeKernelLinear.builder_at R a ds limits G r U) ->
    delivered_operand i init es c v -> insertion_progress i init es z choices own origin c R v resume ->
    row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/ follow choices origin c R v) ->
  value_continued_from (fun prefix => division_guard None i init es z a
      (map division_row (Linear.sdivs St),Linear.svarmap St) prefix /\ only_reads i init start prefix)
    i init es z a own r St ty ret K st ds limits G arg w sign ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  recursive_result i init es z a own fuel St ty ret K st ds limits G arg w sign resume follow.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Level Apart Continue Forward
    [Bound [Missing (prefix & entry & suffix & tau & who & saved & F & M & key & term & n & f & w0 & sign0 & t & ds0 & limits0 & G0 & d &
      Cut & Beg & Rest & Low & Time & _ & Valid & Key & Norm & Ty & Empty & [[-> [Restore Frame]] [[Guard Since] Parent]] &
      Width & Poly & Below & [site Point] & At & _ & Read & Declared & events & [D node] & post &
      picks & tick & out & Parts & Steps & Ended & Walk & _ & Late & Done & Cache & Literal & Origin)]].
  destruct Parent as [Typed [Model Base]].
  injection Typed as -> -> Normalized.
  change (t = Normalize.norm (signature_of ds) (NativeKernelInterface.body_of ds) (S (max_term_depth limits)) arg) in Normalized.
  pose proof (proj1 (NativeUnrTableBuildReturn.expression_builder M a d ds limits G _ St
    ty w sign (Normalize.read w sign t) 0 [] 0 Below Model Ty)) as Active.
  pose proof (unarmed_gap _ _ _ Walk entry site (D,node) Point Steps) as Here.
  cbn [snd] in Here. subst node.
  pose proof (routed_join _ _ _ _ _ Beg Steps) as Reach.
  assert (Whole : es = (prefix ++ events) ++ post) by now rewrite Cut,Parts,app_assoc.
  assert (ToSave : only_reads i init start (prefix ++ events)).
  { exact (through_join _ _ _ _ _ _ Since
      (through_client _ _ _ _ _ _ _ _ Beg ltac:(rewrite Point;exists site;reflexivity) Walk)). }
  pose proof (guard_reads None _ _ _ _ _ _ _ _ Guard
    (through_client _ _ _ _ _ _ _ _ Beg ltac:(rewrite Point;exists site;reflexivity) Walk)) as Current.
  rewrite Level in Model,Active.
  assert (Depth : r = S (S fuel)) by lia. rewrite Depth in Base.
  set (env := prepared_env a term ty n f key) in *.
  set (stack := expression_stack d F) in *.
  set (poly := Normalize.read w sign t) in *.
  enough (Result : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
    match fst poly with
    | [] => (prior_tree i init es d /\ previous_write i init es) \/
        read_exit i init es z a own n F M [] (Semantics.twrap w sign (snd poly)) d key /\
        caller_read_at (S fuel) i init es z a own n F M [] (Semantics.twrap w sign (snd poly))
          (fun k' K' R origin choices c => k' = ret /\ K' = K /\ NativeKernelLinearMembers.moved a (memory st) R /\
            NativeKernelLinearMembers.value_good ds limits G St arg w sign
              (enc_expression [] (Semantics.twrap w sign (snd poly)))
              (Linear.with_value St w sign t (Linear.enone (Semantics.twrap w sign (snd poly)))) /\
            NativeKernelLinear.builder_at R a ds limits G (S (S fuel))
            (Linear.with_value St w sign t (Linear.enone (Semantics.twrap w sign (snd poly)))) /\
            insertion_progress i init es z choices own origin c R (enc_expression [] (Semantics.twrap w sign (snd poly))) resume /\
            follow choices origin c R (enc_expression [] (Semantics.twrap w sign (snd poly))))
    | (fs,_) :: _ =>
        let q := factor_slot (NativeUnrTablePathValue.item_at d 0 0) in
        let k := factor_callback env (prepared_exit n) d w 0 (first_route poly d) in
        exists c, S (S d) <= c /\
          borrowed_result None (borrowed_limits None i init es z a own ty q k stack (expression_cells M d w sign poly 0 [] 0)
            c w sign fs ds limits G fuel St d) i init es z a own ty q k stack (expression_cells M d w sign poly 0 [] 0)
            c w sign fs ds limits G fuel St
    end).
  { destruct Result as [Solved|Result];[now left|right].
    exists F,M,key,term,n,f,t,d.
    assert (Parent : value_caller a (memory st) (S (S fuel)) ret K ds limits G St arg w sign F M (w,sign,t)).
    { split;[now rewrite Normalized|exact (conj Model Base)]. }
    exact (conj Low (conj Time (conj Model (conj Valid (conj Key (conj Norm (conj Ty
      (conj Restore (conj Frame (conj Width (conj Poly (conj Below (conj Declared (conj Parent Result)))))))))))))). }
  unfold poly in *. clear poly.
  destruct (Normalize.read w sign t) as [[|[fs cf] ms] value] eqn:Shape.
  - set (action := next_operand a term ty n f key d w ([],value)) in *.
    set (last := at_host i picks own out action stack) in *.
    set (pt := (D,(A.outside false site last,0))) in *.
    assert (Call : calling (snd pt) = Some last) by reflexivity.
    destruct post as [|e tail].
    + rewrite app_nil_r in Whole.
      destruct (literal_history _ _ _ Ready Ow Fit Earlier (prefix ++ events) pt picks own out action stack d
        ltac:(rewrite <- Whole;reflexivity) Call (Literal eq_refl)) as [History|Known].
      * right. left. apply (tree_written _ _ _ _ Ready Ow Fit Earlier Prior). now rewrite Whole.
      * assert (Same : pt = z) by now inversion Ended.
        assert (EqCall : Some (at_host i rho held mem op J) = Some last) by (rewrite <- End,<- Same;exact Call).
        injection EqCall as E1 E2 E3 E4 E5. subst rho op J held mem.
        left. rewrite <- Same. exact (Origin eq_refl (or_introl Known)).
    + set (x := Semantics.twrap w sign value).
      set (V := Cell 0 (NativeUnrTablePathValue.read_object w sign ([],value))).
      assert (Amount : S (S fuel) <= fuel_bound) by lia.
      assert (Parent : value_caller a (memory st) (S (S fuel)) ret K ds limits G St arg w sign F M (w,sign,t)).
      { split;[now rewrite Normalized|exact (conj Model Base)]. }
      destruct (constant_to_caller i init es z a Ready Ow Fit Earlier Prior _ (prefix ++ events) pt e tail
        picks own out F d term ty n f key V M tick ds limits G (S fuel) St w sign t value ret K st arg
        End Whole Reach Ended Call Done ltac:(lia) ltac:(lia) Amount Frame Parent
        (uncharged_space _ (empty_cache_room _ _ _ _ _ _ _ Model Empty)) Key Valid ltac:(now rewrite Missing)
        Shape Width (NativeKernelLinearSteps.residue_wide _ _ _ Width (proj1 (proj2 Poly))))
        as (Back & f1 & w1 & s1 & t1 & k1 & K1 & N0 & choices & N1 & c & R & Old & Order & Stack &
          Heap & Move & LevelR & Retained & Rows & origin & Returned & Carry & -> & -> & Changed &
          Write & Recorded & GoodValue & New).
      assert (Fresh : NativeCxxLogic.below c R).
      { destruct Returned as (entry0 & tail0 & site0 & h0 & _ & _ & _ & _ & Seen).
        exact (running_below _ _ _ _ _ _ _ _ Seen). }
      destruct (resumed_insertion i init es z Ready Ow Fit Earlier Prior rho held mem op J End
        origin choices own ret K R c [] x resume Returned (Continue c R (enc_expression [] x) Changed Fresh))
        as [Solved|Progress];[now left|].
      assert (PathTo : through_calls i init start origin (cache_put a)).
      { refine (through_join _ _ _ _ _ _ _ Write).
        intros P ReadOnly _. exact (ToSave P ReadOnly (fun _ _ _ bad => False_rect _ bad)). }
      pose proof (delivered_at_begin i init es z choices own origin ret K R c x resume Returned Carry
        (Continue c R (enc_expression [] x) Changed Fresh)) as Delivery.
      destruct (Forward choices origin c R (enc_expression [] x) Changed Fresh Width PathTo Recorded
        (ex_intro _ (Linear.with_value St w sign t (Linear.enone x)) (conj GoodValue (conj eq_refl (conj eq_refl
          (conj (guard_after_save _ _ _ _ _ _ _ _ _ Current Write) (eq_ind_r (fun level => NativeKernelLinear.builder_at R a ds limits G level _)
          New Depth)))))) Delivery Progress) as [DoneNow|Continued];[now left|right;right].
      split;[exact Back|]. exists f1,w1,s1,t1,ret,K,N0,choices,N1,c,R.
      split;[exact Old|]. split;[exact Order|]. split;[exact Stack|]. split;[exact Heap|].
      split;[exact Move|]. split;[exact LevelR|]. split;[exact Retained|]. split;[exact Rows|].
      exists origin. split;[exact Returned|]. split;[exact Carry|]. split;[reflexivity|]. split;[reflexivity|].
      split;[exact Changed|]. exact (conj GoodValue (conj New (conj Progress Continued))).
  - assert (Request : result_at (prefix ++ events) i init es z picks own
      (fun _ => next_operand a term ty n f key d w ((fs,cf)::ms,value)) stack
      (State (expression_cells M d w sign ((fs,cf)::ms,value) 0 [] 0) tick) (Normal (RVal VUnit))).
    { eexists _,post,site,out. split;[exact Whole|]. split;[exact Reach|]. split;[exact Ended|].
      split;[reflexivity|exact Done]. }
    destruct (operand_factor None i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
      (prefix ++ events) picks own F M term ty n f key t d w sign fs cf ms value tick ds limits G fuel St
      ltac:(lia) Late Apart Shape Width Poly Active Read Declared Current Request)
      as [Solved|Step];[left;exact Solved|right;exists tick;exact (conj Late Step)].
Qed.

Definition converted_value i init es z own a r St ds limits G arg resume follow w sign tau term ty ret K st :=
  exists start, result_at start i init es z tau own (fun _ => builder_value a term ty ret) K st (Normal (RVal VUnit)) /\
  value_continued_from (fun prefix => division_guard None i init es z a
      (map division_row (Linear.sdivs St),Linear.svarmap St) prefix /\ only_reads i init start prefix)
    i init es z a own r St ty ret K st ds limits G arg w sign /\
  exists fuel, Nat.pred r = S fuel /\ recursive_result i init es z a own fuel St ty ret K st ds limits G arg w sign resume follow.

Definition conversion_insert a n p f rest stack (ix : nat) c R v :=
  (c,at_cell n,ix,NativeUnrTablePathConverted.converted_tail a n p f c rest,
   NativeUnrTablePathConverted.operand_stack f c stack,
   NativeUnrTablePathConverted.operand_store R c v).

From CppL Require NativeUnrTablePathConvertTarget.

From CppL Require NativeUnrTablePathRanges NativeUnrTablePathRangeInsert NativeKernelLinearWrap.
From CppL Require NativeUnrTablePathConvertMachine NativeUnrTablePathConvertLift.

Lemma ranges_unwritten : forall i init a pre post,
  clear_fields i init a pre -> through_calls i init pre post (cache_put a) ->
  calls_before (reads_field (NativeUnrTablePathRanges.ranges a)) i init a (List.length post).
Proof.
  intros * Clear Write. refine (Write (reads_field (NativeUnrTablePathRanges.ranges a)) _ _ _
    (proj1 Clear F_ranges_ ltac:(discriminate) ltac:(discriminate))).
  - intros id args k Read more _. exact Read.
  - intros id args k [_ [rest ->]] more Eq. discriminate.
Qed.

Lemma no_saved_ranges : forall M a ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  Linear.sranges St = [] -> fetch M (NativeUnrTablePathRanges.ranges a) = Some (map_value T_ranges []).
Proof.
  intros * Model Empty.
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Model)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & Look & (_ & _ & _ & _ & [_ Entries] & _) & _).
  destruct rt as [|[ix range] rest].
  - exact (map_fetch _ _ _ _ _ (NativeUnrTablePathRanges.ranges_map _ _ _ _ _ _ _ _ _ _ _ _ _ 0 Look)).
  - pose proof (proj1 (Entries ix range) (or_introl eq_refl)) as Found. rewrite Empty in Found. discriminate.
Qed.

(* An insertion into ranges_ following the value cache and the operand's
   terms has no intervening writer. Its first call uses the installed leaf. *)
Lemma lift_origin : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall choices own pair n p f c ix fw fs K M clock,
  let q := NativeUnrTablePathRanges.ranges a in
  let cmd := NativeUnrTablePathConvertLift.keep_bounds pair a n p f c fw fs in
  calls_before (reads_field q) i init a (List.length es) ->
  fetch M q = Some (map_value T_ranges []) ->
  fetch M (at_cell n) = Some (V_index ix) -> fits_index ix ->
  Syntax.int_ty_ok fw fs = true ->
  result_at es i init es z choices own (fun _ => cmd) K (State M clock) (Normal (RVal VUnit)) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Read Empty Index Size Valid
    ([data point] & post & out & h & Cut & Beg & Rest & Here & At).
  cbn [snd] in Here. subst point.
  assert (Nil : post = []) by (apply length_zero_iff_nil;pose proof (f_equal (@List.length _) Cut) as Eq;rewrite length_app in Eq;lia).
  subst post.
  assert (Same : (data,(A.outside false out (at_host i choices own h cmd K),0)) = z)
    by (inversion Rest;reflexivity).
  rewrite <- Same in End.
  assert (AtRange : calling (A.outside false out (at_host i choices own h cmd K),0) =
     Some (at_host i choices own h cmd K)) by (destruct pair;reflexivity).
  change (calling (A.outside false out (at_host i choices own h cmd K),0) =
    Some (at_host i rho held mem op J)) in End.
  rewrite AtRange in End.
  injection End as E1 E2 E3 E4 E5. subst rho op J held mem.
  change (client_at i (at_host i choices own h cmd K) (choices,Running cmd K (State M clock))) in At.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as Source.
  assert (Get : fetch (memory (src own h)) q = Some (map_value T_ranges [])) by now rewrite Source.
  assert (Live : In a (map fst (memory (src own h)))).
  { unfold fetch in Get. change (root q) with a in Get.
    destruct (lookup a (memory (src own h))) as [cell|] eqn:Here;[|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  pose proof (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier (conj Path Live)) as Life.
  pose proof (proj2 (builder_rows NativeUnrTableCacheTag.launched_cache i init Ready Ow Fit
    es z (src own h) a F_ranges_ Earlier Prior Life (or_intror (or_intror eq_refl)))
    (fun R v back => no_field_receipt i init _ Ready Ow Fit Earlier Prior a F_ranges_ R v back Read)
    T_ranges Get) as Known.
  right. left. exists q,T_ranges,[]. split.
  - split;[exact Get|]. apply IndexedHere. left. split;[reflexivity|now left].
  - left. left. split;[reflexivity|]. split;[reflexivity|]. exists (at_cell n),ix.
    split;[now rewrite Source|]. split;[exact Size|]. right.
    split;[apply NativeUnrTablePathRanges.ranges_owner|].
    pose proof (NativeKernelLinearWrap.admitted_bounds _ _ Valid) as Bounds.
    destruct (NativeUnrTablePathRangeInsert.range_arguments (memory (src own h)) pair
      (Semantics.min_int fw fs) (Semantics.max_int fw fs)
      ltac:(unfold narrow;lia) ltac:(unfold narrow;lia)) as (raw & Args & Coerce).
    do 3 eexists. exists raw,(NativeUnrTablePathRangeInsert.pair_value (Semantics.min_int fw fs) (Semantics.max_int fw fs)).
    split;[reflexivity|]. exact (conj Args Coerce).
Qed.

Local Abbreviation range_field := NativeUnrTablePathRanges.ranges.
Local Abbreviation put_range := NativeUnrTablePathRangeInsert.range_call.

Lemma range_linked_at : forall R M c D a pair q lo hi k rs,
  NativeUnrTableReceivers.linked R M c D (put_range pair a q lo hi k) ->
  fetch M (range_field a) = Some (map_value T_ranges rs) ->
  exists slot tag t, addresses R (range_field a) = Some slot /\ table_in D slot tag t /\
    fetch M (range_field a) = Some (map_value T_ranges (rows t)).
Proof.
  intros * Link Get. destruct pair; inversion Link; subst;
    lazymatch goal with
    | H : map_at ?T (rows ?t) _ _ _ |- _ =>
      pose proof (map_fetch _ _ _ _ _ H) as Read;
      change (fetch M (range_field a) = Some (map_value T (rows t))) in Read;
      rewrite Get in Read; injection Read as _ _ _ Same;
      do 3 eexists; split;[eassumption|];split;[eassumption|];rewrite <- Same; exact Get
    end.
Qed.

Lemma range_return_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest pre choices own a pair q lo hi k K M c ix ds limits G r St rs,
  calling (snd z) = Some dest -> List.length pre < List.length es ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (range_field a) = Some (map_value T_ranges rs) ->
  fetch M q = Some (V_index ix) -> fits_index ix -> narrow lo -> narrow hi ->
  result_at pre i init es z choices own (fun _ => put_range pair a q lo hi k) K
    (State M c) (Normal (RVal VUnit)) ->
  exists prefix N f v, NativeKernelLinearMembers.moved a M N /\ c <= f /\
    NativeKernelLinear.builder_at N a ds limits G r (Linear.with_range St ix (lo,hi)) /\
    result_at prefix i init es z choices own k K (State N f) (Normal v).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Lt Built Get Index Size Low High
    ([data point] & post & out & h & Cut & Beg & Rest & Here & At).
  cbn [snd] in Here. subst point.
  set (cmd := put_range pair a q lo hi k) in *.
  set (request := at_host i choices own h cmd K) in *.
  set (pt := (A.outside false out request,0)) in *.
  change (client_at i request (choices,Running cmd K (State M c))) in At.
  destruct post as [|e post];[rewrite app_nil_r in Cut;subst;lia|].
  set (id := NativeUnrTablePathRangeInsert.range_method pair).
  set (args := NativeUnrTableNaturalInsert.inserting (range_field a) q (NativeUnrTablePathRangeInsert.range_args pair lo hi)).
  assert (Call : calling pt = Some request) by (destruct pair;reflexivity).
  destruct (prior_link (storage_at_launch NativeUnrTableCacheTag.launched_cache)
    _ _ _ Ready Ow Fit Earlier Prior pre data pt choices own h K id args k Lt Beg Call)
    as (pi & Past & View & Owned & Link).
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as Source.
  rewrite Source in Link.
  destruct (range_linked_at _ _ _ _ _ _ _ _ _ _ _ Link Get) as (slot & tag & t & Addr & Stored & Rows).
  destruct (member_until _ _ _ _ _ _ Rest Call End)
    as (site & fs & mid & tail & after & back & num & Found & Parts & Head & Tail & Text & Back & _ & _ & Count).
  assert (Free : NativeUnrTableLoan.delivered false (AtClient after back) = false)
    by (unfold NativeUnrTableLoan.delivered;destruct (snd (snd back));reflexivity).
  assert (Plain : NativeUnrTableRangeSteps.subscript request = false) by (destruct pair;reflexivity).
  assert (Zero : num = 0).
  { apply Count. destruct pair; change (match fetch (memory (src own h)) (range_field a) with
      | Some (VMap (Some _) _ _ _) => true | _ => false end = false);
    rewrite Source; cbn [memory]; now rewrite Get. }
  rewrite Plain,Free,Zero in Back.
  pose proof (located_at (fst data) (actual i) choices own h id args k K (range_field a) slot site
    ltac:(destruct pair;reflexivity) Addr Found) as Located.
  rewrite Located in Text.
  pose proof (proj2 (numbered_run _ _ _ _ _ Beg)) as Small.
  destruct (space (fst data)) as [D m] eqn:Heap.
  destruct (NativeUnrTablePathRangeInsert.range_segment i (turn (actual i)) (local_store site)
    choices own h k K M c D m (calls (fst data)) (claims (fst data)) slot tag t a q ix pair lo hi ds limits G r St
    Built (conj Stored (conj Small Rows)) Index Size Low High At)
    as (full & physical & events & log & ns & saved & N & f & answer & tree' & gen & keys &
      Receipt & _ & _ & _ & Put & Alike & _ & Clock & _ & _ & Seen & _ & Move & Updated).
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Text eq_refl _ _ Receipt eq_refl) as [_ Same].
  injection Same as -> ->.
  assert (Reply : result_at (pre ++ fs) i init es z choices own k K (State N f) answer).
  { eexists mid,tail,_,saved. split;[now rewrite Cut,Parts,app_assoc|].
    exact (conj (routed_join _ _ _ _ _ Beg Head) (conj Tail (conj Back Seen))). }
  destruct answer as [v|err].
  - exists (pre ++ fs),N,f,v. exact (conj Move (conj Clock (conj Updated Reply))).
  - exfalso. refine (no_thrown_result _ _ _ _ Ready Ow Fit Earlier choices own k K (State N f) err _
      End _ _);[|exists (pre ++ fs);exact Reply].
    destruct Put as (_ & _ & _ & _ & j & [(b & _ & _ & _ & _ & _ & ->)|(_ & _ & _ & Made)]).
    + contradiction.
    + cbn [client next] in Made.
      destruct (serve (actual i) c 0 [Row (i_key T_ranges) (i_value T_ranges)]) eqn:Paid.
      * destruct Made as [-> _]. cbn [ends_alike] in Alike. subst err. exact (serve_kind _ _ _ _ _ Paid).
      * destruct Made as [-> _]. contradiction.
Qed.

From CppL Require NativeUnrTablePathConvertEqual.

Local Abbreviation completed := NativeUnrTablePathConvertEqual.completed_heap.
Local Abbreviation equal_tail a n p f c :=
  (NativeUnrTablePathConverted.converted_tail a n p f c NativeUnrTablePathConvertTarget.equal_result).

Definition equality_reached i init es z choices own a n K R c ix v ds limits G r U operand :=
  exists R' clock call prefix,
    let M := completed R' ix c v in
    NativeKernelLinearMembers.moved a R R' /\
    NativeKernelLinear.builder_at M a ds limits G r U /\
    NativeUnrTablePathConvertTarget.equal_resume n call /\
    result_at prefix i init es z choices own
      (fun _ => NativeUnrTablePathConvertTarget.equal_cmd a c call) K (State M clock) (Normal (RVal VUnit)) /\
    forall E, NativeKernelLinear.member_call_at ds limits G (NativeUnrRun.choosing_as E)
      NativeUnrTablePathConvertTarget.equal_method [RLoc (at_cell (S c));RLoc (payload c)] M clock a r RUnit
      (NativeUnrTablePathConvertEqual.equal_post U ix operand).

Lemma advance_equal : forall i init es z dest choices own a n p f K R c ix v ds limits G r U operand
  pre N d answer,
  calling (snd z) = Some dest -> a < c -> fits_index ix ->
  NativeUnrTablePathConvertEqual.operand_is v operand ->
  NativeKernelLinearMembers.moved a (completed R ix c v) N ->
  NativeKernelLinear.builder_at N a ds limits G r U ->
  result_at pre i init es z choices own (fun _ => equal_tail a n p f c) K (State N d) (Normal answer) ->
  equality_reached i init es z choices own a n K R c ix v ds limits G r U operand.
Proof.
  intros * End Earlier Size Value (cell & ->) Model At.
  set (R' := update a cell R).
  assert (Heap : update a cell (completed R ix c v) = completed R' ix c v).
  { unfold NativeUnrTablePathConvertEqual.completed_heap,NativeUnrTablePathConverted.operand_store,R'.
    now rewrite !NativeCxxHeapLogic.update_cons_ne by lia. }
  rewrite Heap in Model,At.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Read).
  pose proof Read as Top.
  unfold NativeUnrTablePathConvertEqual.completed_heap,NativeUnrTablePathConverted.operand_store in Read.
  rewrite !NativeCxxLogic.fetch_there in Read by (cbn [root at_cell];lia).
  destruct (NativeUnrTablePathConvertTarget.finish_equal (actual i) a n p f c K R' d ix v fields Read Earlier)
    as (call & Back & Text).
  set (M := completed R' ix c v) in *.
  destruct (advance_result_at pre i init es z choices own _ K M d (Normal answer)
    (fun _ => NativeUnrTablePathConvertTarget.equal_cmd a c call) K (State M (S d)) (Normal (RVal VUnit))
    [] _ End At Text) as (prefix & _ & Reached).
  exists R',(S d),call,prefix. split;[now exists cell|]. split;[exact Model|].
  split;[exact Back|]. split;[exact Reached|].
  destruct Reached as (entry & suffix & site & h & _ & _ & _ & _ & Seen).
  pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Small.
  destruct (NativeUnrTablePathConvertEqual.equal_operands a R' ix c v operand Earlier Size Value) as [Left Right].
  intro E. refine (NativeKernelLinearConstraints.equal_at ds limits G M (S d) a r U _ _ _ _
    (NativeUnrRun.choosing_as E) Small _ Model Left Right).
  exact (NativeCxxLogic.fetch_root _ _ _ _ Top Small).
Qed.

From CppL Require NativeUnrTablePathEqualityText NativeUnrTablePathBeforeText
  NativeUnrTableSubtractText NativeUnrTableSubtractResult NativeUnrTablePathEqualityCall.

Local Abbreviation subtraction_return := NativeUnrTableSubtractText.range_ret.
Local Abbreviation subtotal := NativeUnrTableSubtractResult.working.
Local Abbreviation comparison_return := NativeUnrTablePathBeforeText.before_after.
Local Abbreviation first_comparison := NativeUnrTablePathEqualityText.first_reply.
Local Abbreviation refuse_copy := NativeUnrTableSubtractText.copy_refusal.
Local Abbreviation copy_clock := NativeUnrTableSubtractText.copied_clock.

Local Abbreviation inner_terms a := (NativeUnrTableExpressionFrame.terms_at 1 a).

(* The successful copy is attached to the allocation immediately after
   the load. Its site, schedule and client are those of this very prefix. *)
Lemma copy_delivery : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest pre choices own p k take K M n rs x,
  let v := enc_expression rs x in let ds := copy_needs v in
  let request := RequestAt n 0 ds in let post := pre ++ [Action Access; request] in
  calling (snd z) = Some dest ->
  result_at pre i init es z choices own (fun _ => Load p k) K (State M n) (Normal (RVal VUnit)) ->
  fetch M p = Some v -> k v = Acquire ds (Begin v take) -> serve (actual i) n 0 ds = None ->
  only_reads i init pre post /\
  result_at post i init es z choices own (fun _ => Begin v take) K (State M (S n)) (Normal (RVal VUnit)) /\
  carried_at i init post rs.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End
    ([r point] & tail & site & h & Cut & Beg & Rest & Here & At) Fetch LoadNext Paid.
  cbn [snd] in Here. subst point.
  set (ask := Acquire ds (Begin v take)).
  set (first := at_host i choices own h (Load p k) K).
  assert (Read : @client_trace_in ClientOnly (actual i) (Running (Load p k) K (State M n))
    [Action Access] (Running ask K (State M n))).
  { refine (More _ _ _ (Running ask K (State M n)) _ _ _ _ _).
    - split;[reflexivity|intros who Mark]. split;[exact I|].
      refine (NativeUnrTableBirth.reads_value _ _ _ _ Mark Fetch _). intros c xs B. discriminate B.
    - intros. cbn [step NativeUnrMachine.perform memory]. rewrite Fetch.
      now rewrite LoadNext.
    - constructor. }
  destruct (NativeUnrTableScaleReturn.traced_client _ _ _ _ _ _ _ _ _ _ _ _ _ At Read)
    as (live & ReadPath & Seen).
  set (middle := at_host i choices own live ask K).
  assert (Pay : @client_trace_in ClientOnly (actual i) (Running ask K (State M n))
    [request] (Running (Begin v take) K (State M (S n)))).
  { refine (More _ _ _ (Running (Begin v take) K (State M (S n))) _ _ _ _ _).
    - split;[reflexivity|intros;exact (conj I eq_refl)].
    - intros. cbn [step NativeUnrMachine.perform ask next]. now rewrite Paid.
    - constructor. }
  destruct (NativeUnrTableScaleReturn.traced_client _ _ _ _ _ _ _ _ _ _ _ _ _ Seen Pay)
    as (after & PayPath & Done).
  set (last := at_host i choices own after (Begin v take) K).
  assert (Walk : walk NativeUnrBufferEndpoint.point event non_table_step first
      [Action Access;request] last).
  { inversion ReadPath as [|? e next fs ? First Tail];subst e fs.
    inversion Tail;subst. econstructor;[exact First|exact PayPath]. }
  destruct (client_prefix _ _ _ Walk r site tail z dest Rest End) as (t & suffix & Split & Link & More).
  pose proof (routed_join _ _ _ _ _ Beg Link) as Past.
  split;[exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Walk)|].
  split.
  { exists (t,(A.outside false site last,0)),suffix,site,after. unfold post.
    split;[now rewrite Cut,Split,app_assoc|]. exact (conj Past (conj More (conj eq_refl Done))). }
  assert (Head : non_table_step first = Some (Action Access,middle)).
  { inversion ReadPath as [|? e next fs ? First Tail];subst e fs. inversion Tail;subst. exact First. }
  destruct (NativeUnrTableScaleReturn.unarmed_head _ _ _ Head _ _ _ _ Link)
    as (u & Step & Pending).
  inversion Pending as [|? ev y fs ? Commit Tail];subst ev fs.
  assert (Equal : y = (t,(A.outside false site last,0))) by now inversion Tail. subst y.
  assert (Loaded : fst (snd u) = saved_load (A.outside false site first,0)).
  { assert (Sel : select (fst r) (A.outside false site first,0) = Some (A.outside false site first,0))
      by reflexivity.
    unfold NativeUnrTableRouting.stepP in Step. rewrite Sel in Step.
    destruct (NativeUnrTablePosted.stepP _) as [[ev w]|];[|discriminate].
    destruct (prepare _ _) as [h'|];[|discriminate]. now injection Step as _ <- _. }
  assert (Copy : NativeUnrTableRouting.copying u (A.outside false site middle,0) = Some (actual i,State M n,p,x,ds)).
  { unfold NativeUnrTableRouting.copying. rewrite Loaded. unfold saved_load.
    change (match (match fetch (memory (src own h)) p with
      | Some a => expression_load p a | None => None end) with
      | Some (l,y) => Some (actual i,src own live,l,y,ds) | None => None end = Some (actual i,State M n,p,x,ds)).
    rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At),(NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen).
    cbn [memory]. rewrite Fetch. reflexivity. }
  assert (Lt : List.length pre < List.length es)
    by (rewrite Cut,Split,length_app;cbn [List.app List.length];lia).
  destruct (acquired_rows NativeUnrTableCacheTag.launched_cache i init (List.length es)
    Ready Ow Fit Earlier Prior pre r _ _ u _ _ _ _ _ _ _ t _ rs Lt Beg Step Copy Commit Fetch Paid)
    as (tree & keys & Out & Rows & _).
  exists (t,(A.outside false site last,0)),tree. exact (conj Past (conj Out Rows)).
Qed.

Definition scan_with_terms origin i init es z choices own cmd K st addr ps :=
  exists prefix entry, only_reads i init origin prefix /\
    result_at prefix i init es z choices own (fun _ => cmd) K st (Normal (RVal VUnit)) /\
    runs (initial i init) prefix entry /\ stored_terms (fst (fst entry)) addr ps.

Lemma installed_in_prefix_from : forall i init es,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall depth c v start prefix data site choices own h cmd K M clock,
  let current := at_host i choices own h cmd K in
  let pt := (A.outside false site current,0) in
  installed_operand i init es depth c start -> List.length prefix <= List.length es ->
  runs (initial i init) prefix (data,pt) ->
  client_at i current (choices,Running cmd K (State M clock)) ->
  lookup c M = Some (Cell 0 v) -> NativeUnrTableExpressionFrame.outside_at depth v = false ->
  NativeUnrTableFreshTerms.empty_terms_at depth (fst data) c.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros *
    (pre & [D pending] & st & tau & who & saved & begin & F & post & Before & Birth & Time & Count)
    Short Beg At Read Kind.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as View.
  assert (Later : c < NativeUnrTablePosted.clock pt).
  { change (c < next (client h) + 0). rewrite <- (NativeUnrBufferHost.view_next own h).
    change (c < next (src own h) + 0). rewrite View. cbn [next].
    exact (Nat.lt_le_trans _ _ _ (running_below _ _ _ _ _ _ _ _ At _ _ Read) (Nat.le_add_r _ _)). }
  assert (Order : List.length pre <= List.length es) by (rewrite Before,length_app;lia).
  destruct (NativeUnrTableLastCache.routed_order _ _ _ _ _ Birth Beg) as
    [Eq|[(ev & [t w] & after & Step & More & Split)|(ev & mid & after & Step & More & Split)]].
  - pose proof (f_equal (fun state : NativeUnrTableRouting.point =>
      NativeUnrTablePosted.clock (snd state)) Eq) as Same.
    change (next (client saved) + 0 = NativeUnrTablePosted.clock pt) in Same. lia.
  - destruct (NativeUnrTableCopyReceipt.begin_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step) as [-> _].
    refine (NativeUnrTableFreshTerms.installed_empty i init prefix Ready Ow Fit
      (prior_dispatch _ _ _ _ Earlier Short) _ depth c data site choices own h cmd K M clock v
      pre (D,pending) st tau who saved F begin t w after start Split Birth Step Time _ Count Beg At Read Kind).
    + intros fs Bound. exact (Prior fs (Nat.lt_le_trans _ _ _ Bound Short)).
    + rewrite <- Time. exact (declaration_time _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step).
  - assert (After : runs (data,pt) (ev::after)
        ((D,pending),(A.outside false st (at_host i tau who saved (Begin start begin) F),0)))
      by (econstructor;[exact Step|exact More]).
    pose proof (NativeUnrTableLastCache.routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _
      After prefix Beg ltac:(now rewrite Split,length_app in Order)) as Back.
    change (NativeUnrTablePosted.clock pt <= next (client saved) + 0) in Back. lia.
Qed.

Lemma installed_in_prefix : forall i init es,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall depth c v prefix data site choices own h cmd K M clock,
  let current := at_host i choices own h cmd K in
  let pt := (A.outside false site current,0) in
  installed_operand i init es depth c v -> List.length prefix <= List.length es ->
  runs (initial i init) prefix (data,pt) ->
  client_at i current (choices,Running cmd K (State M clock)) ->
  lookup c M = Some (Cell 0 v) -> NativeUnrTableExpressionFrame.outside_at depth v = false ->
  NativeUnrTableFreshTerms.empty_terms_at depth (fst data) c.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros *.
  exact (installed_in_prefix_from i init es Ready Ow Fit Earlier Prior depth c v v prefix data site choices own h cmd K M clock).
Qed.

Lemma installed_range : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall choices own depth c start v body ret K M clock prefix,
  let p := NativeUnrTableExpressionFrame.terms_at depth c in
  installed_operand i init es depth c start ->
  lookup c M = Some (Cell 0 v) -> NativeUnrTableExpressionFrame.outside_at depth v = false ->
  map_at T_terms [] 0 (State M clock) p ->
  result_at prefix i init es z choices own (fun _ => scan_begin p 0 body ret)
    K (State M clock) (Normal (RVal VUnit)) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  exists later y, only_reads i init prefix later /\
    result_at later i init es z choices own (fun _ => ret CNext) K (State M clock) (Normal (RVal VUnit)) /\
    runs (initial i init) later y /\
    (forall entry addr ps, runs (initial i init) prefix entry ->
      stored_terms (fst (fst entry)) addr ps -> stored_terms (fst (fst y)) addr ps).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Installed Read Kind Map
    ([data point] & tail & site & h & Cut & Beg & Rest & Here & At).
  set (k := fun first => Invoke 134 [RLoc p] (fun last =>
    NativeUnrSource.turns_over 123 125 0 first last body ret)).
  set (cmd := Invoke 133 [RLoc p] k).
  set (current := at_host i choices own h cmd K).
  set (pt := (A.outside false site current,0)).
  change (point = pt) in Here. subst point.
  change (client_at i current (choices,Running cmd K (State M clock))) in At.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as View.
  pose proof (installed_in_prefix_from i init es Ready Ow Fit Earlier Prior depth c v start prefix data site
    choices own h cmd K M clock Installed ltac:(rewrite Cut,length_app;lia) Beg At Read Kind) as Frame.
  destruct tail as [|ev tail].
  - assert (Eq : (data,pt) = z) by now inversion Rest. subst z.
    change (Some current = Some (at_host i rho held mem op J)) in End.
    unfold current in End. injection End as Rho Op Stack Held Mem. subst rho op J held mem.
    destruct Frame as (slot & tag & Addr & Stored).
    left. left. left. unfold cmd. intros _ _ _ _.
    rewrite View. exact (AtQuery _ _ _ _ T_terms [] 0 p 133 Leaf slot tag k Addr
      (or_intror (or_introl eq_refl)) eq_refl Map Stored).
  - destruct (range_in_run i init es z Ready Ow Fit Earlier Prior prefix (data,pt) ev tail
      choices own h K p k M clock T_terms [] 0 (ret CNext) rho held mem op J
      Cut Beg Rest eq_refl End View Map ltac:(destruct depth;exact I) ltac:(eexists;split;reflexivity))
      as [Done|(later & y & suffix & live & out & _ & Flow & Whole & Start & Rem & Back & Seen & _ & Headers & Blocks & _)].
    + now left.
    + right. exists later,y. split;[exact Flow|]. split.
      { exists y,suffix,out,live. exact (conj Whole (conj Start (conj Rem (conj Back Seen)))). }
      split;[exact Start|]. intros entry addr ps Reach (slot0 & tag0 & tree0 & Ref & Table & Rows).
      assert (EqEntry : entry = (data,pt)).
      { rewrite <- (List.app_nil_r prefix) in Beg.
        pose proof (drop_walk _ _ _ _ _ Reach _ _ Beg) as Empty. now inversion Empty. }
      subst entry. cbn [fst] in Ref,Table.
      exists slot0,tag0,tree0. split;[unfold addresses;now rewrite Headers|].
      split;[now rewrite Blocks|exact Rows].
Qed.

Lemma delivered_range : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall choices own c v origin body ret K M clock addr ps,
  delivered_operand i init es c v ->
  lookup c M = Some (Cell 0 (NativeUnrTablePathConverted.operand_box true v)) ->
  scan_with_terms origin i init es z choices own
    (scan_begin (inner_terms c) 0 body ret) K (State M clock) addr ps ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  scan_with_terms origin i init es z choices own (ret CNext) K (State M clock) addr ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * (x & -> & Installed) Read
    (prefix & entry & Reads & At & Reach & Stored).
  set (v := NativeUnrTablePathConverted.operand_box true (enc_expression [] x)) in *.
  assert (Map : map_at T_terms [] 0 (State M clock) (inner_terms c)).
  { exists v. split;[exact Read|]. split;[now right|reflexivity]. }
  destruct (installed_range i init es z Ready Ow Fit Earlier Prior rho held mem op J End
    choices own 1 c v v body ret K M clock prefix Installed Read eq_refl Map At)
    as [Done|(later & y & Flow & Next & Start & Keep)];[now left|right].
  exists later,y. split;[exact (through_join _ _ _ _ _ _ Reads Flow)|].
  exact (conj Next (conj Start (Keep entry addr ps Reach Stored))).
Qed.

From CppL Require Import NativeUnrTableSecured NativeUnrTableStorage NativeUnrTableTree NativeUnrTableAllocation
  NativeUnrTableReclamation NativeUnrTableHeaderFrame NativeUnrTableAddressPath.
From CppL Require NativeUnrTableStable NativeUnrTableLastCache NativeUnrOpaque NativeUnrTableLoan.

From CppL Require NativeUnrTableLoanGuard NativeUnrTableNaturalInsert NativeUnrTableWriteFrame
  NativeUnrTableIterators NativeKernelLinearTranslation.

(* The protected expression can stay live during another expression's
   subscript, including the interval between returning a reference and
   writing through it. The permission refers to the receiver, not its key. *)
Definition scoped_call (permitted : place -> Prop) id args k :=
  mutates (Invoke id args k) = false \/
  exists p rest, args = RLoc p :: rest /\ permitted p.

Definition scoped_loan (permitted : place -> Prop) (s : bool * NativeUnrTablePicks.segment) :=
  match s with
  | (false,_) => True
  | (true,AtClient site _) => permitted (receiver site)
  | (true,_) => exists p, permitted p
  end.

Definition reading_with i permitted (v : P.point) :=
  scoped_loan permitted (A.active (fst v)) /\
  forall b E wait ctx st tau own h K id args k,
    A.active (fst v) = (b,AtText E wait ctx st) ->
    A.client_point (fst v) = at_host i tau own h (Invoke id args k) K ->
    scoped_call permitted id args k.

Lemma scoped_step : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall permitted pre r v e t w,
  List.length pre < n -> runs (initial i init) pre (r,v) ->
  NativeUnrTableRouting.stepP (r,v) = Some (e,(t,w)) ->
  (forall tau own h K id args k, calling v = Some (at_host i tau own h (Invoke id args k) K) ->
    scoped_call permitted id args k) ->
  reading_with i permitted v -> reading_with i permitted w.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Step Reads [Flag Pending].
  destruct (picked _ _ _ _ _ Step) as (state & Pick & Next).
  pose proof (loan_transition _ _ _ Next) as Move.
  unfold select in Pick. destruct (calling v) as [p|] eqn:Call.
  - destruct (locate _ _) as [site|];[|discriminate]. injection Pick as <-.
    destruct (prior_call (storage_at_launch NativeUnrTableCacheTag.launched_cache)
      _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ Lt Run Call)
      as (pi & tau & own & h & K & id & args & k & -> & _).
    specialize (Reads tau own h K id args k eq_refl).
    split.
    + destruct (called _ _ Call) as (flag & old & c & rs & u & Eq & Here).
      cbn [launch A.outside A.active fst NativeUnrTableLoan.loan_step] in Move.
      rewrite Here in Move. destruct w as [[[b seg] client notes answers] m].
      destruct (A.launch_text _ _ _ _ _ _ Move) as [_ (E & wait & ctx & st & Eq')].
      subst seg. destruct b;[|exact I].
      destruct Reads as [Read|(l & rest & _ & Yes)];[|now exists l].
      rewrite (proj1 (read_flags i tau own h K id args k Read)) in Move.
      unfold NativeUnrTableLoan.forward in Move.
      destruct (segment_step _) as [[j seg]|];[|discriminate].
      injection Move as _ Bad Shape. rewrite Shape in Bad. discriminate.
    + intros * Text Held. rewrite (text_caller _ _ _ _ _ _ _ _ Next Text) in Held.
      cbn [launch A.outside A.client_point fst] in Held. injection Held; intros; subst;exact Reads.
  - injection Pick as <-.
    pose proof (text_origin _ _ _ Ready Ow Fit Earlier _ _ _ (Nat.lt_le_incl _ _ Lt) Run) as Orig.
    unfold in_text in Orig. destruct v as [[[b [site p|E wait ctx st|site p]] c rs u] m].
    + contradiction.
    + split.
      * cbn [A.active fst NativeUnrTableLoan.loan_step NativeUnrTableLoan.forward] in Move.
        destruct (segment_step _) as [[j seg]|] eqn:Inner;[|discriminate].
        injection Move as _ <-. destruct seg as [| |out back];try exact Flag.
        destruct (NativeUnrTableLoan.delivered b (AtClient out back)) eqn:Armed;[|exact I].
        assert (On : b = true).
        { unfold NativeUnrTableLoan.delivered in Armed. destruct (snd (snd back));try discriminate;assumption. }
        subst b.
        pose proof (NativeUnrTableCopiedRows.loan_prefix i init n Ready Ow Fit Earlier _ _
          (Nat.lt_le_incl _ _ Lt) Run) as Sub.
        change (true = NativeUnrTableRangeSteps.subscript c) in Sub.
        destruct Orig as (prefix & data & node & from & events & Short & Head & Mem & Called & Found & Course).
        destruct (prior_call (storage_at_launch NativeUnrTableCacheTag.launched_cache)
          _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ Short Head Called)
          as (pi & tau & own & h & K & id & args & k & Caller & Past & Base & Owned & Link).
        pose proof (Pending _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Caller) as Valid.
        change (c = at_host i tau own h (Invoke id args k) K) in Caller.
        rewrite Caller in Sub. rewrite Caller in Found,Course,Base.
        destruct Valid as [Read|(l & rest & Args & Allowed)].
        { rewrite (proj1 (read_flags i tau own h K id args k Read)) in Sub. discriminate. }
        pose proof (NativeUnrTableWriteFrame.include_return _ _ _ _ _ Course Inner) as Path.
        rewrite <- Mem in Found.
        pose proof (proj2 (numbered_run _ _ _ _ _ Head)) as Small.
        destruct (src own h) as [M d]. destruct (space (fst data)) as [D x] eqn:Heap.
        destruct (NativeUnrTableLoanGuard.subscript_origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          Base Heap Small Link (eq_sym Sub) Found Path Armed) as [_ (key & ix & k' & Shape & _)].
        rewrite Args in Shape. injection Shape as _ Eq _ _. now subst l.
      * intros * Text Held. rewrite (text_caller _ _ _ _ _ _ _ _ Next Text) in Held.
        exact (Pending b E wait ctx st _ _ _ _ _ _ _ eq_refl Held).
    + destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i)) (begun i init)
        (Stay _ _ _ _) (Nat.lt_le_incl _ _ Lt) (Reached _ _ _ _ _ _ _)
        (P.first _ _ _ Ow Fit)) as (pi & d & _ & View & _).
      pose proof (no_pending_call _ _ _ _ _ _ _ _ _ View Call) as Off.
      cbn [A.active fst NativeUnrTableLoan.loan_step] in Move. rewrite Off in Move.
      destruct (NativeUnrBufferEndpoint.stepP p) as [[j y]|];[|discriminate].
      unfold reading_with. destruct b.
      * destruct j;try (injection Move as _ <-;split;[exact Flag|intros * Eq;discriminate]).
        match type of Move with context [ChangeCell ?flag _ _] => destruct flag end;
          [injection Move as _ <-;split;[exact Flag|intros * Eq;discriminate]|].
        destruct (NativeUnrTableLoan.write_through _ _ _);[|discriminate].
        injection Move as _ <-. split;[exact I|intros * Eq;discriminate].
      * injection Move as _ <-. split;[exact I|intros * Eq;discriminate].
Qed.

Definition other_owner a (_ : positive) args :=
  exists p rest, args = RLoc p :: rest /\ root p <> a.

Lemma scoped_terms : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r v e t w a ps,
  List.length pre < n -> runs (initial i init) pre (r,v) ->
  NativeUnrTableRouting.stepP (r,v) = Some (e,(t,w)) ->
  (leaves_entry (terms_at 0 a) v e \/
     exists b site E tau m x, A.active (fst v) = (b,AtClient site (E,(tau,H.PInside m x)))) ->
  reading_with i (fun p => root p <> a) v ->
  stored_terms (fst r) a ps -> stored_terms (fst t) a ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Step Spare [Flag Pending] Start.
  destruct Start as (q & tag & tree & Addr & Table & Rows).
  destruct (field_change_away NativeUnrTableCacheTag.launched_cache i init n Ready Ow Fit Earlier Prior
    pre r v e t w a F_terms q Lt Run Step Addr
    (fun s p On => or_intror ltac:(rewrite On in Flag;exact Flag)))
    as [[_ Safe]|[(b & E & wait & ctx & st & tau & own & h & K & id & args & k & On & Call & Mut & Write) _]].
  - exists q,tag,tree. destruct Spare as [Idle|(b & site & E & tau & m & x & On)].
    + destruct (table_step_frame NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior
        _ _ _ _ _ _ _ _ _ _ Lt Run Step Addr Table (conj (or_introl Idle) Safe))
        as [Next [Same _]].
      exact (conj Next (conj Same Rows)).
    + destruct (inside_edit _ _ _ _ _ _ _ _ _ _ _ Step On) as [Eq|[_ (out & Wrote & Eq)]];
        rewrite Eq;split;[exact Addr|now split|exact Addr|].
      split;[|exact Rows].
      exact (proj1 (retained_write NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior
        _ _ _ _ _ _ _ _ _ _ Lt Run Wrote Addr Table (Safe out Wrote))).
  - destruct (Pending _ _ _ _ _ _ _ _ _ _ _ _ On Call) as [Read|(l & tail & -> & Away)].
    + congruence.
    + exfalso. apply Away. destruct Write as
        [[_ [(j & key & rest & ret & ix & Eq & _) | [(key & ret & Eq)|(c & addr & ix & ret & _ & Eq)]]]
         | (c & addr & ix & ret & _ & Eq)].
      all: cbn [NativeUnrTableNaturalInsert.inserting division_args] in Eq; injection Eq as _ Eq _ _; now subst l.
Qed.

Definition reading i (v : P.point) :=
  fst (A.active (fst v)) = false /\
  forall b E wait ctx st tau own h K id args k,
    A.active (fst v) = (b,AtText E wait ctx st) ->
    A.client_point (fst v) = at_host i tau own h (Invoke id args k) K ->
    mutates (Invoke id args k) = false.

Lemma reading_permits : forall i v ok,
  reading i v -> reading_with i ok v.
Proof.
  intros i v ok [Off Pending]. split.
  - destruct (A.active (fst v)) as [[] seg];[discriminate|exact I].
  - intros * Text Call. left. exact (Pending _ _ _ _ _ _ _ _ _ _ _ _ Text Call).
Qed.

Lemma reading_step : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r v e t w,
  List.length pre < n -> runs (initial i init) pre (r,v) ->
  NativeUnrTableRouting.stepP (r,v) = Some (e,(t,w)) ->
  (forall tau own h K id args k, calling v = Some (at_host i tau own h (Invoke id args k) K) ->
    mutates (Invoke id args k) = false) ->
  reading i v -> reading i w.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Step Reads Reader.
  destruct (scoped_step _ _ _ Ready Ow Fit Earlier Prior (fun _ => False) pre r v e t w Lt Run Step
    (fun _ _ _ _ _ _ _ Call => or_introl (Reads _ _ _ _ _ _ _ Call))
    (reading_permits _ _ _ Reader)) as [Flag Pending].
  split.
  - destruct (A.active (fst w)) as [[] seg];[|reflexivity].
    exfalso. destruct seg;cbn [scoped_loan] in Flag;[now destruct Flag|now destruct Flag|exact Flag].
  - intros * Text Call. destruct (Pending _ _ _ _ _ _ _ _ _ _ _ _ Text Call)
      as [Read|(_ & _ & _ & Bad)];[exact Read|contradiction].
Qed.

Lemma reading_terms : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r v e t w a ps,
  List.length pre < n -> runs (initial i init) pre (r,v) ->
  NativeUnrTableRouting.stepP (r,v) = Some (e,(t,w)) ->
  (leaves_entry (terms_at 0 a) v e \/
     exists b site E tau m x, A.active (fst v) = (b,AtClient site (E,(tau,H.PInside m x)))) ->
  reading i v -> stored_terms (fst r) a ps -> stored_terms (fst t) a ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Step Spare Read Held.
  exact (scoped_terms i init n Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ Lt Run Step Spare
    (reading_permits _ _ _ Read) Held).
Qed.

(* Both occurrences are on the same invocation, with the original reply
   policy. The clocks order the two prefixes, even across nested calls. *)
Definition copy_place (boxed : bool) a := if boxed then extend 0 (at_cell a) PSome else at_cell a.
Definition copy_object (boxed : bool) ps x :=
  let v := enc_expression ps x in
  if boxed then NativeUnrTablePathConverted.operand_box true v else v.
Definition stored_copy boxed R a ps :=
  exists slot tag t, addresses R (NativeCxxValue.member (copy_place boxed a) F_terms) = Some slot /\
    table_in (memory (space R)) slot tag t /\ rows t = enc_terms ps.

From CppL Require NativeUnrTableOwnership NativeUnrTableReclamation NativeUnrTableRegionUpdate
  NativeUnrTableDonors.
Lemma slot_read_step : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r v e t w p q tag tree,
  List.length pre < n -> runs (initial i init) pre (r,v) ->
  NativeUnrTableRouting.stepP (r,v) = Some (e,(t,w)) ->
  (leaves_entry p v e \/
     exists b site E tau m x, A.active (fst v) = (b,AtClient site (E,(tau,H.PInside m x)))) ->
  (reading i v \/ NativeCxxValue.path p = [PSome;PField F_terms]) -> addresses (fst r) p = Some q -> NativeUnrTableSites.table_in (memory (space (fst r))) q tag tree ->
  addresses (fst t) p = Some q /\ NativeUnrTableSites.table_in (memory (space (fst t))) q tag tree.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Step Spare Guard Addr Table.
  assert (Safe : forall site, writes_site v e w site ->
      slot site <> q \/ memory (node_store site) = memory (space (fst r))).
  { intros s Write.
    destruct (NativeUnrTableFieldFrame.client_or_member _ _ _ _ _ Step) as [[_ [_ Client]]|(out & Back0 & _ & b & E & wait & ctx & st & Text)].
    - destruct (Client s Write) as (old & here & On). left.
      destruct Guard as [[Off _]|Boxed];[rewrite On in Off;discriminate|].
      destruct Write as (back & After & How). rewrite On in How.
      destruct How as (l & x & _ & _ & _ & Put).
      assert (Prev : receivers_before i init (List.length pre)).
      { intros es Bound. exact (Prior es (Nat.lt_trans _ _ _ Bound Lt)). }
      destruct (secured_before (storage_at_launch NativeUnrTableCacheTag.launched_cache) i init Ready Ow Fit pre r v
        Prev (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) Run) as [Owned Loan].
      rewrite On in Loan. destruct (Loan eq_refl) as [(Got & _ & _ & Home) Same].
      pose proof (NativeUnrTableOwnership.directory_owned _ Owned) as Unique.
      destruct (NativeUnrTableReclamation.receiver_table _ _ _ Unique Got) as (g & tr & Held).
      rewrite <- Same in Held.
      destruct (NativeUnrTableRegionUpdate.write_nodes _ _ _ _ _ _ Put Held) as (n' & _ & _ & _ & Slot).
      intro Eq. rewrite <- Eq,Slot in Addr.
      pose proof (NativeUnrTableDonors.place_paths _ _
        (NativeUnrTableRegionUpdate.slot_unique _ _ _ _ Unique Addr Got)) as Match.
      destruct Home as [Path|Path];rewrite Boxed,Path in Match;discriminate.
    - pose proof (text_origin _ _ _ Ready Ow Fit Earlier _ _ _ (Nat.lt_le_incl _ _ Lt) Run) as Source.
      destruct Write as (back & After & How).
      unfold in_text in Source. rewrite Text in Source,How.
      assert (Receive : exists final, table_step E ctx st = Some (e,final) /\
             receive E wait final = Some (s,back)) by (destruct b;exact How).
      destruct Receive as (final & One & Back).
      assert (End : segment_step (AtText E wait ctx st) = Some (e,AtClient s back)).
      { cbn [segment_step]. rewrite One. unfold deliver. now rewrite Back. }
      destruct Source as (prefix & u & node & site & events & Short & Head & Mem & Call & Found & Course).
      destruct (prior_call (storage_at_launch NativeUnrTableCacheTag.launched_cache) _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ Short Head Call)
        as (pi & tau & own & h & K & id & args & k & Caller & Past & Base & Owned & Link).
      rewrite Caller in Call,Found,Course,Base.
      pose proof (NativeUnrTableWriteFrame.include_return _ _ _ _ _ Course End) as Path.
      rewrite <- Mem in Addr,Found |- *.
      pose proof (proj2 (numbered_run _ _ _ _ _ Head)) as Small.
      destruct (src own h) as [M c] eqn:Client. destruct (space (fst u)) as [D m] eqn:Heap.
      destruct (mutates (Invoke id args k)) eqn:Quiet.
      { left. destruct Guard as [[_ Pending]|Boxed].
        - specialize (Pending _ _ _ _ _ _ _ _ _ _ _ _ Text Caller). congruence.
        - destruct (NativeUnrTableWriteFrame.write_footprint i (fst u) tau own h K M c D _ site events E
            wait ctx st final s back Base Link Quiet Found Course Back) as (l & Got & [_ Fields] & _).
          intro Eq. rewrite Eq in Got.
          pose proof (NativeUnrTableDonors.place_paths _ _
            (NativeUnrTableRegionUpdate.slot_unique _ _ _ _ (NativeUnrTableOwnership.directory_owned _ Owned)
              Addr Got)) as Match.
          rewrite Match,Boxed in Fields.
          destruct (proj1 (Forall_cons_iff _ _ _) Fields) as [[f Bad] _]. discriminate. }
      right. exact (NativeUnrTableOrigin.read_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Base Heap Small Link Quiet Found Path). }
  destruct Spare as [Idle|(b & site & E & tau & m & x & On)].
  2: { destruct (inside_edit _ _ _ _ _ _ _ _ _ _ _ Step On) as [Eq|[_ (out & Wrote & Eq)]];
         rewrite Eq;split;[exact Addr|exact Table|exact Addr|].
       exact (proj1 (retained_write NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior
         _ _ _ _ _ _ _ _ _ _ Lt Run Wrote Addr Table (Safe out Wrote))). }
  destruct (table_step_frame NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior
    _ _ _ _ _ _ _ _ _ _ Lt Run Step Addr Table (conj (or_introl Idle) Safe)) as [Next [Same _]].
  exact (conj Next Same).
Qed.

Lemma slot_in_order : forall (boxed : bool) i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r site tau own h cmd K M c post t back rho held saved op J N d a g ps x,
  let p := at_host i tau own h cmd K in let q := at_host i rho held saved op J in
  let first := (r,(A.outside false site p,0)) in
  let last := (t,(A.outside false back q,0)) in
  runs (initial i init) pre first -> runs (initial i init) post last ->
  client_at i p (tau,Running cmd K (State M c)) ->
  client_at i q (rho,Running op J (State N d)) ->
  List.length pre <= n -> List.length post <= n -> (c < d \/ List.length pre <= List.length post) ->
  (if boxed then True else through_calls i init pre post (other_owner a)) ->
  lookup a M = Some (Cell g (copy_object boxed ps x)) ->
  lookup a N = Some (Cell g (copy_object boxed ps x)) ->
  stored_copy boxed (fst r) a ps -> stored_copy boxed (fst t) a ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Start Finish One Two L R Time Reads Old New Held.
  assert (T1 : NativeUnrTableRouting.clock first = c).
  { change (next (client h) + 0 = c). rewrite <- (NativeUnrBufferHost.view_next own h).
    change (next (src own h) + 0 = c). rewrite (running_view _ _ _ _ _ _ _ One). cbn [next];lia. }
  assert (T2 : NativeUnrTableRouting.clock last = d).
  { change (next (client saved) + 0 = d). rewrite <- (NativeUnrBufferHost.view_next held saved).
    change (next (src held saved) + 0 = d). rewrite (running_view _ _ _ _ _ _ _ Two). cbn [next];lia. }
  assert (Path : first = last \/ exists fs, post = pre ++ fs /\ runs first fs last).
  { destruct (NativeUnrTableLastCache.routed_order _ _ _ _ _ Start Finish) as
      [Eq|[(e & y & fs & Step & Tail & Cut)|(e & y & fs & Step & Tail & Cut)]].
    - now left.
    - right. exists (e::fs). split;[exact Cut|]. econstructor;eassumption.
    - assert (Back : runs last (e::fs) first) by (econstructor;eassumption).
      pose proof (NativeUnrTableLastCache.routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _
        Back post Finish ltac:(now rewrite Cut,length_app in L)) as Rev.
      change (NativeUnrTableRouting.clock last <= NativeUnrTableRouting.clock first) in Rev.
      rewrite Cut,length_app in Time. cbn [List.length] in Time. lia. }
  destruct Path as [Eq|(fs & Cut & Tail)].
  { change (stored_copy boxed (fst (fst last)) a ps). rewrite <- Eq. exact Held. }
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i)) (begun i init)
    (Stay _ _ _ _) L (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & u & Past & View & _).
  assert (Bound : a < count u).
  { rewrite (P.on_time _ _ _ View). change (a < NativeUnrTableRouting.clock first).
    rewrite T1. exact (running_below _ _ _ _ _ _ _ _ One _ _ Old). }
  assert (Seen : forall y, P.observes i (snd last) y -> ~ NativeUnrTableStable.retired a (snd y) /\
      exists s v, NativeUnrOpaque.store_of (snd y) = Some s /\ lookup a (memory s) = Some (Cell g v) /\
        outside_at (if boxed then 1 else 0) v = false).
  { intros y Observe. assert (B0 : B.observes i q y) by exact (proj1 Observe).
    rewrite (running_source i rho held saved op J y B0), (running_view _ _ _ _ _ _ _ Two).
    split.
    - intros [_ Gone]. apply Gone. exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ New)).
    - exists (State N d),(copy_object boxed ps x). split;[reflexivity|]. split;[exact New|destruct boxed;reflexivity]. }
  set (keep := fun y : NativeUnrTableRouting.point => (if boxed then True else reading_with i (fun p => root p <> a) (snd y)) /\ stored_copy boxed (fst (fst y)) a ps).
  destruct (expression_interval (if boxed then 1 else 0) _ _ _ Ready Ow (prior_dispatch _ _ _ _ Earlier R) _ _ _ Tail pre pi u a g keep Start
    ltac:(rewrite Cut,length_app;lia) Past View Bound Seen)
    as (_ & st & k & v & Image & Row & _ & StayLive).
  - intros front data node e data' node' y after val Lo Hi Prefix Step _ _ _ Spare [Reader Stored].
    destruct boxed.
    { split;[exact I|].
      destruct Stored as (slot & tag & tree & Addr & Table & Rows).
      destruct (slot_read_step _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _
        (Nat.lt_le_trans _ _ _ Hi R) Prefix Step Spare (or_intror eq_refl) Addr Table) as [Next Kept].
      exists slot,tag,tree. exact (conj Next (conj Kept Rows)). }
    assert (Pass : forall tau' own' h' K' id args done,
      calling node = Some (at_host i tau' own' h' (Invoke id args done) K') ->
      scoped_call (fun p => root p <> a) id args done).
    { intros * Call.
      refine (Reads (scoped_call (fun p => root p <> a))
        (fun _ _ _ H => or_introl H) (fun _ _ _ H => or_intror H)
        (fun j _ => List.length pre <= j) _ front (data,node) _ _ _ _ _ _ _ Prefix _ Lo Call).
      - intros pre0 x0 tau0 own0 h0 K0 id0 args0 k0 Run0 Lt Lower. lia.
      - exact Hi. }
    split.
    + exact (scoped_step _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ (Nat.lt_le_trans _ _ _ Hi R) Prefix Step Pass Reader).
    + exact (scoped_terms _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ (Nat.lt_le_trans _ _ _ Hi R) Prefix Step Spare Reader Stored).
  - assert (B0 : B.observes i p u) by exact (proj1 View).
    rewrite (running_source i tau own h cmd K u B0), (running_view _ _ _ _ _ _ _ One) in Image.
    injection Image as <-. cbn [memory] in Row. rewrite Old in Row. injection Row as <- <-.
    refine (proj2 (proj2 (StayLive eq_refl) _)). split;[|exact Held].
    destruct boxed;[exact I|]. split;try exact I;try reflexivity;intros * Eq;discriminate.
Qed.

Lemma terms_in_order : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r site tau own h cmd K M c post t back rho held saved op J N d a g ps x,
  let p := at_host i tau own h cmd K in let q := at_host i rho held saved op J in
  let first := (r,(A.outside false site p,0)) in
  let last := (t,(A.outside false back q,0)) in
  runs (initial i init) pre first -> runs (initial i init) post last ->
  client_at i p (tau,Running cmd K (State M c)) ->
  client_at i q (rho,Running op J (State N d)) ->
  List.length pre <= n -> List.length post <= n -> (c < d \/ List.length pre <= List.length post) ->
  through_calls i init pre post (other_owner a) ->
  lookup a M = Some (Cell g (enc_expression ps x)) ->
  lookup a N = Some (Cell g (enc_expression ps x)) ->
  stored_terms (fst r) a ps -> stored_terms (fst t) a ps.
Proof.
  exact (slot_in_order false).
Qed.
Lemma terms_apart : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r site tau own h cmd K M c post t back rho held saved op J N d a g ps x,
  let p := at_host i tau own h cmd K in let q := at_host i rho held saved op J in
  let first := (r,(A.outside false site p,0)) in
  let last := (t,(A.outside false back q,0)) in
  runs (initial i init) pre first -> runs (initial i init) post last ->
  client_at i p (tau,Running cmd K (State M c)) ->
  client_at i q (rho,Running op J (State N d)) ->
  List.length pre <= n -> List.length post <= n -> c < d ->
  through_calls i init pre post (other_owner a) ->
  lookup a M = Some (Cell g (enc_expression ps x)) ->
  lookup a N = Some (Cell g (enc_expression ps x)) ->
  stored_terms (fst r) a ps -> stored_terms (fst t) a ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Start Finish One Two L R Time Reads Old New Held.
  exact (terms_in_order i init n Ready Ow Fit Earlier Prior pre r site tau own h cmd K M c
    post t back rho held saved op J N d a g ps x Start Finish One Two L R (or_introl Time) Reads Old New Held).
Qed.
Lemma terms_between : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r site tau own h cmd K M c post t back rho held saved op J N d a g ps x,
  let p := at_host i tau own h cmd K in let q := at_host i rho held saved op J in
  let first := (r,(A.outside false site p,0)) in
  let last := (t,(A.outside false back q,0)) in
  runs (initial i init) pre first -> runs (initial i init) post last ->
  client_at i p (tau,Running cmd K (State M c)) ->
  client_at i q (rho,Running op J (State N d)) ->
  List.length pre <= n -> List.length post <= n -> c < d ->
  only_reads i init pre post ->
  lookup a M = Some (Cell g (enc_expression ps x)) ->
  lookup a N = Some (Cell g (enc_expression ps x)) ->
  stored_terms (fst r) a ps -> stored_terms (fst t) a ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Start Finish One Two L R Time Reads Old New Held.
  refine (terms_apart i init n Ready Ow Fit Earlier Prior pre r site tau own h cmd K M c
    post t back rho held saved op J N d a g ps x Start Finish One Two L R Time _ Old New Held).
  intros allow Read _ base Before.
  exact (Reads allow Read (fun _ _ _ Bad => False_rect _ Bad) base Before).
Qed.

(* A charged copy names its actual source before any allocation. *)
(* The table being copied can be in an Expression or in the successful
   payload of an expected. Retain the actual place used by the load. *)
Lemma copied_from_slot : forall (boxed : bool) i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r site tau own h K M clock a rs x k ds next,
  let c := Load (copy_place boxed a) k in let p := at_host i tau own h c K in
  List.length pre < n -> runs (initial i init) pre (r,(A.outside false site p,0)) ->
  client_at i p (tau,Running c K (State M clock)) ->
  fetch M (copy_place boxed a) = Some (enc_expression rs x) ->
  k (enc_expression rs x) = Acquire ds next -> stored_copy boxed (fst r) a rs.
Proof.
  intros boxed. intros * Ready Ow Fit Earlier Prior. intros * Lt Run At Get Push.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i)) (begun i init)
    (Stay _ _ _ _) (Nat.lt_le_incl _ _ Lt) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (pi & before & Past & View & _).
  assert (Base : B.observes i p before) by exact (proj1 View).
  pose proof (running_source i tau own h c K before Base) as Eq. subst before.
  pose proof (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) as Short.
  assert (Previous : receivers_before i init (List.length pre)).
  { intros es Bound. exact (Prior es (Nat.lt_trans _ _ _ Bound Lt)). }
  destruct (secured_before (storage_at_launch NativeUnrTableCacheTag.launched_cache)
    i init Ready Ow Fit pre r _ Previous Short Run) as [Owned _].
  assert (Read : fetch (memory (src own h)) (copy_place boxed a) = Some (enc_expression rs x)).
  { rewrite (running_view _ _ _ _ _ _ _ At). exact Get. }
  specialize (Prior pre Lt pi r false site _ tau c K own h Run Past Base Short Owned
    (enc_expression rs x) (copy_place boxed a) x ds next Read eq_refl Push
    (fun Check => no_input_copy _ _ _ _ _ _ _ _ _ _ Check Base Read eq_refl)).
  destruct Prior as (ys & Fetch & [(q & tag & t & Addr & Stored & _ & _ & _ & Rows & _)|
    (b & g & j & q & tag & t & entries & Eq & _)] & _);[|destruct boxed;discriminate].
  exists q,tag,t. split;[exact Addr|]. split;[exact Stored|]. rewrite Rows.
  rewrite Read in Fetch. now injection Fetch.
Qed.

Lemma copied_from_terms : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r site tau own h K M clock a rs x k ds next,
  let c := Load (at_cell a) k in let p := at_host i tau own h c K in
  List.length pre < n -> runs (initial i init) pre (r,(A.outside false site p,0)) ->
  client_at i p (tau,Running c K (State M clock)) ->
  fetch M (at_cell a) = Some (enc_expression rs x) ->
  k (enc_expression rs x) = Acquire ds next -> stored_terms (fst r) a rs.
Proof.
  exact (copied_from_slot false).
Qed.

Definition copy_source_at (boxed : bool) i init (es : list event) origin stamp a g ps x :=
  exists data site tau own h cmd K M,
    let p := at_host i tau own h cmd K in
    List.length origin < List.length es /\
    runs (initial i init) origin (data,(A.outside false site p,0)) /\
    client_at i p (tau,Running cmd K (State M stamp)) /\
    lookup a M = Some (Cell g (copy_object boxed ps x)) /\ stored_copy boxed (fst data) a ps.

Definition copied_source := copy_source_at false.

Lemma copy_seen_again : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall origin stamp a g ps x choices own cmd K M n,
  copied_source i init es origin stamp a g ps x -> stamp < n ->
  lookup a M = Some (Cell g (enc_expression ps x)) ->
  read_result origin i init es z choices own (fun _ => cmd) K (State M n) (Normal (RVal VUnit)) ->
  scan_with_terms origin i init es z choices own cmd K (State M n) a ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros *
    (data & site & tau & who & h & first & F & N & Len & Start & One & Old & Held) Time New
    (post & Flow & Seen).
  destruct Seen as ([r pt] & tail & out & live & Cut & Beg & Rest & Here & At).
  cbn [snd] in Here. subst pt.
  set (q := at_host i choices own live cmd K).
  set (entry := (r,(A.outside false out q,0))).
  exists post,entry. split;[exact Flow|]. split.
  - exists entry,tail,out,live. exact (conj Cut (conj Beg (conj Rest (conj eq_refl At)))).
  - split;[exact Beg|].
    exact (terms_between i init (List.length es) Ready Ow Fit Earlier Prior origin data site tau who h first F N stamp
      post r out choices own live cmd K M n a g ps x Start Beg One At (Nat.lt_le_incl _ _ Len)
       ltac:(rewrite Cut,length_app;lia) Time Flow Old New Held).
Qed.

Local Abbreviation reverse_reply := NativeUnrTablePathEqualityText.second_reply.
Local Abbreviation reverse_frames f a p q call K :=
  (Automatic (S (S f)) :: Caller (comparison_return a q p (S f)) ::
    NativeUnrTableSubtractText.result_stack (S f) reverse_reply (Caller call :: K)).
Local Abbreviation reverse_store f M y :=
  (subtotal (S (S f)) (NativeUnrTableScaleText.factor_memory (S f) 0 M) 0 [] y).
Local Abbreviation reverse_scan_rows f p q ps :=
  (scan_begin (NativeUnrTableSubtractText.terms_member p) (List.length (enc_terms ps))
    (NativeUnrTableSubtractText.sub_body (S (S f)) q p) (subtraction_return (S (S f)) q p)).

Local Abbreviation reverse_scan f p q ix := (reverse_scan_rows f p q [(ix,1%Z)]).

Local Abbreviation reverse_prefix f a p q call K :=
  (Caller (comparison_return a q p (S f)) ::
    NativeUnrTableSubtractText.result_stack (S f) reverse_reply (Caller call :: K)).
Local Abbreviation reverse_memory f M := (NativeUnrTableScaleText.factor_memory (S f) 0 M).

Lemma reverse_opening_rows : forall E M f a p q call K ps x y g H cs,
  lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) ->
  fetch M p = Some (enc_expression ps x) -> fetch M q = Some (enc_expression [] y) ->
  root p < f -> root q < f ->
  exists take, opening_trace E [] (Running (first_comparison a p q (NativeUnrTableRegistrationBound.accepted VUnit))
    (Caller call :: K) (State M f))
    (Running (Begin (enc_expression [] y) take) (reverse_prefix f a p q call K)
      (State (reverse_memory f M) (S (S f)))) /\
  passage E [] (Running (Begin (enc_expression [] y) take) (reverse_prefix f a p q call K)
      (State (reverse_memory f M) (S (S f))))
    (Running (reverse_scan_rows f p q ps) (reverse_frames f a p q call K)
      (State (reverse_store f M y) (S (S (S f))))).
Proof.
  intros * Get Left Right OldP OldQ.
  pose proof (NativeUnrTablePathEqualityText.reverse_open E M f a p q call K g H cs Get) as Next.
  pose proof (NativeUnrTablePathBeforeText.before_open E M (S f) a q p [] ps y x
    (RVal (VInt (KI 32) 0)) (KI 32) 0 reverse_reply (Caller call :: K) Right Left eq_refl
    ltac:(unfold fits_wide;lia)) as Compare.
  set (L := NativeUnrTableScaleText.factor_memory (S f) 0 M).
  assert (ReadP : fetch L p = Some (enc_expression ps x)).
  { unfold L,NativeUnrTableScaleText.factor_memory. now rewrite NativeCxxLogic.fetch_there by lia. }
  assert (ReadQ : fetch L q = Some (enc_expression [] y)).
  { unfold L,NativeUnrTableScaleText.factor_memory. now rewrite NativeCxxLogic.fetch_there by lia. }
  destruct (NativeUnrTableSubtractText.subtract_read E L (S (S f)) q p [] ps y x (comparison_return a q p (S f))
    (NativeUnrTableSubtractText.result_stack (S f) reverse_reply (Caller call :: K)) ReadQ ReadP) as (k & take & Sub & Loaded & Ready).
  exists take. split.
  { refine (seen_passage_join NativeUnrTableSubtractReference.ask_event
      NativeUnrTableSubtractReference.write_event _ [] _ _ [] _ Next _).
    refine (seen_passage_join NativeUnrTableSubtractReference.ask_event
      NativeUnrTableSubtractReference.write_event _ [] _ _ [] _ Compare _).
    refine (seen_passage_join NativeUnrTableSubtractReference.ask_event
      NativeUnrTableSubtractReference.write_event _ [] _ _ [] _ Sub _).
    eapply (seen_pass_load NativeUnrTableSubtractReference.ask_event NativeUnrTableSubtractReference.write_event);
      [exact ReadQ|reflexivity|reflexivity|]. rewrite Loaded.
    apply (seen_resting NativeUnrTableSubtractReference.ask_event NativeUnrTableSubtractReference.write_event). }
  apply pass_begin. cbn [next]. rewrite Ready.
  assert (Held : fetch (reverse_store f M y) p = Some (enc_expression ps x)).
  { unfold NativeUnrTableSubtractResult.working. now rewrite NativeCxxLogic.fetch_there by lia. }
  pose proof (NativeCxxLogic.fetch_member _ _ F_terms _ (map_value T_terms (enc_terms ps)) Held eq_refl) as Terms.
  destruct NativeUnrTableRegistrationConstrain.range_marks as (_ & _ & Begin & Past & Star & Increment).
  assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
    NativeUnrTableSubtractText.terms_expr = true) by (vm_compute;reflexivity).
  unfold NativeUnrTableSubtractText.terms_range,NativeUnrSource.range_from.
  rewrite Mark,Begin,Past,Star,Increment. cbn [sequel load].
  eapply pass_load;[exact Terms|reflexivity|reflexivity|apply resting].
Qed.

Lemma reverse_opening : forall E M f a p q call K ix y g H cs,
  let ps := [(ix,1%Z)] in
  lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) ->
  fetch M p = Some (enc_expression ps 0) -> fetch M q = Some (enc_expression [] y) ->
  root p < f -> root q < f ->
  exists take, opening_trace E [] (Running (first_comparison a p q (NativeUnrTableRegistrationBound.accepted VUnit))
    (Caller call :: K) (State M f))
    (Running (Begin (enc_expression [] y) take) (reverse_prefix f a p q call K)
      (State (reverse_memory f M) (S (S f)))) /\
  passage E [] (Running (Begin (enc_expression [] y) take) (reverse_prefix f a p q call K)
      (State (reverse_memory f M) (S (S f))))
    (Running (reverse_scan f p q ix) (reverse_frames f a p q call K)
      (State (reverse_store f M y) (S (S (S f))))).
Proof.
  intros * Get. exact (reverse_opening_rows E M f a p q call K ps 0 y g H cs Get).
Qed.

Lemma reverse_passage : forall E M f a p q call K ix y g H cs,
  let ps := [(ix,1%Z)] in
  lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) ->
  fetch M p = Some (enc_expression ps 0) -> fetch M q = Some (enc_expression [] y) ->
  root p < f -> root q < f ->
  passage E [] (Running (first_comparison a p q (NativeUnrTableRegistrationBound.accepted VUnit))
    (Caller call :: K) (State M f))
    (Running (reverse_scan f p q ix) (reverse_frames f a p q call K)
      (State (reverse_store f M y) (S (S (S f))))).
Proof.
  intros * Get Left Right OldP OldQ.
  destruct (reverse_opening E M f a p q call K ix y g H cs Get Left Right OldP OldQ) as (k & Start & Tail).
  refine (passage_join E [] _ _ [] _ _ Tail).
  exact (NativeUnrTableSubtractReference.recording_cost _ _ _ _
    (NativeUnrTableSubtractReference.recorded_client _ _ _ _ Start)).
Qed.

Definition ordered_scan_at (boxed : bool) first i init es z choices own a K M clock call pre addr generation lhs x q rs :=
    let p := copy_place boxed addr in
    let ret := comparison_return a p q clock in
    let F := NativeUnrTableSubtractText.result_stack clock first (Caller call :: K) in
    let copy := copy_clock (S clock) lhs x in let L := NativeUnrTableScaleText.factor_memory clock 0 M in
    let next := subtraction_return copy p q in
    let cmd := scan_begin (NativeUnrTableSubtractText.terms_member q) (List.length (enc_terms rs))
      (NativeUnrTableSubtractText.sub_body copy p q) next in
    refuse_copy (actual i) (S clock) lhs x = None /\
    exists source, only_reads i init pre source /\
      copy_source_at boxed i init es source (S clock) addr generation lhs x /\
      scan_with_terms source i init es z choices own cmd
      (Automatic copy :: Caller ret :: F)
      (State (subtotal copy L 0 lhs x) (S copy)) copy lhs.

Definition ordered_scan := ordered_scan_at false.

Definition comparison_scan i init es z choices own a K M clock call pre addr generation lhs x q rs :=
  ordered_scan (first_comparison a (at_cell addr) q)
    i init es z choices own a K M clock call pre addr generation lhs x q rs.

Lemma enter_comparison_at : forall (boxed : bool) i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest choices own a K M clock call pre addr gen lhs x q rs y first cmd0 J0,
  let p := copy_place boxed addr in
  calling (snd z) = Some dest ->
  result_at pre i init es z choices own (fun _ => cmd0) J0 (State M clock) (Normal (RVal VUnit)) ->
  passage (actual i) [] (Running cmd0 J0 (State M clock))
    (Running (NativeUnrTablePathEqualityText.comparison a p q first) (Caller call :: K) (State M clock)) ->
  lookup addr M = Some (Cell gen (copy_object boxed lhs x)) ->
  fetch M p = Some (enc_expression lhs x) ->
  fetch M q = Some (enc_expression rs y) -> owns_storage (enc_expression lhs x) = true ->
  ordered_scan_at boxed first i init es z choices own a K M clock call pre addr gen lhs x q rs.
Proof.
  intros boxed. intros * Ready Ow Fit Earlier Prior. intros * End At Equal Cell Left Right Storage.
  assert (Base : root p = addr) by (destruct boxed;reflexivity).
  set (ret := comparison_return a p q clock).
  set (F := NativeUnrTableSubtractText.result_stack clock first (Caller call :: K)).
  set (L := NativeUnrTableScaleText.factor_memory clock 0 M).
  set (copy := copy_clock (S clock) lhs x) in *.
  pose proof (NativeUnrTablePathBeforeText.before_start (actual i) M clock a p q lhs rs x y
    (RVal (VInt (KI 32) 0)) (KI 32) 0 first (Caller call::K) Left Right eq_refl
    ltac:(unfold fits_wide;lia)) as Before.
  assert (Old : NativeCxxLogic.below clock M).
  { destruct At as (entry & suffix & site & h & _ & _ & _ & _ & Seen).
    exact (running_below _ _ _ _ _ _ _ _ Seen). }
  pose proof (Old _ _ Cell) as Older.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Right Old) as Other.
  assert (ReadP : fetch L p = Some (enc_expression lhs x)).
  { unfold L,NativeUnrTableScaleText.factor_memory. now rewrite NativeCxxLogic.fetch_there by (rewrite Base;lia). }
  assert (ReadQ : fetch L q = Some (enc_expression rs y)).
  { unfold L,NativeUnrTableScaleText.factor_memory. now rewrite NativeCxxLogic.fetch_there by (change (root q <> clock);lia). }
  pose proof (passage_join _ _ _ _ _ _ Equal Before) as ToCall.
  destruct (refuse_copy (actual i) (S clock) lhs x) as [e|] eqn:Decision.
  - pose proof (NativeUnrTableSubtractText.begin_subtract (actual i) L (S clock) p q lhs rs x y ret F ReadP ReadQ) as Start.
    rewrite Decision in Start.
    pose proof (passage_join _ _ _ _ _ _ ToCall Start) as Path.
    assert (Bad : NativeCxxLogic.only_allocation e).
    { unfold NativeUnrTableSubtractText.copy_refusal in Decision.
      destruct (owns_storage (enc_expression lhs x));[exact (serve_kind _ _ _ _ _ Decision)|discriminate]. }
    exfalso. refine (no_thrown_result i init es z Ready Ow Fit Earlier choices own ret (Caller ret::F)
        (State L copy) e _ End Bad _).
    exact (read_forget _ _ _ _ _ _ _ _ _ _ _
      (advance_result_at pre i init es z choices own _ J0 M clock _ ret (Caller ret::F)
        (State L copy) (Thrown e) _ _ End At Path)).
  - split;[exact Decision|].
    assert (New : copy > root q).
    { unfold copy,NativeUnrTableSubtractText.copied_clock. destruct (owns_storage (enc_expression lhs x));lia. }
    assert (Args : fetch (subtotal copy L 0 lhs x) q = Some (enc_expression rs y)).
    { unfold NativeUnrTableSubtractResult.working. now rewrite NativeCxxLogic.fetch_there by (change (root q <> copy);lia). }
    pose proof (NativeCxxLogic.fetch_member _ _ F_terms _ (map_value T_terms (enc_terms rs)) Args eq_refl) as Terms.
    destruct (NativeUnrTableSubtractText.subtract_load (actual i) L (S clock) p q lhs rs x y ret F ReadP ReadQ)
      as (k & take & LoadPath & Next & BeginNext).
    set (G0 := Caller ret :: F).
    destruct (advance_result_at pre i init es z choices own _ J0 M clock _ (fun _ => Load p k) G0
      (State L (S clock)) (Normal (RVal VUnit)) [] dest End At
      (passage_join _ _ _ _ _ _ ToCall LoadPath)) as (loaded & Flow & Arrive).
    rewrite Storage in Next.
    unfold NativeUnrTableSubtractText.copy_refusal in Decision. rewrite Storage in Decision.
    destruct (copy_delivery i init es z Ready Ow Fit Earlier Prior dest loaded choices own p k take G0 L
      (S clock) lhs x End Arrive ReadP Next Decision) as (Paid & Bound & MoveTree).
    set (prefix := loaded ++ [Action Access;RequestAt (S clock) 0 (copy_needs (enc_expression lhs x))]) in *.
    destruct Bound as ([[D pending] pt] & post & out & start & Cut & Beg & Rest & Here & Seen).
    exists loaded. split;[exact Flow|]. split.
    { destruct Arrive as ([data0 pt0] & tail & site & h & Cut0 & Beg0 & _ & Here0 & At0).
      cbn [snd] in Here0. subst pt0.
      assert (Lt : List.length loaded < List.length es).
      { rewrite Cut. unfold prefix. rewrite !length_app;cbn [List.length];lia. }
      exists data0,site,choices,own,h,(Load p k),G0,L. split;[exact Lt|].
      split;[exact Beg0|]. split;[exact At0|]. split.
      - unfold L,NativeUnrTableScaleText.factor_memory.
        rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Cell.
      - exact (copied_from_slot boxed _ _ _ Ready Ow Fit Earlier Prior loaded data0 site choices own h G0 L
          (S clock) addr lhs x k _ _ Lt Beg0 At0 ReadP Next). }
    set (data := (D,pending)) in *.
    set (binding := Begin (enc_expression lhs x) take).
    set (launch := at_host i choices own start binding G0).
    change (pt = (A.outside false out launch,0)) in Here. subst pt.
    replace (S (S clock)) with copy in Seen by (unfold copy,NativeUnrTableSubtractText.copied_clock;now rewrite Storage).
    change (client_at i launch (choices,Running binding G0 (State L copy))) in Seen.
    destruct MoveTree as (entry & tree & Run & Off & Seq).
    assert (SameEntry : entry = (data,(A.outside false out launch,0))).
    { rewrite <- (List.app_nil_r prefix) in Beg.
      pose proof (drop_walk _ _ _ _ _ Run _ _ Beg) as Empty. now inversion Empty. }
    subst entry. cbn [fst] in Off.
    set (T := subtotal copy L 0 lhs x) in *.
    set (J := Automatic copy :: G0).
    set (cmd := scan_begin (NativeUnrTableSubtractText.terms_member q) (List.length (enc_terms rs))
      (NativeUnrTableSubtractText.sub_body copy p q) (subtraction_return copy p q)).
    assert (Text : NativeUnrTableSubtractReference.recording (actual i) []
      (Running binding G0 (State L copy)) (Running cmd J (State T (S copy)))).
    { apply (seen_pass_begin NativeUnrTableSubtractReference.ask_event NativeUnrTableSubtractReference.write_event).
      cbn [next]. rewrite BeginNext.
      destruct NativeUnrTableRegistrationConstrain.range_marks as (_ & _ & Begin & Past & Star & Increment).
      assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
        NativeUnrTableSubtractText.terms_expr = true) by (vm_compute;reflexivity).
      unfold NativeUnrTableSubtractText.terms_range,NativeUnrSource.range_from.
      rewrite Mark,Begin,Past,Star,Increment. cbn [sequel load].
      eapply (seen_pass_load NativeUnrTableSubtractReference.ask_event NativeUnrTableSubtractReference.write_event);
        [exact Terms|reflexivity|reflexivity|
         apply (seen_resting NativeUnrTableSubtractReference.ask_event NativeUnrTableSubtractReference.write_event)]. }
    destruct (Text (turn (actual i))) as (gap & Steps & Quiet).
    replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Steps
      by (generalize (actual i);intros [];reflexivity).
    destruct (NativeUnrTableScaleReturn.traced_client i choices own start binding G0 L copy gap cmd J T (S copy)
      Seen Steps) as (live & Walk & Finish).
    destruct (client_prefix _ _ _ Walk data out post z dest Rest End) as (now & tail & Parts & More & Tail).
    set (target := (now,(A.outside false out (at_host i choices own live cmd J),0))).
    assert (Length : List.length prefix + List.length gap <= List.length es)
      by (rewrite Cut,Parts,!length_app;lia).
    assert (Birth : next (client start) = copy).
    { rewrite <- (NativeUnrBufferHost.view_next own start).
      change (next (src own start) = copy). now rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen). }
    destruct (NativeUnrTableConstraintRange.returned_rows i init (List.length es) Ready Ow Fit Earlier Prior
      prefix D pending out choices own start G0 (enc_expression lhs x) take gap live
      cmd J T_terms (enc_terms lhs) 0 (NativeCxxValue.member (at_cell copy) F_terms) (match lhs with [] => true | _ => false end) tree now
      Length Beg More
      Walk Quiet eq_refl Off ltac:(rewrite Birth;destruct lhs;reflexivity) ltac:(rewrite Birth;reflexivity)
      ltac:(rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Finish);
            exact (NativeUnrTableSubtractResult.working_map _ _ _ _ _ _))) as [Addr Held].
    pose proof (routed_join _ _ _ _ _ Beg More) as Past.
    exists (prefix ++ gap),target. split.
    { refine (through_join _ _ _ _ _ _ Paid _).
      exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ out eq_refl) Walk). }
    split.
    { exists target,tail,out,live. split;[now rewrite Cut,Parts,app_assoc|].
      exact (conj Past (conj Tail (conj eq_refl Finish))). }
    split;[exact Past|]. exists (next (space (fst data))),0,tree. exact (conj Addr (conj Held Seq)).
Qed.

Lemma enter_comparison : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest choices own a K M clock call pre addr gen lhs x q rs y first cmd0 J0,
  let p := at_cell addr in
  calling (snd z) = Some dest ->
  result_at pre i init es z choices own (fun _ => cmd0) J0 (State M clock) (Normal (RVal VUnit)) ->
  passage (actual i) [] (Running cmd0 J0 (State M clock))
    (Running (NativeUnrTablePathEqualityText.comparison a p q first) (Caller call :: K) (State M clock)) ->
  lookup addr M = Some (Cell gen (enc_expression lhs x)) ->
  fetch M q = Some (enc_expression rs y) -> owns_storage (enc_expression lhs x) = true ->
  ordered_scan first i init es z choices own a K M clock call pre addr gen lhs x q rs.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End At Equal Cell Right Storage.
  exact (enter_comparison_at false i init es z Ready Ow Fit Earlier Prior dest choices own a K M clock
    call pre addr gen lhs x q rs y first cmd0 J0 End At Equal Cell
    (NativeCxxHeapLogic.fetch_cell _ _ _ _ Cell) Right Storage).
Qed.

Lemma comparison_at : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest choices own a K M clock call pre addr gen lhs x q rs y g H cs,
  let p := at_cell addr in
  calling (snd z) = Some dest ->
  result_at pre i init es z choices own (fun _ => NativeUnrTablePathEqualityText.equality a p q call)
    K (State M clock) (Normal (RVal VUnit)) ->
  lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) ->
  lookup addr M = Some (Cell gen (enc_expression lhs x)) ->
  fetch M q = Some (enc_expression rs y) -> owns_storage (enc_expression lhs x) = true ->
  comparison_scan i init es z choices own a K M clock call pre addr gen lhs x q rs.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End At Get Cell Right Storage.
  assert (Left : fetch M p = Some (enc_expression lhs x)) by
    exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Cell).
  exact (enter_comparison _ _ _ _ Ready Ow Fit Earlier Prior dest choices own a K M clock call pre addr gen
    lhs x q rs y (first_comparison a p q) _ K End At
    (NativeUnrTablePathEqualityText.equality_enter (actual i) M clock a p q lhs rs x y call K g H cs Get Left Right)
    Cell Right Storage).
Qed.

Definition comparison_reached i init es z choices own a n K R c ix v ds limits G r U operand :=
  equality_reached i init es z choices own a n K R c ix v ds limits G r U operand /\
  exists R' clock call pre rs y,
    let M := completed R' ix c v in let lhs := [(ix,1%Z)] in
    let p := at_cell (S c) in let q := payload c in
    NativeKernelLinearMembers.moved a R R' /\
    NativeKernelLinear.builder_at M a ds limits G r U /\
    NativeUnrTablePathConvertTarget.equal_resume n call /\
    result_at pre i init es z choices own
      (fun _ => NativeUnrTablePathConvertTarget.equal_cmd a c call) K (State M clock) (Normal (RVal VUnit)) /\
    v = enc_expression rs y /\ expr_same rs y operand /\ rows_fit rs /\ fits_wide y /\
    comparison_scan i init es z choices own a K M clock call pre (S c) 1 lhs 0 q rs.

Lemma compare_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest choices own a n K R c ix v ds limits G r U operand,
  calling (snd z) = Some dest ->
  NativeUnrTablePathConvertEqual.operand_is v operand ->
  equality_reached i init es z choices own a n K R c ix v ds limits G r U operand ->
  comparison_reached i init es z choices own a n K R c ix v ds limits G r U operand.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End (rs & y & Value & Same & Rows & Wide) Reached.
  split;[exact Reached|].
  destruct Reached as (R' & clock & call & pre & Move & Model & Back & At & _).
  exists R',clock,call,pre,rs,y. split;[exact Move|]. split;[exact Model|].
  split;[exact Back|]. split;[exact At|]. split;[exact Value|]. split;[exact Same|].
  split;[exact Rows|]. split;[exact Wide|].
  set (M := completed R' ix c v) in *.
  set (lhs := [(ix,1%Z)]) in *.
  set (p := at_cell (S c)) in *. set (q := payload c) in *.
  assert (Left : fetch M p = Some (enc_expression lhs 0))
    by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  assert (Right : fetch M q = Some (enc_expression rs y)).
  { unfold M,NativeUnrTablePathConvertEqual.completed_heap.
    rewrite NativeCxxLogic.fetch_there by (change (c <> S c);lia).
    rewrite <- Value. exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
  destruct (NativeUnrTablePathEqualityCall.builder_arranged _ _ _ _ _ _ _ Model) as (g & H & cs & Get).
  exact (comparison_at i init es z Ready Ow Fit Earlier Prior dest choices own a K M clock call pre
    (S c) 1 lhs 0 q rs y g H cs End At Get (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Right eq_refl).
Qed.

(* The result released by the captured move is the table that survived
   the operand scan, including when a write changes the constant. *)
Lemma subtraction_moved : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest choices own M n a p q stamp rs x y ret K start,
  let N := subtotal a M stamp rs x in let d := S (S (S n)) in
  let code := subtraction_return a p q CNext in let amount := (x-y)%Z in
  calling (snd z) = Some dest ->
  NativeCxxInteger.in_kind (KI 128) amount = true ->
  fetch N (NativeUnrTableSubtractText.constant_field q) = Some (V_wide y) -> fits_wide y ->
  scan_with_terms start i init es z choices own code (Automatic a :: Caller ret :: K) (State N n) a rs ->
  exists pre, only_reads i init start pre /\
    result_at pre i init es z choices own ret K (State M d)
      (Normal (NativeUnrTableSubtractText.successful rs amount)) /\
    carried_at i init pre rs.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Ok Const Safe
    (prefix & entry & Flow & ([data pt] & tail & site & h & Cut & Beg & Rest & Here & At)
      & Reach & slot & tag & tree & Ref & Table & Rows).
  assert (EqEntry : entry = (data,pt)).
  { rewrite <- (List.app_nil_r prefix) in Beg.
    pose proof (drop_walk _ _ _ _ _ Reach _ _ Beg) as Empty. now inversion Empty. }
  subst entry. cbn [fst] in Ref,Table.
  set (F := Automatic a :: Caller ret :: K).
  set (first := at_host i choices own h code F).
  change (pt = (A.outside false site first,0)) in Here. subst pt.
  change (client_at i first (choices,Running code F (State N n))) in At.
  pose proof (NativeUnrTableSubtractText.subtraction_exit (actual i) M n a p q stamp rs x y ret K
    (running_below _ _ _ _ _ _ _ _ At) Const Safe) as ReadyToGive.
  unfold amount in Ok. rewrite Ok in ReadyToGive. destruct ReadyToGive as (k & Text & Back).
  set (L := subtotal a M stamp rs amount).
  set (move := Invoke 129 [RMove (at_cell a)] k).
  destruct (Text (turn (actual i))) as (gap & Steps & _).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Steps
    by (generalize (actual i);intros [];reflexivity).
  destruct (NativeUnrTableScaleReturn.traced_client i choices own h code F N n gap move F L d At Steps)
    as (live & Walk & Seen).
  destruct (client_prefix _ _ _ Walk data site tail z dest Rest End) as (now & after & Parts & MoreRun & Rem).
  set (mid := (now,(A.outside false site (at_host i choices own live move F),0))).
  assert (Length : List.length prefix + List.length gap <= List.length es)
    by (rewrite Cut,Parts,!length_app;lia).
  destruct (expression_frame i init (List.length es) Ready Ow Fit Earlier Prior
    prefix data site gap mid choices own h code F N n live move F L d Beg MoreRun Length eq_refl At Seen Steps Walk
    a stamp (enc_expression rs x) rs amount slot tag tree
    (NativeCxxHeapLogic.lookup_cons_eq _ _ _) (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Ref Table)
    as [Addr Held].
  set (answer := NativeUnrTableSubtractText.successful rs amount).
  set (events := NativeUnrTableScaleReturn.give_head a [Action Control]).
  assert (Give : @client_trace_in ClientOnly (actual i) (Running move F (State L d)) events
      (Running (ret answer) K (State M d))).
  { refine (NativeUnrTableScaleReturn.expression_give_trace (actual i) M a (Caller ret :: K) k
      stamp rs amount d (Return answer) [Action Control] _ Back _).
    econstructor;[split;[reflexivity|intros;exact (conj I eq_refl)]|intros;reflexivity|constructor]. }
  destruct (NativeUnrTableScaleReturn.traced_client i choices own live move F L d events (ret answer) K M d Seen Give)
    as (last & Posted & Done).
  destruct (client_prefix _ _ _ Posted now site after z dest Rem End) as (final & suffix & Split & Finish & Tail).
  set (target := (final,(A.outside false site (at_host i choices own last (ret answer) K),0))).
  destruct (NativeUnrTableScaleReturn.expression_rows_given i choices own live (Caller ret :: K) M a
    (Return answer) k now site _ target slot tag tree stamp rs amount d [Action Control] Back Seen Posted Finish Addr Held)
    as (u & out & Out & _ & Paid).
  pose proof (routed_join _ _ _ _ _ Beg MoreRun) as Past.
  pose proof (routed_join _ _ _ _ _ Past Finish) as Full.
  exists ((prefix ++ gap) ++ events). split.
  { refine (through_join _ _ _ _ _ _ Flow (through_join _ _ _ _ _ _ _ _)).
    - exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Walk).
    - exact (through_client _ _ _ _ _ _ _ _ Past (ex_intro _ site eq_refl) Posted). }
  split.
  - exists target,suffix,site,last. split;[now rewrite Cut,Parts,Split,!app_assoc|].
    exact (conj Full (conj Tail (conj eq_refl Done))).
  - exists target,tree. split;[exact Full|].
    rewrite (cleanup_walk _ _ _ Paid ltac:(constructor;[exact I|constructor])). exact (conj Out Rows).
Qed.

Lemma subtraction_sent : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest choices own M n a p q rs x y ret K start,
  let N := subtotal a M 0 rs x in let d := S (S (S n)) in
  let code := subtraction_return a p q CNext in let amount := (x-y)%Z in
  calling (snd z) = Some dest ->
  NativeCxxInteger.in_kind (KI 128) amount = true ->
  fetch N (NativeUnrTableSubtractText.constant_field q) = Some (V_wide y) -> fits_wide y ->
  scan_with_terms start i init es z choices own code (Automatic a :: Caller ret :: K) (State N n) a rs ->
  exists pre, only_reads i init start pre /\
    result_at pre i init es z choices own ret K (State M d)
      (Normal (NativeUnrTableSubtractText.successful rs amount)) /\
    carried_at i init pre rs.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Ok Const Safe Source.
  exact (subtraction_moved i init es z Ready Ow Fit Earlier Prior dest choices own M n a p q 0
    rs x y ret K start End Ok Const Safe Source).
Qed.

From CppL Require NativeUnrTableRegistrationBound NativeUnrTableBuildText NativeUnrTableBuildConstrain NativeUnrTablePathRepeat
  NativeKernelLinearVariable.

Local Abbreviation difference_state := NativeUnrTableBuildText.held_sub.
Local Abbreviation difference_stack := NativeUnrTableBuildText.linear_stack.
Local Abbreviation comparison_end := NativeUnrTablePathBeforeText.before_end.

Lemma constrain_all_differences : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall origin choices own M n a p q margin d ps x ret K g H cs,
  let L := NativeUnrTableScaleText.factor_memory n margin M in
  let code := comparison_return a p q n (NativeUnrTableSubtractText.successful ps x) in
  let F := NativeUnrTableSubtractText.result_stack n ret K in
  a < n -> n < d -> fits_wide margin -> lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) ->
  rows_fit ps -> fits_wide x ->
  result_at origin i init es z choices own (comparison_return a p q n) F (State L d)
    (Normal (NativeUnrTableSubtractText.successful ps x)) ->
  carried_at i init origin ps ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  exists R, constraint_response True origin i init es z a (S (S d)) (difference_state d ps x L) ps (x+margin)
    choices own comparison_end (difference_stack d n ret K) L R.
Proof.
  intros i init es z Ready Ow Fit Earlier Prior rho held mem op J End
    origin choices own M n a p q margin d ps x ret K g H cs L code F
    Early Past Safe Get Rows Wide Bound Carry.
  destruct Bound as
    ([[D pending] pt] & post & out & h & Cut & Beg & Rest & Here & At).
  destruct Carry as (entry & tree & Run & Moved & Seq).
  assert (Same : entry = ((D,pending),pt)).
  { rewrite <- (List.app_nil_r origin) in Beg.
    pose proof (drop_walk _ _ _ _ _ Run _ _ Beg) as Empty. now inversion Empty. }
  subst entry. cbn [fst] in Moved.
  set (first := at_host i choices own h code F).
  change (pt = (A.outside false out first,0)) in Here. subst pt.
  change (client_at i first (choices,Running code F (State L d))) in At.
  destruct (constraint_entries_in_run true i init es z Ready Ow Fit Earlier Prior origin D pending out post choices
    own h L d a margin ps x code F comparison_end (difference_stack d n ret K) tree rho held mem op J
    Cut Beg Rest End At Moved Seq ltac:(unfold code;eexists;reflexivity) Safe
    (NativeUnrTablePathBeforeText.before_entries (actual i) M n a p q margin d ps x ret K g H cs Early Past Safe Get))
    as [Done|Scan];[now left|].
  destruct (constraint_finish_all i init es z Ready Ow Fit Earlier Prior origin L d choices own a margin
    comparison_end (difference_stack d n ret K) tree D ps x rho held mem op J
    End (running_below _ _ _ _ _ _ _ _ At) Safe Seq Rows Wide Scan) as [Done|Finish];[now left|].
  right. exists D.
  refine (constraint_in_run True i init es z origin a _ (S (S d)) margin (difference_state d ps x L) ps x choices own
    comparison_end (difference_stack d n ret K) L D _
    Ready Ow Fit Earlier Prior End ltac:(lia) _ Finish).
  exists g,H,cs. unfold NativeUnrTableBuildText.held_sub,L,NativeUnrTableScaleText.factor_memory.
  now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
Qed.

Lemma constrain_difference : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall origin choices own M n a p q margin d ix val more x ret K g H cs,
  let ps := (ix,val)::more in let L := NativeUnrTableScaleText.factor_memory n margin M in
  let code := comparison_return a p q n (NativeUnrTableSubtractText.successful ps x) in
  let F := NativeUnrTableSubtractText.result_stack n ret K in
  a < n -> n < d -> fits_wide margin -> lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) ->
  rows_fit ps -> fits_wide x ->
  result_at origin i init es z choices own (comparison_return a p q n) F (State L d)
    (Normal (NativeUnrTableSubtractText.successful ps x)) ->
  carried_at i init origin ps ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  exists R, constraint_response True origin i init es z a (S (S d)) (difference_state d ps x L) ps (x+margin)
    choices own comparison_end (difference_stack d n ret K) L R.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros *.
  exact (constrain_all_differences _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End origin choices own
    M n a p q margin d ps x ret K g H cs).
Qed.

Definition comparison_constraint pre i init es z choices own a n M ret K ix copy y :=
  let L := NativeUnrTableScaleText.factor_memory n 0 M in
  let d := NativeUnrTableSubtractText.final_clock (actual i) (S copy) 0 y in
  let ps := [(ix,1%Z)] in
  if NativeCxxInteger.in_kind (KI 128) (0-y) then
    exists origin R, only_reads i init pre origin /\
      constraint_response True origin i init es z a (S (S d)) (difference_state d ps (0-y) L) ps (0-y+0)
        choices own comparison_end (difference_stack d n ret K) L R
  else
    read_result pre i init es z choices own ret K (State M (S (S d)))
      (Normal (NativeUnrTableRegistrationBound.rejected
        (NativeKernelSubtractDiagnostic.malformed NativeUnrTableSubtractText.constant_message))).

From CppL Require NativeUnrTableFinishText NativeUnrTableFinishInvocation.

Local Abbreviation reverse_rows ix := [(ix,1%Z)].
Local Abbreviation comparison_error :=
  (NativeUnrTableRegistrationBound.rejected
    (NativeKernelSubtractDiagnostic.malformed NativeUnrTableSubtractText.constant_message)).
Local Abbreviation comparison_update a g H cs ix y M :=
  (update a (Cell (S g) (NativeUnrTableRegistrationBound.around H
    (cs ++ [NativeUnrTableFinishText.constraint_value
      (NativeUnrTableFinishInvocation.kept_pairs (reverse_rows ix)) (0-y+0)%Z]))) M).

Definition comparison_continues source i init es z choices own a clock M c call K ix y :=
  (exists f, clock < f /\ read_result source i init es z choices own call K (State M f) (Normal comparison_error)) \/
  exists g H cs f,
    let N := comparison_update a g H cs ix y M in
    let p := at_cell (S c) in let q := payload c in
    clock < f /\ lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) /\
    fits_wide (0-y+0) /\ fits_size (S (List.length cs)) /\
    installed_operand i init es 0 (S (S f)) (enc_expression [] y) /\
    scan_with_terms source i init es z choices own (reverse_scan f p q ix)
      (reverse_frames f a p q call K) (State (reverse_store f N y) (S (S (S f)))) (S c) (reverse_rows ix).

Lemma comparison_reply : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest source choices own a clock R c call K ix y,
  let ps := reverse_rows ix in let M := completed R ix c (enc_expression [] y) in
  let L := NativeUnrTableScaleText.factor_memory clock 0 M in
  let copy := copy_clock (S clock) ps 0 in
  let d := NativeUnrTableSubtractText.final_clock (actual i) (S copy) 0 y in
  let p := at_cell (S c) in let q := payload c in
  let first := first_comparison a p q in let F := Caller call :: K in
  calling (snd z) = Some dest -> a < clock -> S c < clock ->
  copied_source i init es source (S clock) (S c) 1 ps 0 ->
  comparison_constraint source i init es z choices own a clock M first F ix copy y ->
  comparison_continues source i init es z choices own a clock M c call K ix y.
Proof.
  intros i init es z Ready Ow Fit Earlier Prior dest source choices own a clock R c call K ix y
    ps M L copy d p q first F End Early Age Origin Reply.
  assert (Later : clock < d).
  { unfold d,NativeUnrTableSubtractText.final_clock,copy,NativeUnrTableSubtractText.copied_clock.
    destruct (owns_storage _);destruct (NativeCxxInteger.in_kind _ _);try lia;
      unfold NativeUnrTablePathRepeat.diagnostic_clock;destruct (serve _ _ _ _);lia. }
  assert (Declined : forall n, clock < n -> read_result source i init es z choices own first F
      (State M n) (Normal comparison_error) ->
      comparison_continues source i init es z choices own a clock M c call K ix y).
  { intros n Lt (pre & Flow & Err). left. exists (S n). split;[lia|].
    refine (read_join _ _ _ _ _ _ _ _ _ _ _ _ Flow _).
    exact (advance_result_at pre i init es z choices own first F M n _ call K _ (Normal comparison_error) [] _
      End Err (NativeUnrTablePathEqualityText.equality_declined (actual i) M n a p q call K _)). }
  unfold comparison_constraint in Reply.
  destruct (NativeCxxInteger.in_kind (KI 128) (0-y)) eqn:Ok.
  2: { exact (Declined (S (S d)) ltac:(lia) Reply). }
  destruct Reply as (start & D & Read & g & H & cs & N & f & v & pre & [data point] & tail & site & h &
    Get & Next & Cut & Beg & Rest & Where & At & Time & Recorded & Clean & _).
  change (S (S d) <= f) in Time.
  assert (Seen : result_at pre i init es z choices own comparison_end (difference_stack d clock first F)
      (State N f) (Normal v)).
  { exists (data,point),tail,site,h. exact (conj Cut (conj Beg (conj Rest (conj Where At)))). }
  assert (Stored : lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs))).
  { unfold NativeUnrTableBuildText.held_sub,NativeUnrTableScaleText.factor_memory in Get.
    fold d in Get. now rewrite !NativeCxxHeapLogic.lookup_cons_ne in Get by lia. }
  destruct (NativeUnrTablePathBeforeText.before_depart (actual i) M clock d 0 ps (0-y) first F f (Normal v)
    a g H cs _ _ N Early Later Recorded) as (Q & Kept & Exited).
  pose proof (NativeUnrTableSubtractReference.recording_cost _ _ _ _
    (NativeUnrTableSubtractReference.recorded_client _ _ _ _ Exited)) as Leave.
  pose proof (through_join _ _ _ _ _ _ Read Next) as Flow.
  destruct Kept as [(-> & Wide & Size & ->)|[-> ->]].
  2: { apply (Declined f ltac:(lia)). refine (read_join _ _ _ _ _ _ _ _ _ _ _ _ Flow _).
       exact (advance_result_at pre i init es z choices own _ _ N f _ first F _ (Normal comparison_error) []
         _ End Seen Leave). }
  right. exists g,H,cs,f. split;[lia|]. split;[exact Stored|]. split;[exact Wide|]. split;[exact Size|].
  set (U := comparison_update a g H cs ix y M) in *.
  assert (Old : a <> S c /\ a <> c).
  { split;intros ->;unfold M,NativeUnrTablePathConvertEqual.completed_heap,
      NativeUnrTablePathConverted.operand_store in Stored;
      rewrite ?NativeCxxHeapLogic.lookup_cons_ne in Stored by lia;
      rewrite NativeCxxHeapLogic.lookup_cons_eq in Stored;discriminate. }
  assert (New : lookup a U = Some (Cell (S g) (NativeUnrTableRegistrationBound.around H
    (cs ++ [NativeUnrTableFinishText.constraint_value
      (NativeUnrTableFinishInvocation.kept_pairs ps) (0-y+0)%Z])))).
  { exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Stored). }
  assert (Left : lookup (S c) U = Some (Cell 1 (enc_expression ps 0))).
  { unfold U. rewrite NativeCxxHeapLogic.lookup_update_other by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Right : fetch U q = Some (enc_expression [] y)).
  { unfold fetch,U. rewrite NativeCxxHeapLogic.lookup_update_other by (change (c <> a);lia).
    change (fetch M q = Some (enc_expression [] y)). unfold M,NativeUnrTablePathConvertEqual.completed_heap.
    rewrite NativeCxxLogic.fetch_there by (change (c <> S c);lia).
    exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
  destruct (reverse_opening (actual i) U f a p q call K ix y _ _ _ New
      (NativeCxxHeapLogic.fetch_cell _ _ _ _ Left) Right
      ltac:(change (S c < f);lia) ltac:(change (c < f);lia)) as (take & Open & Scan).
  set (B := Begin (enc_expression [] y) take).
  set (J := reverse_prefix f a p q call K).
  set (L0 := reverse_memory f U).
  cbn [snd] in Where. subst point.
  assert (Active : opening_trace (actual i) []
    (Running (comparison_end (NativeUnrTableRegistrationBound.accepted VUnit))
       (difference_stack d clock first F) (State N f))
    (Running B J (State L0 (S (S f))))).
  { exact (seen_passage_join NativeUnrTableSubtractReference.ask_event
      NativeUnrTableSubtractReference.write_event _ [] _ _ [] _ Exited Open). }
  destruct (returned_preserving true i init es z pre data site tail choices own h comparison_end
    (difference_stack d clock first F) N f (Normal (NativeUnrTableRegistrationBound.accepted VUnit))
    (fun _ => B) J (State L0 (S (S f))) (Normal (RVal VUnit)) [] dest Cut Beg Rest End At
    (NativeUnrTableSubtractReference.recording_cost _ _ _ _
      (NativeUnrTableSubtractReference.recorded_client _ _ _ _ Active))
    ltac:(intros;exists [];split;[exact Active|constructor]))
    as (past & [now state] & remain & out & live & Path & Split & Before & After & Place & Live & Idle & _).
  change (state = (A.outside false out (at_host i choices own live B J),0)) in Place. subst state.
  destruct (Clean eq_refl I) as [Out Mark].
  destruct (Idle _ _ eq_refl eq_refl eq_refl Ready Ow Fit Earlier Prior Out Mark) as [Empty _].
  split.
  { exists past,now,out,choices,own,live,take,J,remain.
    split;[exact Split|]. split;[exact Before|]. split.
    - rewrite <- (NativeUnrBufferHost.view_next own live). change (next (src own live) = S (S f)).
      change (client_at i (at_host i choices own live B J) (choices,Running B J (State L0 (S (S f))))) in Live.
      now rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Live).
    - change (outgoing (fst now) = None) in Empty. unfold installed_count.
      cbn [NativeUnrTableStorage.expression enc_expression]. split;[reflexivity|]. rewrite Empty. now split. }
  refine (copy_seen_again _ _ _ _ Ready Ow Fit Earlier Prior source (S clock) (S c) 1 ps 0 choices own
    (reverse_scan f p q ix) (reverse_frames f a p q call K) (reverse_store f U y) (S (S (S f)))
    Origin ltac:(lia) _ _).
  - unfold NativeUnrTableSubtractResult.working,NativeUnrTableScaleText.factor_memory.
    now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
  - refine (read_join _ _ _ _ _ _ _ _ _ _ _ _ Flow _).
    refine (read_join _ _ _ _ _ _ _ _ _ _ _ _ Path _).
    refine (advance_result_at past i init es z choices own (fun _ => B) J L0 (S (S f)) (Normal (RVal VUnit))
      (fun _ => reverse_scan f p q ix) (reverse_frames f a p q call K)
      (State (reverse_store f U y) (S (S (S f)))) (Normal (RVal VUnit)) [] _
      End _ Scan). exists (now,(A.outside false out (at_host i choices own live B J),0)),remain,out,live.
    exact (conj Split (conj Before (conj After (conj eq_refl Live)))).
Qed.

From CppL Require NativeUnrTableSubtractLoop.

Local Abbreviation reverse_member c := (NativeCxxValue.member (at_cell (S c)) F_terms).
Local Abbreviation reverse_donor c := (NativeUnrSource.row_at (stamped 1 (reverse_member c)) 0).
Local Abbreviation reverse_command a p q donor done :=
  (Invoke 138 [RLoc (NativeUnrTableSubtractLoop.result_terms a);
               RLoc (NativeUnrTableSubtractLoop.variable_field donor)]
    (NativeUnrTableSubtractLoop.after_subscript a (NativeUnrTableSubtractText.sub_env p q)
      donor NativeUnrTableSubtractResult.subtract_kind None done)).

Definition scan_with_copy (boxed : bool) origin i init es z choices own cmd K st addr ps :=
  exists prefix entry, only_reads i init origin prefix /\
    result_at prefix i init es z choices own (fun _ => cmd) K st (Normal (RVal VUnit)) /\
    runs (initial i init) prefix entry /\ stored_copy boxed (fst (fst entry)) addr ps.

Lemma subtract_nonempty_at : forall (boxed : bool) i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall origin choices own M clock a p b g ix v rs K,
  let ps := (ix,v)::rs in let q := copy_place boxed b in let receiver := NativeCxxValue.member q F_terms in
  let body := NativeUnrTableSubtractText.sub_body a p q in let ret := subtraction_return a p q in
  let total := List.length (enc_terms ps) in let loc := stamped g receiver in
  let donor := NativeUnrSource.row_at loc 0 in let next := turn_cont loc 0 total (Nat.pred total) body ret in
  map_at T_terms (enc_terms ps) g (State M clock) receiver ->
  scan_with_copy boxed origin i init es z choices own (scan_begin receiver total body ret) K (State M clock) b ps ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  read_result origin i init es z choices own (fun _ => reverse_command a p q donor next)
    K (State M clock) (Normal (RVal VUnit)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros origin choices own M clock a p b g ix v rs K ps q receiver body ret total loc donor next Map
    (prefix & entry & Reads & ([data point] & tail & site & h & Cut & Beg & Rest & Here & At)
      & Reach & slot & tag & tree0 & Ref & Table & Rows).
  assert (EqEntry : entry = (data,point)).
  { rewrite <- (List.app_nil_r prefix) in Beg.
    pose proof (drop_walk _ _ _ _ _ Reach _ _ Beg) as Empty. now inversion Empty. }
  subst entry. cbn [fst] in Ref,Table.
  set (cmd := scan_begin receiver total body ret).
  set (current := at_host i choices own h cmd K).
  set (pt := (A.outside false site current,0)).
  change (point = pt) in Here. subst point.
  change (client_at i current (choices,Running cmd K (State M clock))) in At.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as View.
  destruct tail as [|ev tail].
  - assert (Eq : (data,pt) = z) by now inversion Rest. subst z.
    change (Some current = Some (at_host i rho held mem op J)) in End.
    unfold current in End. injection End as Rho Op Stack Held Mem. subst rho op J held mem.
    left. left. left. unfold cmd,scan_begin. intros _ _ _ _. rewrite View.
    refine (AtQuery _ _ _ _ T_terms (enc_terms ps) g receiver 133 tree0 slot tag _ Ref
      (or_intror (or_introl eq_refl)) _ Map Table).
    rewrite <- Rows. apply NativeUnrTableInsert.rows_cells.
  - destruct (first_body i init es z Ready Ow Fit Earlier Prior prefix (data,pt) ev tail
      choices own h K M clock receiver g T_terms (V_index ix) (V_wide v) (enc_terms rs) body ret
      rho held mem op J Cut Beg Rest eq_refl End View Map ltac:(destruct boxed;exact I))
      as [Done|(later & st & suffix & out & live & Flow & Whole & Start & Rem & Back & Seen & _)].
    { now left. }
    right. refine (read_join _ _ _ _ _ _ _ _ _ _ _ _ (through_join _ _ _ _ _ _ Reads Flow) _).
    set (begin := scan_item receiver g (List.length (enc_terms rs)) body ret).
    refine (advance_result_at later i init es z choices own (fun _ => begin) K M clock
      (Normal (RVal VUnit)) (fun _ => reverse_command a p q donor next) K (State M clock)
      (Normal (RVal VUnit)) [] _ End _ _).
    + exists st,suffix,out,live. exact (conj Whole (conj Start (conj Rem (conj Back Seen)))).
    + exact (NativeUnrTableSubtractLoop.to_subscript (actual i) M clock a (NativeUnrTableSubtractText.sub_env p q)
        donor NativeUnrTableSubtractResult.subtract_kind None next K ix v
        (map_row _ _ _ _ _ 0 _ _ Map eq_refl)).
Qed.

Lemma subtract_nonempty : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall origin choices own M clock a p b g ix v rs K,
  let ps := (ix,v)::rs in let q := at_cell b in let receiver := NativeCxxValue.member q F_terms in
  let body := NativeUnrTableSubtractText.sub_body a p q in let ret := subtraction_return a p q in
  let total := List.length (enc_terms ps) in let loc := stamped g receiver in
  let donor := NativeUnrSource.row_at loc 0 in let next := turn_cont loc 0 total (Nat.pred total) body ret in
  map_at T_terms (enc_terms ps) g (State M clock) receiver ->
  scan_with_terms origin i init es z choices own (scan_begin receiver total body ret) K (State M clock) b ps ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  read_result origin i init es z choices own (fun _ => reverse_command a p q donor next)
    K (State M clock) (Normal (RVal VUnit)).
Proof.
  exact (subtract_nonempty_at false).
Qed.

From CppL Require NativeUnrTableSubtractCalls NativeUnrTableSubtractBridge NativeUnrTableSubtractDispatch.

Local Abbreviation borrowed_row a :=
  (NativeUnrTableSubtractCalls.referenced_term (terms a) 1 0).
Local Abbreviation new_row_cost := [Row (i_key T_terms) (i_value T_terms)].

From Stdlib Require Sorting.Sorted.
From CppL Require NativeKernelCertificate NativeUnrTableCoefficients.

Local Abbreviation occupied rs := (Sorted.StronglySorted (fun x y : nat * Z => fst x < fst y) rs).
From CppL Require NativeArithmeticCertificate.

Local Abbreviation entry_coefficient ix rs := (NativeArithmeticCertificate.coeff_at ix rs).
Local Abbreviation setting ix amount rs := (NativeKernelCertificate.row_set ix amount rs).
Definition stamp_after gen ix rs := if NativeKernelCertificate.row_found ix rs then gen else S gen.
Definition access_stamp := stamp_after 0.
Definition access_clock n ix rs := if NativeKernelCertificate.row_found ix rs then n else S n.
Definition access_cost E n ix rs :=
  if NativeKernelCertificate.row_found ix rs then None else serve E n 0 new_row_cost.
Local Abbreviation selected_from gen a ix rs :=
  (NativeUnrTableSubtractCalls.referenced_term (terms a) (stamp_after gen ix rs)
    (NativeKernelCertificate.rows_before ix rs)).
Local Abbreviation selected_at a ix rs := (selected_from 0 a ix rs).

Lemma subscript_effect : forall base_gen E clock a L x ix k g keys tree physical r requests saved who h M old ns rs,
  NativeUnrTableSubtractBridge.term_saved who h saved (subtotal a L base_gen rs x) M (terms a) base_gen g tree ->
  map_at T_terms (rows tree) g (State M k) (terms a) ->
  NativeUnrTableSubtractCalls.term_change E clock (terms a) base_gen old ns ix false k tree keys g physical r requests ->
  indexed old ns -> rows old = enc_terms rs -> occupied rs ->
  k = access_clock clock ix rs /\
  match access_cost E clock ix rs with
  | Some err => r = Thrown err /\ M = subtotal a L base_gen rs x
  | None => r = Normal (RLoc (selected_from base_gen a ix rs)) /\
            rows tree = enc_terms (setting ix (entry_coefficient ix rs) rs) /\
            M = subtotal a L (stamp_after base_gen ix rs) (setting ix (entry_coefficient ix rs) rs) x
  end.
Proof.
  intros * Store Map Act Index Rows Sorted.
  unfold indexed in Index. rewrite Rows in Index.
  assert (Member : NativeKernelCertificate.row_found ix rs = true <-> In ix (map fst rs)).
  { unfold NativeKernelCertificate.row_found. rewrite existsb_exists,in_map_iff. split.
    - intros (r0 & Elem & Eq). exists r0. exact (conj (proj1 (Nat.eqb_eq _ _) Eq) Elem).
    - intros (r0 & Eq & Elem). exists r0. exact (conj Elem (proj2 (Nat.eqb_eq _ _) Eq)). }
  unfold access_clock,access_cost,stamp_after.
  inversion Act as [j b Rank At|j b t Rank Cost Order Cells At|j err Rank Cost| | ];subst.
  - destruct (NativeUnrTableCoefficients.coefficient_rank _ _ _ _ _ Index Sorted Rank) as [<- Hit].
    rewrite Hit. split;[reflexivity|]. split;[reflexivity|].
    rewrite (NativeKernelCertificate.row_set_same _ _ _ Sorted (NativeKernelCertificate.coeff_at_in _ _ (proj1 Member Hit))).
    split;[exact Rows|].
    exact (NativeUnrTableSubtractResult.saved_working _ _ _ _ _ _ _ _ _ _ _ _ _ Store Map Rows).
  - destruct (NativeUnrTableCoefficients.coefficient_rank _ _ _ _ _ Index Sorted Rank) as [<- Miss].
    rewrite Miss,Cost. split;[reflexivity|]. split;[reflexivity|].
    rewrite (NativeKernelCertificate.coeff_at_absent ix rs ltac:(rewrite <- Member,Miss;discriminate)).
    rewrite Rows in Order.
    pose proof (eq_trans Order (NativeKernelCertificate.insert_rows ix rs Miss Sorted)) as Shape.
    split;[exact Shape|].
    exact (NativeUnrTableSubtractResult.saved_working _ _ _ _ _ _ _ _ _ _ _ _ _ Store Map Shape).
  - destruct (NativeUnrTableCoefficients.coefficient_rank _ _ _ _ _ Index Sorted Rank) as [_ Miss].
    unfold NativeUnrTableSubtractBridge.term_saved,NativeUnrTableSubtractBridge.row_saved in Store.
    rewrite Nat.eqb_refl in Store. rewrite Miss,Cost. exact (conj eq_refl (conj eq_refl (proj2 Store))).
Qed.

Lemma empty_subscript : forall E clock a L x ix k g keys tree physical r requests saved who h M,
  NativeUnrTableSubtractBridge.term_saved who h saved (subtotal a L 0 [] x) M (terms a) 0 g tree ->
  map_at T_terms (rows tree) g (State M k) (terms a) ->
  NativeUnrTableSubtractCalls.term_change E clock (terms a) 0 Leaf [] ix false k tree keys g physical r requests ->
  k = S clock /\
  match serve E clock 0 new_row_cost with
  | Some err => r = Thrown err /\ M = subtotal a L 0 [] x
  | None => r = Normal (RLoc (borrowed_row a)) /\ rows tree = enc_terms [(ix,0%Z)] /\
            M = subtotal a L 1 [(ix,0%Z)] x
  end.
Proof.
  intros * Store Map Act.
  exact (subscript_effect 0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Leaf [] [] Store Map Act eq_refl eq_refl ltac:(constructor)).
Qed.

Definition writes_terms a (_ : positive) args :=
  exists rest, args = RLoc (terms a) :: rest.

Lemma subscript_effects : forall i init pre post a,
  through_calls i init pre post (writes_terms a) ->
  terms_only i init pre post /\
  forall b, b <> a -> through_calls i init pre post (other_owner b).
Proof.
  intros * Flow. split.
  - intros allow Read Extra. refine (Flow allow Read _).
    intros id args k (rest & Eq). exact (Extra id args k (ex_intro _ a (ex_intro _ rest Eq))).
  - intros b Apart allow Read Extra. refine (Flow allow Read _).
    intros id args k (rest & Eq). apply Extra. exists (terms a),rest. exact (conj Eq (not_eq_sym Apart)).
Qed.

Lemma increment_from_slot : forall (boxed : bool) i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall origin choices own M n a ps b generation xs x stamp index total rem body ret K prefix entry,
  let g := if boxed then 0 else generation in let p := NativeCxxValue.member (copy_place boxed b) F_terms in let q := stamped g p in
  let k := fun it => NativeUnrSource.turns_over 123 125 rem it (RVal (VIter q total)) body ret in
  let cmd := Invoke 125 [RVal (VIter q index)] k in
  index < total -> total = List.length (enc_terms xs) -> stamp < n ->
  (exists old site tau who h first F N,
    let start := at_host i tau who h first F in
    List.length origin <= List.length es /\
    runs (initial i init) origin (old,(A.outside false site start,0)) /\
    client_at i start (tau,Running first F (State N stamp)) /\
    lookup b N = Some (Cell g (copy_object boxed xs x)) /\ stored_copy boxed (fst old) b xs) ->
  lookup b M = Some (Cell g (copy_object boxed xs x)) ->
  (if boxed then True else through_calls i init origin prefix (other_owner b)) ->
  result_at prefix i init es z choices own (fun _ => cmd) K (State M n) (Normal (RVal VUnit)) ->
  runs (initial i init) prefix entry -> stored_terms (fst (fst entry)) a ps ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  scan_with_terms prefix i init es z choices own (k (RVal (VIter q (S index)))) K (State M n) a ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros * BeforeEnd Count Time (old & handle & tau & who & h & first & F & N & Len & Start & One & Old & Held) New
    Flow ([data pt] & tail & site & live & Cut & Beg & Rest & Here & At) Reach Working.
  assert (EqEntry : entry = (data,pt)).
  { rewrite <- (List.app_nil_r prefix) in Beg.
    pose proof (drop_walk _ _ _ _ _ Reach _ _ Beg) as Empty. now inversion Empty. }
  subst entry. cbn [fst] in Working.
  set (current := at_host i choices own live cmd K).
  change (pt = (A.outside false site current,0)) in Here. subst pt.
  change (client_at i current (choices,Running cmd K (State M n))) in At.
  destruct (slot_in_order boxed i init (List.length es) Ready Ow Fit Earlier Prior origin old handle tau who h first F N stamp
    prefix data site choices own live cmd K M n b g xs x Start Beg One At Len
    ltac:(rewrite Cut,length_app;lia) (or_introl Time) Flow Old New Held)
      as (slot & tag & tree & Ref & Table & Rows).
  assert (Map : map_at T_terms (enc_terms xs) g (State M n) p).
  { exists (copy_object boxed xs x). destruct boxed;split;[exact New|split;[now right|reflexivity]|exact New|split;[now left|reflexivity]]. }
  destruct (NativeUnrTableScaleReturn.table_cursor i init es z Ready Ow Fit Earlier Prior
    prefix data site tail choices own live K M n p g xs slot tag tree index 125 k rho held mem op J
    Cut Beg Rest End At Map Ref Table Rows ltac:(lia) (or_intror eq_refl))
    as [Done|(pre & after & suffix & out & Reads & Part & Before & After & Seen & _ & Headers & Blocks)];[now left|right].
  exists pre,(after,(A.outside false out (at_host i choices own live (k (RVal (VIter q (S index)))) K),0)).
  split;[exact Reads|]. split.
  - eexists _,suffix,out,live. exact (conj Part (conj Before (conj After (conj eq_refl Seen)))).
  - split;[exact Before|]. destruct Working as (pos & vt & tr & Addr & Stored & Values).
    exists pos,vt,tr. cbn [fst]. split;[unfold addresses;now rewrite Headers|]. split;[now rewrite Blocks|exact Values].
Qed.

(* One final increment after changing another expression. The table
   supplying the iterator is the same one that funded the earlier copy. *)
Lemma last_increment : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall origin choices own M n a ps b g xs x stamp index rem body ret K prefix entry,
  let p := terms b in let q := stamped g p in
  let k := fun it => NativeUnrSource.turns_over 123 125 rem it (RVal (VIter q (S index))) body ret in
  let cmd := Invoke 125 [RVal (VIter q index)] k in
  b <> a -> S index = List.length (enc_terms xs) -> stamp < n ->
  copied_source i init es origin stamp b g xs x ->
  lookup b M = Some (Cell g (enc_expression xs x)) ->
  through_calls i init origin prefix (writes_terms a) ->
  result_at prefix i init es z choices own (fun _ => cmd) K (State M n) (Normal (RVal VUnit)) ->
  runs (initial i init) prefix entry -> stored_terms (fst (fst entry)) a ps ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  scan_with_terms prefix i init es z choices own (ret CNext) K (State M n) a ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros * Apart Count Time (old & handle & tau & who & h & first & F & N & Len & Start & One & Old & Held) New
    Flow Asked Reach Working.
  destruct (increment_from_slot false i init es z Ready Ow Fit Earlier Prior rho held mem op J End
    origin choices own M n a ps b g xs x stamp index (S index) rem body ret K prefix entry
    ltac:(lia) Count Time ltac:(exists old,handle,tau,who,h,first,F,N;
      exact (conj (Nat.lt_le_incl _ _ Len) (conj Start (conj One (conj Old Held))))) New (proj2 (subscript_effects _ _ _ _ _ Flow) b Apart) Asked Reach Working)
    as [Done|Run];[now left|right].
  rewrite <- (proj2 (proj2 (range_stop q index (S index) rem body ret (RVal VUnit)))).
  exact Run.
Qed.

Definition coefficient_paid_from base_gen rs origin i init es z choices own a L x clock ix k K :=
  let M := subtotal a L (stamp_after base_gen ix rs) (setting ix (entry_coefficient ix rs) rs) x in
  let c := access_clock clock ix rs in
  let value := RLoc (selected_from base_gen a ix rs) in
  access_cost (actual i) clock ix rs = None /\
  exists pre w suffix out saved,
    let target := response_point (actual i) choices own saved k K (Normal value) 0 in
    terms_only i init origin pre /\ through_calls i init origin pre (writes_terms a) /\ es = pre ++ suffix /\
    runs (initial i init) pre w /\ runs w suffix z /\
    snd w = (A.outside true out target,0) /\ receiver out = terms a /\
    client_at i target (choices,Running (k value) K (State M c)) /\
    stored_terms (fst (fst w)) a (setting ix (entry_coefficient ix rs) rs).

Definition coefficient_paid := coefficient_paid_from 0.
Definition subscript_paid := coefficient_paid [].

Lemma write_converted : forall base_gen rs, occupied rs ->
  forall E L a ix x y n env donor kind cur next K,
  let M := subtotal a L (stamp_after base_gen ix rs) (setting ix (entry_coefficient ix rs) rs) x in
  let delta := (entry_coefficient ix rs-y)%Z in let z := NativeCxxInteger.convert (KI 128) delta in
  let N := subtotal a L (stamp_after base_gen ix rs) (setting ix z rs) x in
  let p := selected_from base_gen a ix rs in
  let k := NativeUnrTableSubtractLoop.after_subscript a env donor kind cur next in
  NativeCxxLogic.below n M ->
  fetch M (NativeUnrTableSubtractLoop.coefficient_field donor) = Some (V_wide y) ->
  fits_wide y ->
  exists failure, (forall t, kind = ByValue t -> failure = NativeUnrTableSubtractLoop.coefficient_failure kind next) /\
  NativeUnrTableSubtractReference.recording E [ChangeCell false p (V_wide z)]
    (Running (k (RLoc p)) K (State M n))
    (Running (NativeUnrTableSubtractLoop.next_term a donor next
       (NativeCxxInteger.in_kind (KI 128) delta) z failure) K (State N (S (S (S n))))).
Proof.
  intros base_gen rs Sorted E L a ix x y n env donor kind cur next K M delta z N p k Below Donor Y.
  set (j := NativeKernelCertificate.rows_before ix rs).
  assert (At : nth_error (setting ix (entry_coefficient ix rs) rs) j = Some (ix,entry_coefficient ix rs))
    by exact (NativeKernelCertificate.row_set_at _ _ _ Sorted).
  assert (Reads : forall val, fetch (subtotal a L (stamp_after base_gen ix rs) (setting ix val rs) x) p = Some (V_wide val)).
  { intros val. unfold fetch,NativeUnrTableSubtractResult.working. change (root p) with a.
    rewrite NativeCxxHeapLogic.lookup_cons_eq.
    assert (Live : NativeCxxValue.current p (Cell (stamp_after base_gen ix rs) (enc_expression (setting ix val rs) x)) = true)
      by (change (Nat.eqb (stamp_after base_gen ix rs) (stamp_after base_gen ix rs) = true); apply Nat.eqb_refl).
    rewrite Live.
    change (match option_map (fun r : value * value => VPair (fst r) (snd r))
        (nth_error (enc_terms (setting ix val rs)) j) with
      | Some u => path_get [PField s_second] u | None => None end = Some (V_wide val)).
    unfold enc_terms,j. rewrite nth_error_map,(NativeKernelCertificate.row_set_at _ _ _ Sorted). reflexivity. }
  pose proof (Reads (entry_coefficient ix rs)) as Read.
  assert (Write : assign false M p (V_wide z) = Some N).
  { unfold assign. change (root p) with a. unfold M,NativeUnrTableSubtractResult.working.
    rewrite NativeCxxHeapLogic.lookup_cons_eq.
    assert (Live : NativeCxxValue.current p (Cell (stamp_after base_gen ix rs) (enc_expression (setting ix (entry_coefficient ix rs) rs) x)) = true)
      by (change (Nat.eqb (stamp_after base_gen ix rs) (stamp_after base_gen ix rs) = true); apply Nat.eqb_refl).
    rewrite Live.
    pose proof (NativeKernelCertificate.path_set_row _ _ _ _ z At) as SetRow.
    unfold j in SetRow. rewrite (NativeKernelCertificate.set_row_set _ _ _ _ Sorted) in SetRow.
    assert (Put : path_set (NativeCxxValue.path p) (V_wide z) (enc_expression (setting ix (entry_coefficient ix rs) rs) x) =
        Some (enc_expression (setting ix z rs) x)).
    { change (match path_set [PRow j; PField s_second] (V_wide z)
          (VMap None (RInt (KU 32)) (RInt (KI 128)) (NativeKernelCertificate.coefficient_rows (setting ix (entry_coefficient ix rs) rs))) with
        | Some m => step_set (PField F_terms) m (enc_expression (setting ix (entry_coefficient ix rs) rs) x)
        | None => None end = Some (enc_expression (setting ix z rs) x)).
      unfold j. rewrite SetRow. reflexivity. }
    cbn [contents]. rewrite Put. now rewrite NativeCxxHeapLogic.update_cons_eq. }
  assert (Got : fetch N p = Some (V_wide z)).
  { exact (Reads z). }
  pose proof (NativeUnrTableSubtractReference.arithmetic_write true E M (S n) p (enc_expression (setting ix (entry_coefficient ix rs) rs) x)
    (entry_coefficient ix rs) (RVal (V_wide y)) y N (NativeCxxLogic.below_later n (S n) M Below (Nat.le_succ_diag_r _))
    (NativeCxxLogic.fetch_here _ _ _ [] _) eq_refl Read eq_refl Y Write) as Action.
  exact (NativeUnrTableSubtractLoop.subtraction_steps NativeUnrTableSubtractReference.ask_event
    NativeUnrTableSubtractReference.write_event E M n a env donor kind cur next K j (stamp_after base_gen ix rs)
    (entry_coefficient ix rs) y N Read Donor Y Action Got).
Qed.

Lemma write_coefficient : forall rs, occupied rs ->
  forall E L a ix x y n env donor kind cur next K,
  let M := subtotal a L (access_stamp ix rs) (setting ix (entry_coefficient ix rs) rs) x in
  let N := subtotal a L (access_stamp ix rs) (setting ix (entry_coefficient ix rs-y) rs) x in
  let p := selected_at a ix rs in
  let k := NativeUnrTableSubtractLoop.after_subscript a env donor kind cur next in
  NativeCxxLogic.below n M ->
  fetch M (NativeUnrTableSubtractLoop.coefficient_field donor) = Some (V_wide y) ->
  fits_wide y -> fits_wide (entry_coefficient ix rs-y) -> (entry_coefficient ix rs-y <> 0)%Z ->
  NativeUnrTableSubtractReference.recording E [ChangeCell false p (V_wide (entry_coefficient ix rs-y))]
    (Running (k (RLoc p)) K (State M n))
    (Running (next CNext) K (State N (S (S (S n))))).
Proof.
  intros rs Sorted E L a ix x y n env donor kind cur next K M N p k Below Donor Y Wide Nonzero.
  destruct (write_converted 0 rs Sorted E L a ix x y n env donor kind cur next K Below Donor Y)
    as (failure & _ & Run).
  pose proof (proj2 (NativeKernelLinear.wide_in_kind _) Wide) as Ok.
  unfold NativeUnrTableSubtractLoop.next_term in Run.
  rewrite (NativeCxxInteger.convert_in_kind _ _ Ok),Ok,(proj2 (Z.eqb_neq _ _) Nonzero) in Run.
  exact Run.
Qed.

Lemma first_coefficient : forall E L a ix x y n env donor kind cur next K,
  let M := subtotal a L 1 [(ix,0%Z)] x in
  let N := subtotal a L 1 [(ix,(0-y)%Z)] x in
  let p := borrowed_row a in
  let k := NativeUnrTableSubtractLoop.after_subscript a env donor kind cur next in
  NativeCxxLogic.below n M ->
  fetch M (NativeUnrTableSubtractLoop.coefficient_field donor) = Some (V_wide y) ->
  fits_wide y -> fits_wide (0-y) -> (0-y <> 0)%Z ->
  NativeUnrTableSubtractReference.recording E [ChangeCell false p (V_wide (0-y))]
    (Running (k (RLoc p)) K (State M n))
    (Running (next CNext) K (State N (S (S (S n))))).
Proof. exact (write_coefficient [] ltac:(constructor)). Qed.

Lemma client_to_request : forall es x z p b site dest,
  runs x es z -> snd x = (A.outside b site p,0) -> calling (snd z) = Some dest ->
  exists events y q, runs x events y /\ host_walk p events q /\ calling (snd y) = Some q.
Proof.
  induction es as [|e es IH];intros x z p b site dest Path At End.
  - inversion Path;subst z. exists [],x,p. split;[constructor|]. split;[constructor|].
    rewrite At in End |- *. cbn [calling A.outside] in End |- *.
    destruct (at_table p);[reflexivity|discriminate].
  - destruct (at_table p) eqn:Here.
    + exists [],x,p. split;[constructor|]. split;[constructor|].
      rewrite At. cbn [calling A.outside]. now rewrite Here.
    + destruct (NativeUnrTableBuilderFrame.client_match _ _ _ Path p
        (ex_intro _ site (f_equal (fun v => snd (A.active (fst v))) At)) Here dest End)
        as (ev & mid & next & tail & Split & Step & Rest & _ & Move).
      injection Split as <- <-.
      assert (One : host_walk p [e] next).
      { econstructor;[unfold non_table_step;rewrite Here;exact Move|constructor]. }
      assert (Prefix : runs x [e] mid) by (econstructor;[exact Step|constructor]).
      destruct (proj2 (client_gap _ _ _ One _ _ _ _ At Prefix)) as (flag & out & Place).
      destruct (IH mid z next flag out dest Rest Place End) as (events & y & q & Route & Gap & Asked).
      exists (e::events),y,q. split;[econstructor;eassumption|]. split;[|exact Asked].
      econstructor;[unfold non_table_step;rewrite Here;exact Move|exact Gap].
Qed.

Lemma converted_in_run : forall base_gen rs, occupied rs -> forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest origin choices own a L x clock ix env donor kind cur q index n rem body ret K v,
  let cont := turn_cont q index n rem body ret in
  let k := NativeUnrTableSubtractLoop.after_subscript a env donor kind cur cont in
  let M := subtotal a L (stamp_after base_gen ix rs) (setting ix (entry_coefficient ix rs) rs) x in
  let delta := (entry_coefficient ix rs-v)%Z in let val := NativeCxxInteger.convert (KI 128) delta in
  let ps := setting ix val rs in let N := subtotal a L (stamp_after base_gen ix rs) ps x in
  let c := access_clock clock ix rs in let f := S (S (S c)) in
  calling (snd z) = Some dest ->
  fetch M (NativeUnrTableSubtractLoop.coefficient_field donor) = Some (V_wide v) ->
  fits_wide v ->
  coefficient_paid_from base_gen rs origin i init es z choices own a L x clock ix k K ->
  exists failure, (forall t, kind = ByValue t -> failure = NativeUnrTableSubtractLoop.coefficient_failure kind cont) /\
  exists prefix entry, terms_only i init origin prefix /\
    through_calls i init origin prefix (writes_terms a) /\
    result_at prefix i init es z choices own (fun _ => NativeUnrTableSubtractLoop.next_term a donor cont
      (NativeCxxInteger.in_kind (KI 128) delta) val failure) K (State N f) (Normal (RVal VUnit)) /\
    runs (initial i init) prefix entry /\ stored_terms (fst (fst entry)) a ps.
Proof.
  intros base_gen rs Sorted. intros * Ready Ow Fit Earlier Prior. intros * End Donor V
    (_ & pre & w & suffix & out & saved & _ & Flow & Cut & Beg & Rest & Here & Ref & At & Store).
  set (start := at_host i choices own saved (k (RLoc (selected_from base_gen a ix rs))) K) in *.
  change (snd w = (A.outside true out start,0)) in Here.
  change (client_at i start (choices,Running (k (RLoc (selected_from base_gen a ix rs))) K (State M c))) in At.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (write_converted base_gen rs Sorted (actual i) L a ix x v c env donor kind cur cont K Low Donor V)
    as (failure & Diagnostic & Path).
  exists failure. split;[exact Diagnostic|].
  set (nextop := NativeUnrTableSubtractLoop.next_term a donor cont
    (NativeCxxInteger.in_kind (KI 128) delta) val failure) in *.
  destruct (Path (turn (actual i))) as (gap & Steps & Price).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Steps
    by (generalize (actual i);intros [];reflexivity).
  destruct (NativeUnrTableScaleReturn.traced_client i choices own saved (k (RLoc (selected_from base_gen a ix rs))) K M c
    gap nextop K N f At Steps) as (live & Walk & Seen).
  set (mid := at_host i choices own live nextop K).
  destruct (NativeUnrTableBuilderFrame.to_next_call _ _ _ Walk w suffix z dest Rest (ex_intro _ out
    (f_equal (fun v => snd (A.active (fst v))) Here)) End)
    as (y & rest & Parts & More & Remaining & _).
  destruct (proj2 (client_gap _ _ _ Walk w true out y Here More)) as (b & site & Active).
  assert (Len : List.length pre + List.length gap <= List.length es)
    by (rewrite Cut,Parts,!length_app;lia).
  assert (Start : a < NativeUnrTablePosted.clock (snd w)).
  { rewrite Here. change (a < next (client saved) + 0).
    rewrite <- (NativeUnrBufferHost.view_next own saved).
    change (a < next (src own saved) + 0). rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At).
    cbn [next]. exact (Nat.lt_le_trans _ _ _ (Low _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)) (Nat.le_add_r _ _)). }
  destruct (client_to_request _ _ _ _ _ _ _ Remaining Active End)
    as (gap2 & last & target & After & Local & Asked).
  assert (Map : fetch (memory (src own live)) (terms a) = Some (map_value T_terms (enc_terms ps))).
  { rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen).
    exact (map_fetch _ _ _ _ _ (NativeUnrTableSubtractResult.working_map a L (stamp_after base_gen ix rs) ps x f)). }
  destruct (NativeUnrTableSumCalls.settled_projection _ _ _ Ready Ow Fit Earlier Prior
    pre w gap y gap2 last target out start (terms a) (selected_from base_gen a ix rs) (V_wide val) b site _
    choices own live nextop K (enc_terms ps) Beg More After Len Here Ref I Start
    Walk Price Active Local Asked Map) as [-> History].
  destruct (indexed_table NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior
    _ _ _ _ _ History) as (slot & tag & t & keys & stamp & Addr & Stored & _ & _ & Rows).
  assert (Since : through_calls i init origin (pre ++ gap) (writes_terms a)).
  { refine (through_join _ _ _ _ _ _ Flow (through_client _ _ _ _ _ _ _ _ Beg _ Walk)).
    exists out. exact (f_equal (fun v => snd (A.active (fst v))) Here). }
  exists (pre ++ gap),y. split;[exact (proj1 (subscript_effects _ _ _ _ _ Since))|]. split;[exact Since|].
  pose proof (routed_join _ _ _ _ _ Beg More) as Joined.
  split.
  - exists y,rest,site,live. split;[now rewrite Cut,Parts,app_assoc|].
    exact (conj Joined (conj Remaining (conj Active Seen))).
  - split;[exact Joined|]. exists slot,tag,t. exact (conj Addr (conj Stored Rows)).
Qed.

Lemma coefficient_written : forall rs, occupied rs -> forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest origin choices own a L x clock ix env donor kind cur q index n rem body ret K v,
  let cont := turn_cont q index n rem body ret in
  let k := NativeUnrTableSubtractLoop.after_subscript a env donor kind cur cont in
  let M := subtotal a L (access_stamp ix rs) (setting ix (entry_coefficient ix rs) rs) x in
  let ps := setting ix (entry_coefficient ix rs-v) rs in let N := subtotal a L (access_stamp ix rs) ps x in
  let c := access_clock clock ix rs in let f := S (S (S c)) in
  calling (snd z) = Some dest ->
  fetch M (NativeUnrTableSubtractLoop.coefficient_field donor) = Some (V_wide v) ->
  fits_wide v -> fits_wide (entry_coefficient ix rs-v) -> (entry_coefficient ix rs-v <> 0)%Z ->
  coefficient_paid rs origin i init es z choices own a L x clock ix k K ->
  exists prefix entry, terms_only i init origin prefix /\
    through_calls i init origin prefix (writes_terms a) /\
    result_at prefix i init es z choices own (fun _ => cont CNext) K (State N f) (Normal (RVal VUnit)) /\
    runs (initial i init) prefix entry /\ stored_terms (fst (fst entry)) a ps.
Proof.
  intros rs Sorted. intros * Ready Ow Fit Earlier Prior. intros * End Donor V Wide Nonzero Paid.
  destruct (converted_in_run 0 rs Sorted _ _ _ _ Ready Ow Fit Earlier Prior dest origin choices own a L x clock ix
    env donor kind cur q index n rem body ret K v End Donor V Paid) as (failure & _ & Run).
  pose proof (proj2 (NativeKernelLinear.wide_in_kind _) Wide) as Ok.
  unfold NativeUnrTableSubtractLoop.next_term in Run.
  rewrite (NativeCxxInteger.convert_in_kind _ _ Ok),Ok,(proj2 (Z.eqb_neq _ _) Nonzero) in Run.
  exact Run.
Qed.

Lemma subscript_written : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest origin choices own a L x clock ix env donor kind cur q index n rem body ret K v,
  let cont := turn_cont q index n rem body ret in
  let k := NativeUnrTableSubtractLoop.after_subscript a env donor kind cur cont in
  let M := subtotal a L 1 [(ix,0%Z)] x in
  let ps := [(ix,(0-v)%Z)] in let N := subtotal a L 1 ps x in
  let c := S clock in let f := S (S (S c)) in
  calling (snd z) = Some dest ->
  fetch M (NativeUnrTableSubtractLoop.coefficient_field donor) = Some (V_wide v) ->
  fits_wide v -> fits_wide (0-v) -> (0-v <> 0)%Z ->
  subscript_paid origin i init es z choices own a L x clock ix k K ->
  exists prefix entry, terms_only i init origin prefix /\
    through_calls i init origin prefix (writes_terms a) /\
    result_at prefix i init es z choices own (fun _ => cont CNext) K (State N f) (Normal (RVal VUnit)) /\
    runs (initial i init) prefix entry /\ stored_terms (fst (fst entry)) a ps.
Proof. exact (coefficient_written [] ltac:(constructor)). Qed.

Lemma pay_coefficient : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest, calling (snd z) = Some dest ->
  forall base_gen rs, occupied rs ->
  forall origin choices own a L x clock ix q k K prefix data site h e rest,
  let M := subtotal a L base_gen rs x in let p := terms a in
  let cmd := Invoke 138 [RLoc p;RLoc q] k in
  let current := at_host i choices own h cmd K in
  let v := (A.outside false site current,0) in
  only_reads i init origin prefix -> es = prefix ++ e :: rest ->
  runs (initial i init) prefix (data,v) -> runs (data,v) (e::rest) z ->
  client_at i current (choices,Running cmd K (State M clock)) ->
  fetch M q = Some (V_index ix) -> fits_index ix ->
  coefficient_paid_from base_gen rs origin i init es z choices own a L x clock ix k K.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End base_gen rs Ordered.
  intros origin choices own a L x clock ix q k K prefix data site h e rest M p cmd current v
    Reads Cut Beg Rem At Key Size.
  assert (Lt : List.length prefix < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as View.
  destruct (prior_link (storage_at_launch NativeUnrTableCacheTag.launched_cache) _ _ _ Ready Ow Fit Earlier Prior
    prefix data v choices own h K 138 [RLoc p;RLoc q] k Lt Beg eq_refl) as (pi & Past & Base & Owned & Link).
  rewrite View in Link. cbn [memory next] in Link.
  destruct (NativeUnrTableSumCalls.subscript_table _ _ _ _ _ _ _ Link)
    as (slot & tag & t & keys & stamp & Addr & Stored & Indexed & Map).
  pose proof (NativeUnrTableSubtractResult.working_map a L base_gen rs x clock) as Imp.
  change (map_at T_terms (enc_terms rs) base_gen (State M clock) p) in Imp.
  assert (Rows : rows t = enc_terms rs).
  { pose proof (map_fetch _ _ _ _ _ Map) as X. rewrite (map_fetch _ _ _ _ _ Imp) in X. now injection X. }
  assert (Stamp : stamp = base_gen).
  { destruct Imp as (v0 & Left & _). destruct Map as (w & Right & _). rewrite Left in Right. now injection Right. }
  subst stamp.
  destruct (member_until _ _ _ _ _ _ Rem (eq_refl : calling v = Some current) End)
    as (from & steps & w & post & out & back & num & Found & Split & Head & Tail & Text & Back & Save & _ & Time).
  specialize (Time (sub_immediate current eq_refl)). subst num.
  pose proof (located_at (fst data) (actual i) choices own h 138 [RLoc p;RLoc q] k K p slot from
    eq_refl Addr Found) as Site.
  assert (Flow : through_calls i init origin (prefix ++ steps) (writes_terms a)).
  { refine (through_join _ _ _ _ _ _ _
      (through_member i init prefix (data,v) current from steps out back choices own h K 138
       [RLoc p;RLoc q] k (writes_terms a) Beg eq_refl eq_refl _ Found Text)).
    - intros allow Read _ base Before. exact (Reads allow Read (fun _ _ _ Bad => False_rect _ Bad) base Before).
    - right. eexists. reflexivity. }
  pose proof (proj2 (numbered_run _ _ _ _ _ Beg)) as Low.
  assert (Own : own_object p).
  { split;[reflexivity|]. constructor;[eexists;reflexivity|constructor]. }
  destruct (NativeUnrTableSubtractDispatch.term_segment i choices (local_store from) choices own h k K M clock
      (memory (space (fst data))) (next (space (fst data))) (calls (fst data)) (claims (fst data))
      slot tag t keys base_gen p q ix false
      (conj eq_refl (conj eq_refl (conj Stored (conj Indexed Low)))) Map Own Key Size ltac:(discriminate) At)
    as (full & b & fs & trace & live & N & j & result & tree1 & ks & g & Raw &
        _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Seen & Valid & Mapped & Held & Change).
  rewrite Site in Text.
  assert (Eta : space (fst data) = State (memory (space (fst data))) (next (space (fst data))))
    by (destruct (space (fst data));reflexivity).
  rewrite Eta in Text.
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Text eq_refl _ _ Raw eq_refl) as [-> Eq].
  injection Eq as -> ->.
  assert (Len : es = (prefix ++ trace) ++ post) by now rewrite Cut,Split,app_assoc.
  pose proof (routed_join _ _ _ _ _ Beg Head) as Before.
  destruct (subscript_effect base_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Held Mapped Change (proj1 Indexed) Rows Ordered) as [-> Reply].
  destruct (access_cost (actual i) clock ix rs) as [err|] eqn:Cost.
  - destruct Reply as [-> ->]. exfalso.
    refine (no_thrown_result i init es z Ready Ow Fit Earlier choices own k K (State M (access_clock clock ix rs))
      err dest End _ _).
    { unfold access_cost in Cost. destruct (NativeKernelCertificate.row_found ix rs);[discriminate|exact (serve_kind _ _ _ _ _ Cost)]. }
    eexists (prefix ++ trace),w,post,_,(NativeUnrTableCallbacks.at_clock live (access_clock clock ix rs)).
    exact (conj Len (conj Before (conj Tail (conj Back Seen)))).
  - destruct Reply as (-> & Order & ->).
    unfold coefficient_paid_from. split;[exact Cost|].
    eexists _,w,post,_,(NativeUnrTableCallbacks.at_clock live (access_clock clock ix rs)).
    split;[exact (proj1 (subscript_effects _ _ _ _ _ Flow))|].
    split;[exact Flow|]. split;[exact Len|]. split;[exact Before|]. split;[exact Tail|].
    split;[exact Back|]. split;[reflexivity|]. split;[exact Seen|].
    exists slot,tag,tree1. rewrite Save. exact (conj Addr (conj (proj1 (proj2 (proj2 Valid))) Order)).
Qed.

Local Abbreviation without_row ix rs := (remove_at (NativeKernelCertificate.rows_before ix rs) rs).

Lemma erase_zero_effect : forall gen rs ix, occupied rs -> In (ix,0%Z) rs ->
  forall E clock a L x k g keys tree physical r requests saved who h M old,
  NativeUnrTableSubtractBridge.term_saved who h saved (subtotal a L gen rs x) M (terms a) gen g tree ->
  map_at T_terms (rows tree) g (State M k) (terms a) ->
  NativeUnrTableSubtractCalls.term_change E clock (terms a) gen old (map fst rs) ix true k tree keys g physical r requests ->
  rows old = enc_terms rs ->
  k = clock /\ r = Normal (RVal (VSize 1)) /\ rows tree = enc_terms (without_row ix rs) /\ M = subtotal a L (S gen) (without_row ix rs) x.
Proof.
  intros gen rs ix Sorted Present. intros * Store Map Act Rows.
  assert (Member : NativeKernelCertificate.row_found ix rs = true).
  { unfold NativeKernelCertificate.row_found. apply existsb_exists. exists (ix,0%Z).
    split;[exact Present|apply Nat.eqb_refl]. }
  pose proof (NativeUnrTableStored.terms_indexed _ _ Rows) as Index. unfold indexed in Index.
  rewrite Rows in Index.
  inversion Act as [| | |j Rank|j b t Rank At Order Cells];subst.
  - destruct (NativeUnrTableCoefficients.coefficient_rank _ _ _ _ _ Index Sorted Rank) as [_ Miss]. congruence.
  - destruct (NativeUnrTableCoefficients.coefficient_rank _ _ _ _ _ Index Sorted Rank) as [<- _].
    rewrite Rows,NativeKernelLinear.remove_terms in Order.
    split;[reflexivity|]. split;[reflexivity|]. split;[exact Order|].
    exact (NativeUnrTableSubtractResult.saved_working _ _ _ _ _ _ _ _ _ _ _ _ _ Store Map Order).
Qed.

Lemma erase_zero_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall gen rs ix, occupied rs -> rows_fit rs -> In (ix,0%Z) rs ->
  forall choices own a L x clock q k K prefix entry,
  let M := subtotal a L gen rs x in let p := terms a in
  let cmd := Invoke 139 [RLoc p;RLoc q] (fun _ => k) in
  result_at prefix i init es z choices own (fun _ => cmd) K (State M clock) (Normal (RVal VUnit)) ->
  runs (initial i init) prefix entry -> stored_terms (fst (fst entry)) a rs ->
  fetch M q = Some (V_index ix) -> fits_index ix ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  exists after target, through_calls i init prefix after (writes_terms a) /\
    result_at after i init es z choices own (fun _ => k) K (State (subtotal a L (S gen) (without_row ix rs) x) clock)
      (Normal (RVal VUnit)) /\
    runs (initial i init) after target /\ stored_terms (fst (fst target)) a (without_row ix rs).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros gen rs ix Sorted Fits Present choices own a L x clock q code K prefix entry M p cmd
    ([data point] & tail & site & h & Cut & Beg & Rem & Here & At)
    Run (slot & tag & t & Addr & Stored & Rows) Key Size.
  assert (EqEntry : entry = (data,point)).
  { rewrite <- (List.app_nil_r prefix) in Beg.
    pose proof (drop_walk _ _ _ _ _ Run _ _ Beg) as Empty. now inversion Empty. }
  subst entry. cbn [fst] in Addr,Stored.
  set (k := fun _ : rv => code).
  set (current := at_host i choices own h cmd K).
  set (v := (A.outside false site current,0)).
  change (point = v) in Here. subst point.
  change (client_at i current (choices,Running cmd K (State M clock))) in At.
  assert (Own : own_object p).
  { split;[reflexivity|]. constructor;[eexists;reflexivity|constructor]. }
  assert (Map : map_at T_terms (rows t) gen (State M clock) p).
  { rewrite Rows. apply NativeUnrTableSubtractResult.working_map. }
  pose proof (NativeUnrTableWrapRegistration.ordered_keys rs Sorted Fits t Rows) as Indexed.
  destruct tail as [|e rest].
  { left. assert (Eq : (data,v) = z) by now inversion Rem. subst z.
    change (Some current = Some (at_host i rho held mem op J)) in End.
    unfold current in End. injection End as Rho Op Stack Held Mem. subst rho op J held mem.
    left. left. intros _ _ _ _. rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At).
    exact (AtErase _ _ _ _ slot tag t (map fst rs) gen p q ix rs k Addr Stored Indexed Map Own Key Size Rows). }
  right.
  destruct (member_until _ _ _ _ _ _ Rem (eq_refl : calling v = Some current) End)
    as (from & steps & w & post & out & back & num & Found & Split & Head & Tail & Text & Back & Save & _ & Time).
  specialize (Time (eq_refl)). subst num.
  pose proof (located_at (fst data) (actual i) choices own h 139 [RLoc p;RLoc q] k K p slot from
    eq_refl Addr Found) as Site.
  assert (Flow : through_calls i init prefix (prefix ++ steps) (writes_terms a)).
  { refine (through_member i init prefix (data,v) current from steps out back choices own h K 139
      [RLoc p;RLoc q] k (writes_terms a) Beg eq_refl eq_refl _ Found Text).
    right. eexists. reflexivity. }
  pose proof (proj2 (numbered_run _ _ _ _ _ Beg)) as Low.
  destruct (NativeUnrTableSubtractDispatch.term_segment i choices (local_store from) choices own h k K M clock
      (memory (space (fst data))) (next (space (fst data))) (calls (fst data)) (claims (fst data))
      slot tag t (map fst rs) gen p q ix true
      (conj eq_refl (conj eq_refl (conj Stored (conj Indexed Low)))) Map Own Key Size (fun _ => NativeUnrTableStored.terms_inert _ _ _ Rows) At)
    as (full & b & fs & trace & live & N & j & result & tree1 & ks & g & Raw &
        _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Seen & Valid & Mapped & Held & Change).
  rewrite Site in Text.
  assert (Eta : space (fst data) = State (memory (space (fst data))) (next (space (fst data))))
    by (destruct (space (fst data));reflexivity).
  rewrite Eta in Text.
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Text eq_refl _ _ Raw eq_refl) as [-> Eq].
  injection Eq as -> ->.
  assert (Len : es = (prefix ++ trace) ++ post) by now rewrite Cut,Split,app_assoc.
  pose proof (routed_join _ _ _ _ _ Beg Head) as Before.
  destruct (erase_zero_effect gen rs ix Sorted Present _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Held Mapped Change Rows)
    as [-> [-> [Order ->]]].
  exists (prefix ++ trace),w. split;[exact Flow|]. split.
  - eexists w,post,_,(NativeUnrTableCallbacks.at_clock live clock).
    exact (conj Len (conj Before (conj Tail (conj Back Seen)))).
  - split;[exact Before|]. exists slot,tag,tree1.
    rewrite Save. exact (conj Addr (conj (proj1 (proj2 (proj2 Valid))) Order)).
Qed.

From CppL Require NativeKernelOrderedTableRemoveErase.

Definition kept_rows ix val rs :=
  let written := setting ix val rs in if Z.eqb val 0 then without_row ix written else written.
Definition kept_stamp gen val := if Z.eqb val 0 then S gen else gen.

Lemma stored_coefficient : forall rs ix val,
  occupied rs -> rows_fit rs -> fits_index ix -> fits_wide val ->
  occupied (setting ix val rs) /\ rows_fit (setting ix val rs).
Proof.
  intros * Sorted Fits Size Wide. split;[now apply NativeKernelCertificate.row_set_sorted|].
  unfold rows_fit in Fits |- *. rewrite every_forall in Fits |- *. apply Forall_forall. intros [u z0] InRow.
  apply (NativeKernelCertificate.row_set_in _ _ _ Sorted) in InRow.
  destruct InRow as [[-> ->]|[_ Old]];[exact (conj Size Wide)|exact ((proj1 (Forall_forall _ _)) Fits _ Old)].
Qed.

Lemma coefficient_next : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall choices own a L x clock ix q k K prefix entry gen rs val,
  let M := subtotal a L gen (setting ix val rs) x in
  let cmd := if Z.eqb val 0 then Invoke 139 [RLoc (terms a);RLoc q] (fun _ => k) else k in
  let kept := kept_rows ix val rs in let stamp := kept_stamp gen val in
  occupied rs -> rows_fit rs -> fits_index ix -> fits_wide val ->
  result_at prefix i init es z choices own (fun _ => cmd) K (State M clock) (Normal (RVal VUnit)) ->
  runs (initial i init) prefix entry -> stored_terms (fst (fst entry)) a (setting ix val rs) ->
  fetch M q = Some (V_index ix) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (occupied kept /\ rows_fit kept /\
   exists after target, through_calls i init prefix after (writes_terms a) /\
    result_at after i init es z choices own (fun _ => k) K (State (subtotal a L stamp kept x) clock)
      (Normal (RVal VUnit)) /\
    runs (initial i init) after target /\ stored_terms (fst (fst target)) a kept).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Sorted Fits Size Wide Asked Run Rows Key.
  destruct (stored_coefficient _ _ _ Sorted Fits Size Wide) as [Order Safe].
  unfold kept,stamp,kept_rows,kept_stamp,cmd in *.
  destruct (Z.eqb val 0) eqn:Zero.
  - assert (Present : In (ix,0%Z) (setting ix val rs)).
    { rewrite <- (proj1 (Z.eqb_eq _ _) Zero). eapply nth_error_In.
      exact (NativeKernelCertificate.row_set_at _ _ _ Sorted). }
    destruct (erase_zero_in_run i init es z Ready Ow Fit Earlier Prior rho held mem op J End
      gen _ ix Order Safe Present choices own a L x clock q k K prefix entry Asked Run Rows Key Size)
      as [Done|Cleared];[now left|right].
    exact (conj (NativeKernelOrderedTableRemoveErase.strongly_remove_at _ _ _ _ Order)
      (conj (NativeKernelLinear.every_remove _ _ _ _ Safe) Cleared)).
  - right. split;[exact Order|]. split;[exact Safe|]. exists prefix,entry.
    exact (conj (fun _ _ _ _ before => before) (conj Asked (conj Run Rows))).
Qed.

Lemma pay_subscript : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest, calling (snd z) = Some dest ->
  forall origin choices own a L x clock ix q k K prefix data site h e rest,
  let M := subtotal a L 0 [] x in let p := terms a in
  let cmd := Invoke 138 [RLoc p;RLoc q] k in
  let current := at_host i choices own h cmd K in
  let v := (A.outside false site current,0) in
  only_reads i init origin prefix -> es = prefix ++ e :: rest ->
  runs (initial i init) prefix (data,v) -> runs (data,v) (e::rest) z ->
  client_at i current (choices,Running cmd K (State M clock)) ->
  fetch M q = Some (V_index ix) -> fits_index ix ->
  subscript_paid origin i init es z choices own a L x clock ix k K.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Reads Cut Beg Rem At Key Size.
  exact (pay_coefficient _ _ _ _ Ready Ow Fit Earlier Prior _ End 0 [] ltac:(constructor)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reads Cut Beg Rem At Key Size).
Qed.

Lemma subtraction_with_rows : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall base_gen rs, occupied rs -> rows_fit rs ->
  forall origin choices own a L x clock ix donor v p q next K,
  let M := subtotal a L base_gen rs x in let name := NativeUnrTableSubtractLoop.variable_field donor in
  let k := NativeUnrTableSubtractLoop.after_subscript a (NativeUnrTableSubtractText.sub_env p q)
    donor NativeUnrTableSubtractResult.subtract_kind None next in
  let cmd := Invoke 138 [RLoc (terms a);RLoc name] k in
  root donor <> a -> fetch M donor = Some (VPair (V_index ix) (V_wide v)) ->
  fits_index ix -> fits_wide v ->
  read_result origin i init es z choices own (fun _ => cmd) K (State M clock) (Normal (RVal VUnit)) ->
  forall residual : Prop,
  (forall data site h, let current := at_host i choices own h cmd K in
     let pt := (A.outside false site current,0) in
     op = cmd -> z = (data,pt) -> only_reads i init origin es ->
     runs (initial i init) es (data,pt) ->
     client_at i current (choices,Running cmd K (State M clock)) ->
     stored_terms (fst data) a rs \/ residual) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  residual \/ coefficient_paid_from base_gen rs origin i init es z choices own a L x clock ix k K.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End base_gen rs Order Values.
  intros origin choices own a L x clock ix donor v p q next K M name k cmd Apart Pair FitIx Wide
    (prefix & Flow & [data point] & tail & site & h & Cut & Beg & Rest & Here & At) residual EndCase.
  set (current := at_host i choices own h cmd K).
  set (pt := (A.outside false site current,0)).
  change (point = pt) in Here. subst point.
  change (client_at i current (choices,Running cmd K (State M clock))) in At.
  destruct tail as [|e tail].
  2: { right. right. refine (pay_coefficient _ _ _ _ Ready Ow Fit Earlier Prior _ End base_gen rs Order
         origin choices own a L x clock ix name k K prefix data site h e tail Flow Cut Beg Rest At _ FitIx).
       exact (NativeCxxLogic.fetch_member _ _ F_first _ _ Pair eq_refl). }
  rewrite app_nil_r in Cut. subst prefix.
  assert (Eq : (data,pt) = z) by now inversion Rest. subst z.
  change (Some current = Some (at_host i rho held mem op J)) in End.
  unfold current in End. injection End as Rho Op Stack Held Mem. subst rho op J held mem.
  destruct (EndCase data site h eq_refl eq_refl Flow Beg At) as [(slot & tag & tree0 & Addr & Stored & Rows)|Other].
  2: { right. now left. }
  left. left. left. intros _ _ _ _. rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At).
  refine (AtSubtraction _ _ _ _ slot tag tree0 (map fst rs) base_gen rs a (NativeUnrTableSubtractText.sub_env p q)
    donor NativeUnrTableSubtractResult.subtract_kind None next ix v Addr Stored
    (NativeUnrTableWrapRegistration.ordered_keys rs Order Values _ Rows) _ Rows Apart Pair FitIx Wide).
  rewrite Rows. apply NativeUnrTableSubtractResult.working_map.
Qed.

Lemma subtraction_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall origin choices own a L x clock ix donor v p q next K,
  let M := subtotal a L 0 [] x in let name := NativeUnrTableSubtractLoop.variable_field donor in
  let k := NativeUnrTableSubtractLoop.after_subscript a (NativeUnrTableSubtractText.sub_env p q)
    donor NativeUnrTableSubtractResult.subtract_kind None next in
  let cmd := Invoke 138 [RLoc (terms a);RLoc name] k in
  root donor <> a -> fetch M donor = Some (VPair (V_index ix) (V_wide v)) ->
  fits_index ix -> fits_wide v ->
  read_result origin i init es z choices own (fun _ => cmd) K (State M clock) (Normal (RVal VUnit)) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (op = cmd /\ result_at es i init es z choices own (fun _ => cmd) K (State M clock) (Normal (RVal VUnit)) /\
    ~ NativeUnrTableFreshTerms.empty_terms (fst (fst z)) a) \/
  subscript_paid origin i init es z choices own a L x clock ix k K.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros origin choices own a L x clock ix donor v p q next K M name k cmd Apart Pair FitIx Wide Read.
  refine (subtraction_with_rows _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End 0 [] ltac:(constructor) I
    origin choices own a L x clock ix donor v p q next K Apart Pair FitIx Wide Read _ _).
  intros data site h current pt Op Eq Flow Beg At.
  enough (Dec : NativeUnrTableFreshTerms.empty_terms (fst data) a \/
      ~NativeUnrTableFreshTerms.empty_terms (fst data) a).
  { destruct Dec as [(slot & tag & Addr & Stored)|Missing].
    - left. exists slot,tag,Leaf. exact (conj Addr (conj Stored eq_refl)).
    - right. split;[exact Op|]. rewrite Eq. split;[|exact Missing].
      exists (data,pt),[],site,h. exact (conj (eq_sym (app_nil_r es)) (conj Beg (conj (Stay _ _ _ _) (conj eq_refl At)))). }
  pose proof (proj1 (secured_before (storage_at_launch NativeUnrTableCacheTag.launched_cache)
    _ _ Ready Ow Fit _ _ _ Prior Earlier Beg)) as Owned.
  destruct (addresses (fst data) (terms a)) as [slot|] eqn:Addr.
  2: { right. intros (u & g & A0 & _). change (addresses (fst data) (terms a) = Some u) in A0. congruence. }
  destruct (NativeUnrTableReclamation.receiver_table _ _ _ (directory_owned _ Owned) Addr)
    as (tag & [|l j key val height r] & Stored).
  - left. exists slot,tag. now split.
  - right. intros (u & g & A0 & T). change (addresses (fst data) (terms a) = Some u) in A0.
    rewrite Addr in A0. injection A0 as <-.
    pose proof (read_table_exact _ _ _ _ Stored) as LookupTable. rewrite (read_table_exact _ _ _ _ T) in LookupTable. discriminate.
Qed.

Definition difference_rows rs ix v :=
  setting ix (entry_coefficient ix rs - v) rs.
Definition difference_result i init es z choices own origin a L n rs ix v x y ret K :=
  let clock := S (S (S (access_clock n ix rs))) in
  let ps := difference_rows rs ix v in
  access_cost (actual i) n ix rs = None /\
  exists prefix, through_calls i init origin prefix (writes_terms a) /\
    result_at prefix i init es z choices own ret K
      (State L (NativeUnrTableSubtractText.final_clock (actual i) clock x y))
      (NativeUnrTableSubtractText.final_result (actual i) clock ps x y) /\
    (NativeCxxInteger.in_kind (KI 128) (x-y) = true -> carried_at i init prefix ps).

Lemma single_difference : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall origin stamp choices own a L rs x n p b g ix v y ret K,
  let q := at_cell b in let receiver := terms b in let M := subtotal a L 0 rs x in
  let body := NativeUnrTableSubtractText.sub_body a p q in let done := subtraction_return a p q in
  let F := Automatic a :: Caller ret :: K in let xs := [(ix,v)] in
  let cmd := scan_begin receiver 1 body done in
  b <> a -> stamp < n -> occupied rs -> rows_fit rs ->
  fits_index ix -> fits_wide v -> fits_wide (entry_coefficient ix rs-v) -> (entry_coefficient ix rs-v <> 0)%Z ->
  fits_wide y ->
  copied_source i init es origin stamp b g xs y ->
  lookup b L = Some (Cell g (enc_expression xs y)) ->
  scan_with_terms origin i init es z choices own cmd F (State M n) a rs ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  difference_result i init es z choices own origin a L n rs ix v x y ret K.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros origin stamp choices own a L rs x n p b g ix v y ret K q receiver M body done F xs cmd
    Apart Time Order Fits Key Val Wide Different Y Source CellAt
    (start & entry & Reads & ([data node] & tail & site & h & Cut & Beg & Rest & Here & At)
     & Start & Working).
  assert (EqEntry : entry = (data,node)).
  { rewrite <- (List.app_nil_r start) in Beg.
    pose proof (drop_walk _ _ _ _ _ Start _ _ Beg) as Empty. now inversion Empty. }
  subst entry. cbn [fst] in Working. cbn [snd] in Here. subst node.
  assert (LStart : List.length start <= List.length es) by (rewrite Cut,length_app;lia).
  assert (Right : lookup b M = Some (Cell g (enc_expression xs y))).
  { unfold M,NativeUnrTableSubtractResult.working. now rewrite NativeCxxHeapLogic.lookup_cons_ne by exact Apart. }
  assert (Map : map_at T_terms (enc_terms xs) g (State M n) receiver).
  { exists (enc_expression xs y). split;[exact Right|]. split;[left|];reflexivity. }
  assert (Donor : scan_with_terms start i init es z choices own cmd F (State M n) b xs).
  { eexists start,_. split;[intros allow read other base prev;exact prev|]. split.
    - eexists _,tail,site,h. exact (conj Cut (conj Beg (conj Rest (conj eq_refl At)))).
    - split;[exact Beg|].
      destruct Source as (t & out & tau & who & saved & first & G & N & Len & Prefix & One & Old & Held).
      exact (terms_between i init (List.length es) Ready Ow Fit Earlier Prior origin t out tau who saved first G N stamp
        start data site choices own h cmd F M n b g xs y Prefix Beg One At (Nat.lt_le_incl _ _ Len)
        LStart Time Reads Old Right Held). }
  destruct (subtract_nonempty i init es z Ready Ow Fit Earlier Prior rho held mem op J End
    start choices own M n a p b g ix v [] F Map Donor) as [Done|Pay];[now left|].
  set (loc := stamped g receiver). set (donor := NativeUnrSource.row_at loc 0).
  set (cont := turn_cont loc 0 1 0 body done).
  pose proof (map_row _ _ _ _ _ 0 _ _ Map eq_refl) as Pair.
  destruct (subtraction_with_rows _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End 0 rs Order Fits
    start choices own a L x n ix donor v p q cont F Apart Pair Key Val Pay False)
    as [Done|[Bad|Got]];[|now left|contradiction|].
  - intros current out live pt state _ _ Flow Past Seen. left.
    refine (terms_in_order i init (List.length es) Ready Ow Fit Earlier Prior start data site choices own h cmd F M n
      es current out choices own live (reverse_command a p q donor cont) F M n a 0 rs x
      Beg Past At Seen LStart (Nat.le_refl _) (or_intror LStart) _
      (NativeCxxHeapLogic.lookup_cons_eq _ _ _) (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Working).
    intros allow Read _ base Before. exact (Flow allow Read (fun _ _ _ Bad => False_rect _ Bad) base Before).
  - set (t := access_clock n ix rs). set (after := S (S (S t))).
    set (ps := difference_rows rs ix v). set (gen := access_stamp ix rs).
    set (N := subtotal a L gen ps x).
    pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (V_wide v) Pair eq_refl) as Current.
    cbn [memory] in Current. unfold M,NativeUnrTableSubtractResult.working in Current.
    rewrite NativeCxxLogic.fetch_there in Current by exact Apart.
    destruct (coefficient_written rs Order _ _ _ _ Ready Ow Fit Earlier Prior _ start choices own a L x n ix
      (NativeUnrTableSubtractText.sub_env p q) donor NativeUnrTableSubtractResult.subtract_kind None loc 0 1 0
      body done F v End ltac:(unfold NativeUnrTableSubtractResult.working;rewrite NativeCxxLogic.fetch_there by exact Apart;exact Current)
      Val Wide Different Got) as (prefix & point & _ & Flow & Asked & Reach & Rows).
    assert (Whole : through_calls i init origin prefix (writes_terms a)).
    { refine (through_join _ _ _ _ _ _ _ Flow).
      intros allow Read _ base Before. exact (Reads allow Read (fun _ _ _ Bad => False_rect _ Bad) base Before). }
    assert (New : lookup b N = Some (Cell g (enc_expression xs y))).
    { unfold N,NativeUnrTableSubtractResult.working. now rewrite NativeCxxHeapLogic.lookup_cons_ne by exact Apart. }
    assert (Later : stamp < after).
    { unfold after,t,access_clock. destruct (NativeKernelCertificate.row_found ix rs);lia. }
    destruct (last_increment _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End origin choices own
      N after a ps b g xs y stamp 0 0 body done F prefix point Apart eq_refl Later Source New Whole Asked Reach Rows)
      as [Done|Finish];[now left|].
    assert (Coeff : fetch N (NativeUnrTableSubtractText.constant_field q) = Some (V_wide y))
      by exact (NativeCxxLogic.fetch_member _ _ F_constant _ _ (NativeCxxHeapLogic.fetch_cell _ _ _ _ New) eq_refl).
    right. split;[exact (proj1 Got)|].
    unfold NativeUnrTableSubtractText.final_result,NativeUnrTableSubtractText.final_clock.
    destruct (NativeCxxInteger.in_kind (KI 128) (x-y)) eqn:OK.
    + destruct (subtraction_moved _ _ _ _ Ready Ow Fit Earlier Prior _ choices own L after a p q gen ps x y ret K prefix
        End OK Coeff Y Finish) as (last & Local & Sent & Handed).
      exists last. split;[|exact (conj Sent (fun _ => Handed))].
      refine (through_join _ _ _ _ _ _ Whole _).
      intros allow Read _ base Before. exact (Local allow Read (fun _ _ _ Bad => False_rect _ Bad) base Before).
    + destruct Finish as (atExit & state & Local & Exit & _).
      assert (Below : NativeCxxLogic.below after N).
      { destruct Exit as (h0 & suffix & tag & live & _ & _ & _ & _ & Seen).
        exact (running_below _ _ _ _ _ _ _ _ Seen). }
      pose proof (NativeUnrTableSubtractText.subtraction_exit (actual i) L after a p q gen ps x y ret K
        Below Coeff Y) as LeaveNow.
      rewrite OK in LeaveNow.
      destruct (advance_result_at atExit i init es z choices own (fun _ => done CNext) F N after (Normal (RVal VUnit))
        ret K _ _ _ _ End Exit LeaveNow) as (last & LaterReads & Sent).
      unfold NativeUnrTableSubtractText.final_clock,NativeUnrTableSubtractText.final_result in Sent. rewrite OK in Sent.
      exists last. split;[|split;[exact Sent|discriminate]].
      refine (through_join _ _ _ _ _ _ Whole _).
      intros allow Read _ base Before.
      exact (through_join _ _ _ _ _ _ Local LaterReads allow Read (fun _ _ _ Bad => False_rect _ Bad) base Before).
Qed.


Local Abbreviation reverse_turn f c :=
  (turn_cont (stamped 1 (reverse_member c)) 0 1 0
    (NativeUnrTableSubtractText.sub_body (S (S f)) (payload c) (at_cell (S c)))
    (subtraction_return (S (S f)) (payload c) (at_cell (S c)))).
Local Abbreviation reverse_at f c :=
  (NativeUnrTableSubtractLoop.after_subscript (S (S f))
    (NativeUnrTableSubtractText.sub_env (payload c) (at_cell (S c)))
    (reverse_donor c) NativeUnrTableSubtractResult.subtract_kind None (reverse_turn f c)).

Definition comparison_advanced source i init es z choices own a clock M c call K ix y :=
  (exists f, clock < f /\ read_result source i init es z choices own call K (State M f) (Normal comparison_error)) \/
  exists g H cs f,
    let N := comparison_update a g H cs ix y M in
    let p := at_cell (S c) in let q := payload c in
    let L := NativeUnrTableScaleText.factor_memory (S f) 0 N in
    let F := reverse_frames f a p q call K in let d := S (S f) in
    let cmd := reverse_command d q p (reverse_donor c) (reverse_turn f c) in
    clock < f /\ lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) /\
    fits_wide (0-y+0) /\ fits_size (S (List.length cs)) /\
    read_result source i init es z choices own (fun _ => cmd) F (State (reverse_store f N y) (S d))
      (Normal (RVal VUnit)) /\
    subscript_paid source i init es z choices own d L y (S d) ix (reverse_at f c) F /\
    exists prefix entry, terms_only i init source prefix /\ through_calls i init source prefix (writes_terms d) /\
      result_at prefix i init es z choices own (fun _ => reverse_turn f c CNext) F
        (State (subtotal d L 1 [(ix,(-1)%Z)] y) (S (S (S (S (S d)))))) (Normal (RVal VUnit)) /\
      runs (initial i init) prefix entry /\ stored_terms (fst (fst entry)) d [(ix,(-1)%Z)].

Lemma advance_comparison : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall source choices own a clock R c call K ix y,
  let M := completed R ix c (enc_expression [] y) in
  fits_index ix -> S c < clock ->
  comparison_continues source i init es z choices own a clock M c call K ix y ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  comparison_advanced source i init es z choices own a clock M c call K ix y.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros source choices own a clock R c call K ix y M Size Older [Fail|(g & H & cs & f & Later & Stored & Wide & Count & Installed & Scan)].
  { right. now left. }
  set (N := comparison_update a g H cs ix y M) in *.
  set (p := at_cell (S c)) in *. set (q := payload c) in *.
  set (F := reverse_frames f a p q call K) in *.
  set (U := reverse_store f N y) in *.
  set (d := S (S f)).
  assert (Away : S c <> a).
  { intros <-. unfold M,NativeUnrTablePathConvertEqual.completed_heap in Stored.
    rewrite NativeCxxHeapLogic.lookup_cons_eq in Stored. discriminate. }
  assert (Map : map_at T_terms (enc_terms (reverse_rows ix)) 1 (State U (S d)) (reverse_member c)).
  { exists (enc_expression (reverse_rows ix) 0). split;[|split;[left|];reflexivity].
    change (lookup (S c) U = Some (Cell 1 (enc_expression (reverse_rows ix) 0))).
    unfold U,NativeUnrTableSubtractResult.working,NativeUnrTableScaleText.factor_memory,N.
    rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
    rewrite NativeCxxHeapLogic.lookup_update_other by exact Away.
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct (subtract_nonempty i init es z Ready Ow Fit Earlier Prior rho held mem op J End
    source choices own U (S d) d q (S c) 1 ix 1 [] F Map Scan) as [Done|Pay];[now left|].
  destruct (subtraction_in_run i init es z Ready Ow Fit Earlier Prior rho held mem op J End
    source choices own d (NativeUnrTableScaleText.factor_memory (S f) 0 N) y (S d) ix (reverse_donor c) 1 q p
    (reverse_turn f c) F ltac:(change (S c <> S (S f));lia) (map_row _ _ _ _ _ 0 _ _ Map eq_refl)
    Size ltac:(unfold fits_wide;lia) Pay) as [Done|Next];[now left|].
  right. right. exists g,H,cs,f.
  split;[exact Later|]. split;[exact Stored|]. split;[exact Wide|]. split;[exact Count|]. split;[exact Pay|].
  destruct Next as [[_ [AtEnd Missing]]|Got].
  2: { split;[exact Got|].
       refine (subscript_written i init es z Ready Ow Fit Earlier Prior _ source choices own d
         (NativeUnrTableScaleText.factor_memory (S f) 0 N) y (S d) ix
         (NativeUnrTableSubtractText.sub_env q p) (reverse_donor c)
         NativeUnrTableSubtractResult.subtract_kind None (stamped 1 (reverse_member c)) 0 1 0
         (NativeUnrTableSubtractText.sub_body d q p) (subtraction_return d q p) F 1 End _
         ltac:(unfold fits_wide;lia) ltac:(unfold fits_wide;lia) ltac:(lia) Got).
       pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (V_wide 1)
         (map_row _ _ _ _ _ 0 _ _ Map eq_refl) eq_refl) as Read.
       cbn [memory] in Read. unfold U,NativeUnrTableSubtractResult.working in Read |- *.
       rewrite NativeCxxLogic.fetch_there in Read |- * by (change (S c <> d);unfold d;lia).
       exact Read. }
  exfalso. apply Missing.
  destruct AtEnd as ([data state] & tail & site & h & Cut & Beg & Rest & Here & At).
  assert (Len : List.length tail = 0).
  { apply (f_equal (@List.length _)) in Cut. rewrite length_app in Cut. lia. }
  destruct tail;[|discriminate].
  assert (Same : (data,state) = z) by now inversion Rest. subst z.
  set (cmd := reverse_command d q p (reverse_donor c) (reverse_turn f c)).
  change (state = (A.outside false site (at_host i choices own h cmd F),0)) in Here. subst state.
  refine (installed_in_prefix i init es Ready Ow Fit Earlier Prior 0 d (enc_expression [] y)
    es data site choices own h cmd F U (S d) Installed (Nat.le_refl _) Beg At _ eq_refl).
  apply NativeCxxHeapLogic.lookup_cons_eq.
Qed.

Definition comparison_change a M ix y Q answer :=
  (answer = comparison_error /\ Q = M) \/
     exists g H cs,
       lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) /\
       fits_wide (0-y+0) /\ fits_size (S (List.length cs)) /\
       NativeUnrTableBuildConstrain.constraint_recorded a (comparison_update a g H cs ix y M) (S g) H
         (cs ++ [NativeUnrTableFinishText.constraint_value
           (NativeUnrTableFinishInvocation.kept_pairs (reverse_rows ix)) (0-y+0)%Z])
         (NativeUnrTableFinishInvocation.kept_pairs [(ix,(-1)%Z)]) (y-0+0) Q (Normal answer).

Definition comparison_finished source i init es z choices own a clock M call K ix y :=
  exists prefix Q j answer,
    clock < j /\ terms_only i init source prefix /\
    result_at prefix i init es z choices own call K (State Q j) (Normal answer) /\
    comparison_change a M ix y Q answer.

Lemma return_comparison : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall source choices own a clock R c call K ix y,
  let M := completed R ix c (enc_expression [] y) in
  fits_index ix -> fits_wide y -> a < clock -> S c < clock ->
  copied_source i init es source (S clock) (S c) 1 (reverse_rows ix) 0 ->
  comparison_advanced source i init es z choices own a clock M c call K ix y ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  comparison_finished source i init es z choices own a clock M call K ix y.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros * Size Wide Early Older Donor [(j & Later & prefix & Flow & Result)|
    (g & H & cs & f & Later & Stored & Safe & Count & _ & _ & prefix & entry & Terms & Flow & At & Reach & Work)].
  { right. exists prefix,M,j,comparison_error.
    exact (conj Later (conj (reads_terms_only _ _ _ _ Flow) (conj Result (or_introl (conj eq_refl eq_refl))))). }
  set (N := comparison_update a g H cs ix y M) in *.
  set (p := at_cell (S c)) in *. set (q := payload c) in *.
  set (L := NativeUnrTableScaleText.factor_memory (S f) 0 N) in *.
  set (F := reverse_frames f a p q call K) in *.
  set (d := S (S f)) in *. set (j := S (S (S (S (S d))))) in *.
  set (ps := [(ix,(-1)%Z)]) in *.
  set (T := subtotal d L 1 ps y) in *.
  assert (Away : S c <> a).
  { intros <-. unfold M,NativeUnrTablePathConvertEqual.completed_heap in Stored.
    rewrite NativeCxxHeapLogic.lookup_cons_eq in Stored. discriminate. }
  assert (Left : lookup (S c) T = Some (Cell 1 (enc_expression (reverse_rows ix) 0))).
  { unfold T,NativeUnrTableSubtractResult.working,L,NativeUnrTableScaleText.factor_memory,N.
    rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
    rewrite NativeCxxHeapLogic.lookup_update_other by exact Away.
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct (last_increment i init es z Ready Ow Fit Earlier Prior rho held mem op J End
    source choices own T j d ps (S c) 1 (reverse_rows ix) 0 (S clock) 0 0
    (NativeUnrTableSubtractText.sub_body d q p) (subtraction_return d q p) F prefix entry
    ltac:(lia) eq_refl ltac:(lia) Donor Left Flow At Reach Work) as [Done|Scan];[now left|].
  assert (Const : fetch T (NativeUnrTableSubtractText.constant_field p) = Some (V_wide 0)).
  { exact (NativeCxxLogic.fetch_member _ _ F_constant _ (V_wide 0)
      (NativeCxxHeapLogic.fetch_cell _ _ _ _ Left) eq_refl). }
  set (k := S (S (S j))).
  set (F' := NativeUnrTableSubtractText.result_stack (S f) reverse_reply (Caller call :: K)).
  assert (Fits : fits_wide (y-0)) by (now rewrite Z.sub_0_r).
  destruct (subtraction_moved i init es z Ready Ow Fit Earlier Prior _ choices own L j d q p 1 ps y 0
    (comparison_return a q p (S f)) F' prefix End (proj2 (NativeKernelLinear.wide_in_kind _) Fits)
    Const ltac:(unfold fits_wide;lia) Scan) as (origin & Reads & Returned & Carry).
  set (xs := cs ++ [NativeUnrTableFinishText.constraint_value
    (NativeUnrTableFinishInvocation.kept_pairs (reverse_rows ix)) (0-y+0)%Z]).
  assert (Get : lookup a N = Some (Cell (S g) (NativeUnrTableRegistrationBound.around H xs))).
  { exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Stored). }
  assert (Rows : rows_fit ps).
  { unfold ps. cbn [rows_fit every fst snd]. split;[split;[exact Size|unfold fits_wide;cbn;lia]|exact I]. }
  destruct (constrain_difference i init es z Ready Ow Fit Earlier Prior rho held mem op J End
    origin choices own N (S f) a q p 0 k ix (-1) [] (y-0) reverse_reply (Caller call :: K) (S g) H xs
    ltac:(lia) ltac:(lia) ltac:(unfold fits_wide;lia) Get Rows Fits Returned Carry)
    as [Done|(D & g' & H' & cs' & M' & t & answer & pre & w & tail & out & h &
      Read & Path & Cut & Beg & Rest & Where & Seen & Time & Recorded & _)];[now left|right].
  change (S (S k) <= t) in Time.
  unfold NativeUnrTableBuildText.held_sub,NativeUnrTableScaleText.factor_memory in Read.
  rewrite !NativeCxxHeapLogic.lookup_cons_ne in Read by lia.
  rewrite Get in Read.
  assert (Values : g' = S g /\ H' = H /\ cs' = xs).
  { destruct H,H'. unfold NativeUnrTableRegistrationBound.around in Read. cbn in Read.
    injection Read as <- <- <- <- <- <- <- <- <-. auto. }
  destruct Values as [-> [-> ->]].
  destruct (NativeUnrTablePathBeforeText.before_leave (actual i) N (S f) k 0 ps (y-0) reverse_reply
    (Caller call :: K) t (Normal answer) a (S g) H xs _ _ M' ltac:(lia) ltac:(lia) Recorded)
    as (Q & Kept & Exit).
  assert (Seen' : result_at pre i init es z choices own comparison_end
      (difference_stack k (S f) reverse_reply (Caller call :: K)) (State M' t) (Normal answer)).
  { exists w,tail,out,h. exact (conj Cut (conj Beg (conj Rest (conj Where Seen)))). }
  pose proof (advance_result_at pre i init es z choices own _ _ M' t _ reverse_reply (Caller call :: K)
    (State Q t) (Normal answer) [] _ End Seen' Exit) as Back.
  assert (Shape : exists ok v, answer = RVal (VExp RUnit (RClass C_CoreError) ok v)).
  { destruct Kept as [(-> & _)|[-> _]];do 2 eexists;reflexivity. }
  destruct Shape as (ok & value & ->).
  destruct (read_advance pre i init es z choices own reverse_reply (Caller call :: K) Q t _
    call K (State Q t) (Normal (RVal (VExp RUnit (RClass C_CoreError) ok value))) [] _ End Back
    (NativeUnrTablePathEqualityText.equality_exit (actual i) Q t call K ok value))
    as (last & Final & Result).
  exists last,Q,t,(RVal (VExp RUnit (RClass C_CoreError) ok value)). split;[lia|]. split.
  - exact (through_join _ _ _ _ _ _ Terms (reads_terms_only _ _ _ _
       (through_join _ _ _ _ _ _ Reads (through_join _ _ _ _ _ _ Path Final)))).
  - split;[exact Result|]. right. exists g,H,cs. exact (conj Stored (conj Safe (conj Count Kept))).
Qed.

Definition equality_value U ix operand V (answer : rv) :=
  (answer = NativeUnrTableRegistrationBound.accepted VUnit /\ V = Linear.equal U (Linear.evar ix) operand) \/
  (answer = comparison_error /\ (V = U \/ V = Linear.before U (Linear.evar ix) operand 0)).

Definition comparison_changes a M ps rs y Q answer :=
  (answer = comparison_error /\ Q = M) \/
  exists g H cs,
    let more := cs ++ [NativeUnrTableFinishText.constraint_value
      (NativeUnrTableFinishInvocation.kept_pairs ps) (0-y+0)%Z] in
    let N := update a (Cell (S g) (NativeUnrTableRegistrationBound.around H more)) M in
    lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) /\
    fits_wide (0-y+0) /\ fits_size (S (List.length cs)) /\
    NativeUnrTableBuildConstrain.constraint_recorded a N (S g) H more
      (NativeUnrTableFinishInvocation.kept_pairs rs) (y-0+0)%Z Q (Normal answer).

Lemma comparison_model_with : forall M a ds limits G r U ix operand y Q answer ps rs,
  NativeKernelLinear.builder_at M a ds limits G r U ->
  NativeKernelLinearState.expr_equiv ps (0-y) (Linear.esub (Linear.evar ix) operand) ->
  NativeKernelLinearState.expr_equiv rs (y-0) (Linear.esub operand (Linear.evar ix)) ->
  rows_fit ps -> rows_fit rs -> comparison_changes a M ps rs y Q answer ->
  NativeKernelLinearMembers.moved a M Q /\
  exists V, NativeKernelLinear.builder_at Q a ds limits G r V /\ equality_value U ix operand V answer.
Proof.
  intros * Model Forward Reverse First Rows Change.
  pose proof (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Model) as Fixed.
  destruct Change as [[-> ->]|(g & H & cs & Old & Safe & Count & Second)].
  { split;[exact Fixed|]. exists U. split;[exact Model|right;now auto]. }
  set (xs := cs ++ [NativeUnrTableFinishText.constraint_value
    (NativeUnrTableFinishInvocation.kept_pairs ps) (0-y+0)%Z]) in *.
  set (N := update a (Cell (S g) (NativeUnrTableRegistrationBound.around H xs)) M) in *.
  pose proof (NativeUnrTableBuildLimitRun.limit_cons ds limits G M a r U H g cs ps (0-y)
    (Linear.esub (Linear.evar ix) operand) 0 (S g) xs Model Old Forward
    First
    (conj Safe (conj Count (conj eq_refl eq_refl)))) as One.
  assert (Moved : NativeKernelLinearMembers.moved a M N)
    by exact (NativeKernelLinearMembers.moved_step _ _ _ _ Fixed).
  destruct Second as [(-> & Wide & Bound & ->)|[-> ->]].
  - split;[exact (NativeKernelLinearMembers.moved_step _ _ _ _ Moved)|].
    exists (Linear.equal U (Linear.evar ix) operand). split;[|left;now split].
    exact (NativeUnrTableBuildLimitRun.limit_cons ds limits G N a r
      (Linear.before U (Linear.evar ix) operand 0) H (S g) xs rs (y-0)
      (Linear.esub operand (Linear.evar ix)) 0 (S (S g)) _ One
      (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Old) Reverse Rows
      (conj Wide (conj Bound (conj eq_refl eq_refl)))).
  - split;[exact Moved|]. exists (Linear.before U (Linear.evar ix) operand 0).
    split;[exact One|right;now auto].
Qed.

Lemma comparison_model : forall M a ds limits G r U ix operand y Q answer,
  NativeKernelLinear.builder_at M a ds limits G r U ->
  fits_index ix -> expr_same [] y operand -> comparison_change a M ix y Q answer ->
  NativeKernelLinearMembers.moved a M Q /\
  exists V, NativeKernelLinear.builder_at Q a ds limits G r V /\ equality_value U ix operand V answer.
Proof.
  intros * Model Size Same Change.
  pose proof (NativeKernelLinearTranslation.same_equiv _ _ _ (NativeKernelLinearVariable.evar_same ix)) as Left.
  pose proof (NativeKernelLinearTranslation.same_equiv _ _ _ Same) as Right.
  pose proof (NativeKernelLinearConstraints.equiv_subtract _ _ _ _ _ _ Left Right) as Forward.
  pose proof (NativeKernelLinearConstraints.equiv_subtract _ _ _ _ _ _ Right Left) as Reverse.
  refine (comparison_model_with M a ds limits G r U ix operand y Q answer (reverse_rows ix) [(ix,(-1)%Z)]
    Model Forward Reverse (NativeKernelLinearVariable.evar_rows_fit ix Size) _ Change).
  cbn [rows_fit every fst snd]. split;[split;[exact Size|unfold fits_wide;cbn;lia]|exact I].
Qed.

Definition first_subtraction i init es z choices own a n K R c ix v ds limits G r U operand :=
  comparison_reached i init es z choices own a n K R c ix v ds limits G r U operand /\
  exists R' clock call pre y,
    let M := completed R' ix c v in let lhs := [(ix,1%Z)] in
    let p := at_cell (S c) in let q := payload c in
    let ret := comparison_return a p q clock in
    let F := NativeUnrTableSubtractText.result_stack clock (first_comparison a p q) (Caller call :: K) in
    let copy := copy_clock (S clock) lhs 0 in let L := NativeUnrTableScaleText.factor_memory clock 0 M in
    NativeKernelLinearMembers.moved a R R' /\
    NativeKernelLinear.builder_at M a ds limits G r U /\
    NativeUnrTablePathConvertTarget.equal_resume n call /\
    result_at pre i init es z choices own
      (fun _ => NativeUnrTablePathConvertTarget.equal_cmd a c call) K (State M clock) (Normal (RVal VUnit)) /\
    v = enc_expression [] y /\ expr_same [] y operand /\ fits_wide y /\
    refuse_copy (actual i) (S clock) lhs 0 = None /\
    read_result pre i init es z choices own ret F
      (State L (NativeUnrTableSubtractText.final_clock (actual i) (S copy) 0 y))
      (NativeUnrTableSubtractText.final_result (actual i) (S copy) lhs 0 y) /\
    comparison_constraint pre i init es z choices own a clock M (first_comparison a p q)
      (Caller call :: K) ix copy y /\
    exists source, only_reads i init pre source /\
      copied_source i init es source (S clock) (S c) 1 lhs 0 /\
      comparison_continues source i init es z choices own a clock M c call K ix y /\
      comparison_advanced source i init es z choices own a clock M c call K ix y /\
      comparison_finished source i init es z choices own a clock M call K ix y.

Definition equality_at i init es z choices own a M k K ds limits G r U ix operand :=
  exists prefix Q j answer V,
    result_at prefix i init es z choices own k K (State Q j) (Normal answer) /\
    NativeKernelLinearMembers.moved a M Q /\
    NativeKernelLinear.builder_at Q a ds limits G r V /\
    equality_value U ix operand V answer.

Definition equality_returned i init es z choices own a M k K ds limits G r U ix operand :=
  equality_at i init es z choices own a M k K ds limits G (S r) U ix operand.

Lemma pop_equality : forall i init es z dest choices own a M k K ds limits G r U ix operand b cell call,
  calling (snd z) = Some dest -> a < b ->
  (forall ok v, call (RVal (VExp RUnit (RClass C_CoreError) ok v)) =
    Leave (k (RVal (VExp RUnit (RClass C_CoreError) ok v)))) ->
  equality_at i init es z choices own a ((b,cell)::M) call (Automatic b::K) ds limits G r U ix operand ->
  equality_at i init es z choices own a M k K ds limits G r U ix operand.
Proof.
  intros * End Older Resume (pre & Q & j & answer & V & At & [written ->] & Model & Value).
  rewrite NativeUnrTableTree.update_cons_ne in At,Model by lia.
  apply NativeKernelLinearConstraints.builder_at_pop in Model;[|exact Older].
  assert (Shape : exists ok value, answer = RVal (VExp RUnit (RClass C_CoreError) ok value)).
  { destruct Value as [[-> _]|[-> _]];do 2 eexists;reflexivity. }
  destruct Shape as (ok & value & ->).
  set (reply := RVal (VExp RUnit (RClass C_CoreError) ok value)) in *.
  destruct (advance_result_at pre i init es z choices own call (Automatic b::K) _ j (Normal reply)
    k K (State (update a written M) j) (Normal reply) [] dest End At
    ltac:(cbn [ends];unfold reply;rewrite Resume;apply pass_leave;apply resting)) as (last & Local & Returned).
  exists last,(update a written M),j,reply,V. exact (conj Returned (conj (ex_intro _ written eq_refl) (conj Model Value))).
Qed.

Lemma release_completed : forall i init es z dest choices own a M N n k K ds limits G r St f fw fs c ix v
    U operand prefix Q j answer V call,
  let stack := conversion_stack n k K in
  let L := NativeUnrTablePathConverted.read_heap a N n ix r f fw fs in
  let J := NativeUnrTablePathConverted.operand_stack f c stack in
  calling (snd z) = Some dest -> a < n -> n < f -> f < c ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) N -> NativeKernelLinearMembers.moved a (completed L ix c v) Q ->
  NativeKernelLinear.builder_at Q a ds limits G r V -> equality_value U ix operand V answer ->
  NativeUnrTablePathConvertTarget.equal_resume n call ->
  result_at prefix i init es z choices own call J (State Q j) (Normal answer) ->
  equality_returned i init es z choices own a M k K ds limits G r U ix operand.
Proof.
  intros * End Low Fresh Old Base Take Updated Checked Value Resume Result.
  assert (Shape : exists ok value, answer = RVal (VExp RUnit (RClass C_CoreError) ok value)).
  { destruct Value as [[-> _]|[-> _]];do 2 eexists;reflexivity. }
  destruct Shape as (ok & value & Eq). subst answer.
  destruct (NativeUnrTablePathConvertEqual.completed_update a N n ix r f fw fs c v Q Low Fresh Old Updated)
    as (H & Layout & Saved).
  rewrite Layout in Checked,Result.
  unfold NativeUnrTablePathConvertEqual.completed_heap,NativeUnrTablePathConverted.operand_store,
    NativeUnrTablePathConverted.read_heap,NativeUnrTablePathConverted.conversion_heap,
    after_types,typed_state,conversion_frame,frame_at in Checked.
  cbn [tick born memory next] in Checked.
  do 6 (apply NativeKernelLinearConstraints.builder_at_pop in Checked;[|lia]).
  pose proof (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Checked) as Level.
  pose proof (proj2 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Base))) as Bound.
  assert (Small : (Z.of_nat (S r) < 4294967296)%Z).
  { apply Nat2Z.inj_le in Bound. change (Z.of_nat (S r) <= 4096)%Z in Bound. lia. }
  destruct (restored_level _ _ _ Level Small) as (P & Up & Edited & _).
  set (reply := RVal (VExp RUnit (RClass C_CoreError) ok value)) in *.
  assert (Release : passage (actual i) []
    (Running (call reply) J (State (completed (NativeUnrTablePathConverted.read_heap a H n ix r f fw fs) ix c v) j))
    (Running (k reply) K (State P j))).
  { unfold reply. rewrite Resume. refine (passage_join _ [] _ _ [] _ _
      (conversion_return _ a H n ix P r j k K (Normal _) Low Level Up)).
    do 4 apply pass_leave. apply resting. }
  destruct (advance_result_at prefix i init es z choices own call J _ j (Normal reply) k K (State P j)
    (Normal reply) [] dest End Result Release) as (last & _ & Posted).
  exists last,P,j,reply,V. split;[exact Posted|]. split.
  - destruct Edited as [lastCell ->],Saved as [c1 ->].
    apply NativeKernelLinearMembers.moved_step. apply NativeKernelLinearMembers.moved_step.
    exact (proj1 (NativeKernelLinearMembers.level_assigned _ _ _ _ Take)).
  - rewrite (fuel_restored _ Small) in Up.
    exact (conj (proj1 (NativeKernelLinearRanges.builder_fuel_set _ _ _ _ _ _ _ _ _ Checked Bound Up)) Value).
Qed.

Lemma release_comparison : forall i init es z dest choices own a M N n k K ds limits G r St f fw fs R c ix v U operand,
  let stack := conversion_stack n k K in
  let L := NativeUnrTablePathConverted.read_heap a N n ix r f fw fs in
  let J := NativeUnrTablePathConverted.operand_stack f c stack in
  calling (snd z) = Some dest -> a < n -> n < f -> f < c -> fits_index ix ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) N -> NativeKernelLinearMembers.moved a L R ->
  first_subtraction i init es z choices own a n J R c ix v ds limits G r U operand ->
  equality_returned i init es z choices own a M k K ds limits G r U ix operand.
Proof.
  intros * End Low Fresh Old Size Base Take Move
    [_ (R' & clock & call & pre & y & Next & Model & Resume & _ & _ & Same & _ & _ & _ & _ &
      source & _ & _ & _ & _ & prefix & Q & j & answer & Time & Flow & Result & Change)].
  destruct (comparison_model _ _ _ _ _ _ _ _ _ _ _ _ Model Size Same Change)
    as [Put (V & Checked & Value)].
  assert (Updated : NativeKernelLinearMembers.moved a (completed L ix c v) Q).
  { destruct Move as [cl ->],Next as [other ->],Put as [final ->].
    unfold NativeUnrTablePathConvertEqual.completed_heap,NativeUnrTablePathConverted.operand_store.
    apply NativeKernelLinearMembers.moved_step.
    exists other. rewrite NativeCxxHeapLogic.update_update.
    now rewrite !NativeUnrTableTree.update_cons_ne by lia. }
  exact (release_completed i init es z dest choices own a M N n k K ds limits G r St f fw fs c ix v U operand
    prefix Q j answer V call End Low Fresh Old Base Take Updated Checked Value Resume Result).
Qed.

Lemma subtraction_rejected : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest source choices own M clock a p q d first K payment msg,
  let ret := comparison_return a p q clock in
  let F := NativeUnrTableSubtractText.result_stack clock first K in
  let L := NativeUnrTableScaleText.factor_memory clock 0 M in
  let r := match serve (actual i) payment 0 [Text (String.length msg)] with
           | Some err => Thrown err
           | None => Normal (NativeUnrTableSubtractResult.diagnostic_value msg)
           end in
  msg <> "" -> calling (snd z) = Some dest ->
  read_result source i init es z choices own ret F (State L d) r ->
  read_result source i init es z choices own first K (State M (S (S d))) (Normal
    (NativeUnrTableRegistrationBound.rejected (NativeKernelSubtractDiagnostic.malformed msg))).
Proof.
  intros * Ready Ow Fit Earlier. intros * Nonempty End Reply.
  unfold r in Reply.
  destruct (serve (actual i) payment 0 [Text (String.length msg)]) as [ex|] eqn:Declined.
  { exfalso. refine (no_thrown_result i init es z Ready Ow Fit Earlier choices own ret F (State L d) ex _
      End (serve_kind _ _ _ _ _ Declined) _). exact (read_forget _ _ _ _ _ _ _ _ _ _ _ Reply). }
  destruct Reply as (before & Cost & Fail).
  pose proof (NativeUnrTablePathBeforeText.before_error (actual i) M clock a p q 0 d msg
    first K Nonempty) as Reject.
  pose proof (advance_result_at before i init es z choices own ret F L d _ first K _
    _ _ _ End Fail Reject) as Closed.
  unfold NativeUnrTableBuildConstrain.constraint_failure in Closed.
  destruct (serve (actual i) (S d) 0 [Text (String.length msg)]) as [ex|] eqn:Reason.
  + exfalso. refine (no_thrown_result i init es z Ready Ow Fit Earlier choices own first K
      _ ex _ End (serve_kind _ _ _ _ _ Reason) _).
    exact (read_forget _ _ _ _ _ _ _ _ _ _ _ Closed).
  + exact (read_join _ _ _ _ _ _ _ _ _ _ _ _ Cost Closed).
Qed.

Lemma constant_rejected : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest source choices own M clock a p q d first K payment,
  let msg := NativeUnrTableSubtractText.constant_message in
  let ret := comparison_return a p q clock in
  let F := NativeUnrTableSubtractText.result_stack clock first K in
  let L := NativeUnrTableScaleText.factor_memory clock 0 M in
  let r := match serve (actual i) payment 0 [Text (String.length msg)] with
           | Some err => Thrown err
           | None => Normal (NativeUnrTableSubtractResult.diagnostic_value msg)
           end in
  calling (snd z) = Some dest ->
  read_result source i init es z choices own ret F (State L d) r ->
  read_result source i init es z choices own first K (State M (S (S d))) (Normal comparison_error).
Proof.
  intros * Ready Ow Fit Earlier. intros * End Reply.
  exact (subtraction_rejected i init es z Ready Ow Fit Earlier dest source choices own M clock a p q d first K
    payment msg ltac:(discriminate) End Reply).
Qed.

Definition difference_response i init es z choices own a M clock first K start copy n ps x y :=
  let d := NativeUnrTableSubtractText.final_clock (actual i) n x y in
  let L := NativeUnrTableScaleText.factor_memory clock 0 M in
  exists pre, through_calls i init start pre (writes_terms copy) /\
    if NativeCxxInteger.in_kind (KI 128) (x-y) then
      exists R, constraint_response True pre i init es z a (S (S d)) (difference_state d ps (x-y) L)
        ps (x-y+0) choices own comparison_end (difference_stack d clock first K) L R
    else read_result pre i init es z choices own first K (State M (S (S d))) (Normal comparison_error).

Lemma difference_fits : forall rs ix v, occupied rs -> rows_fit rs -> fits_index ix ->
  fits_wide (entry_coefficient ix rs - v) -> rows_fit (difference_rows rs ix v).
Proof.
  intros * Sorted Fits Size Wide.
  exact (proj2 (stored_coefficient _ _ _ Sorted Fits Size Wide)).
Qed.

Lemma difference_subtract : forall rs ix v, occupied rs -> (v <> 0)%Z ->
  (entry_coefficient ix rs - v <> 0)%Z ->
  difference_rows rs ix v = NativeKernelLinear.subtract_rows [(ix,v)] rs.
Proof.
  intros rs ix v. unfold difference_rows,NativeKernelLinear.subtract_rows. cbn [fold_left fst snd].
  induction rs as [|[key amount] rs IH]; intros Ordered Nonzero Kept.
  - cbn [NativeKernelLinear.subtract_row NativeKernelCertificate.row_set NativeArithmeticCertificate.coeff_at].
    rewrite (proj2 (Z.eqb_neq _ _) Nonzero),Z.sub_0_l. reflexivity.
  - pose proof (NativeKernelCertificate.sorted_after _ _ _ Ordered) as After.
    apply Sorted.StronglySorted_inv in Ordered as [Tail _].
    cbn [NativeKernelLinear.subtract_row NativeKernelCertificate.row_set NativeArithmeticCertificate.coeff_at].
    cbn [NativeArithmeticCertificate.coeff_at] in Kept.
    destruct (Nat.ltb_spec key ix) as [Smaller|GE].
    + rewrite (proj2 (Nat.eqb_neq key ix) ltac:(lia)) in Kept |- *. now rewrite IH.
    + destruct (Nat.eqb_spec key ix) as [->|Other].
      * now rewrite (proj2 (Z.eqb_neq _ _) Kept).
      * assert (Absent : ~ In ix (map fst rs)).
        { intro Inside. apply in_map_iff in Inside as ([u z0] & Eq & Inside).
          cbn [fst] in Eq. specialize (After u z0 Inside). lia. }
        rewrite (NativeKernelCertificate.coeff_at_absent _ _ Absent),Z.sub_0_l,
          (proj2 (Z.eqb_neq _ _) Nonzero). reflexivity.
Qed.

Lemma charge_difference : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall choices own a M clock p q first K start copy n rs ix v x y g H cs,
  let ps := difference_rows rs ix v in
  let stop := S (S (S (access_clock n ix rs))) in
  let d := NativeUnrTableSubtractText.final_clock (actual i) stop x y in
  let L := NativeUnrTableScaleText.factor_memory clock 0 M in
  let ret := comparison_return a p q clock in
  let F := NativeUnrTableSubtractText.result_stack clock first K in
  a < clock -> clock < n -> lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) ->
  occupied rs -> rows_fit rs -> fits_index ix -> fits_wide (entry_coefficient ix rs - v) ->
  difference_result i init es z choices own start copy L n rs ix v x y ret F ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  difference_response i init es z choices own a M clock first K start copy stop ps x y.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros choices own a M clock p q first K start copy n rs ix v x y g H cs ps stop d L ret F.
  intros Low Time Builder Sorted Fits Size Wide Receipt.
  unfold difference_result in Receipt. cbv zeta in Receipt.
  destruct Receipt as (Paid & pre & Path & Sent & Handed).
  change (result_at pre i init es z choices own ret F (State L d)
    (NativeUnrTableSubtractText.final_result (actual i) stop ps x y)) in Sent.
  unfold difference_response. unfold NativeUnrTableSubtractText.final_result in Sent.
  destruct (NativeCxxInteger.in_kind (KI 128) (x-y)) eqn:OK.
  2: { right. exists pre. split;[exact Path|].
       refine (constant_rejected _ _ _ _ Ready Ow Fit Earlier _ pre choices own M clock a p q d first K
         (S (S (S stop))) End _).
       exists pre. exact (conj (fun _ _ _ _ before => before) Sent). }
  assert (Later : clock < d).
  { unfold d,NativeUnrTableSubtractText.final_clock. rewrite OK.
    unfold stop,access_clock. destruct (NativeKernelCertificate.row_found ix rs);lia. }
  pose proof (difference_fits rs ix v Sorted Fits Size Wide) as All. change (rows_fit ps) in All.
  pose proof (NativeKernelCertificate.row_set_at ix (entry_coefficient ix rs-v) rs Sorted) as Present.
  change (nth_error ps (NativeKernelCertificate.rows_before ix rs) =
    Some (ix, (entry_coefficient ix rs - v)%Z)) in Present.
  specialize (Handed eq_refl). change (carried_at i init pre ps) in Handed.
  destruct ps as [|[key val] more];[destruct (NativeKernelCertificate.rows_before ix rs);discriminate|].
  destruct (constrain_difference _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End
    pre choices own M clock a p q 0 d key val more (x-y)%Z first K g H cs Low Later ltac:(unfold fits_wide;lia)
    Builder All (proj1 (NativeKernelLinear.wide_in_kind _) OK) Sent Handed) as [Done|Response];[now left|].
  right. exists pre. exact (conj Path Response).
Qed.

Lemma finish_comparison : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall choices own a n K R c ix v ds limits G r U operand,
  fits_index ix -> delivered_operand i init es c v ->
  comparison_reached i init es z choices own a n K R c ix v ds limits G r U operand ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  first_subtraction i init es z choices own a n K R c ix v ds limits G r U operand.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Size Delivery Start.
  destruct (proj2 Start) as
    (R' & clock & call & pre & rs & y & Move & Model & Back & At & Value & Same & Rows & Wide & Paid & source & Since & Donor & Scan).
  assert (Empty : rs = []).
  { destruct Delivery as (x & Enc & _).
    rewrite Enc in Value. destruct rs as [|[key val] rest];[reflexivity|discriminate]. }
  subst rs.
  set (M := completed R' ix c v) in *.
  set (lhs := [(ix,1%Z)]) in *.
  set (p := at_cell (S c)) in *. set (q := payload c) in *.
  set (ret := comparison_return a p q clock) in *.
  set (first := first_comparison a p q) in *.
  set (F := NativeUnrTableSubtractText.result_stack clock first (Caller call :: K)) in *.
  set (L := NativeUnrTableScaleText.factor_memory clock 0 M) in *.
  set (copy := copy_clock (S clock) lhs 0) in *.
  set (T := subtotal copy L 0 lhs 0) in *.
  assert (Older : S c < clock).
  { destruct At as (entry & suffix & site & h & _ & _ & _ & _ & Seen).
    exact (running_below _ _ _ _ _ _ _ _ Seen (S c) _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
  assert (New : copy > c).
  { unfold copy,NativeUnrTableSubtractText.copied_clock. destruct (owns_storage (enc_expression lhs 0));lia. }
  assert (Read : lookup c T = Some (Cell 0 (NativeUnrTablePathConverted.operand_box true v))).
  { unfold T,NativeUnrTableSubtractResult.working,L,NativeUnrTableScaleText.factor_memory,M,
      NativeUnrTablePathConvertEqual.completed_heap,NativeUnrTablePathConverted.operand_store.
    do 3 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct (delivered_range i init es z Ready Ow Fit Earlier Prior rho held mem op J End
    choices own c v source (NativeUnrTableSubtractText.sub_body copy p q) (subtraction_return copy p q)
    (Automatic copy :: Caller ret :: F) T (S copy) copy lhs Delivery Read Scan)
    as [Done|Scanned];[now left|].
  pose proof Scanned as (later & loaded & Flow & Seen & _).
  assert (Low : NativeCxxLogic.below (S copy) T).
  { destruct Seen as (entry & suffix & site & h & _ & _ & _ & _ & AtScan).
    exact (running_below _ _ _ _ _ _ _ _ AtScan). }
  assert (Const : fetch T (NativeUnrTableSubtractText.constant_field q) = Some (V_wide y)).
  { rewrite Value in Read. unfold fetch. cbn [root NativeUnrTableSubtractText.constant_field member q
      NativeUnrTablePathConvertText.payload extend at_cell]. now rewrite Read. }
  set (d := NativeUnrTableSubtractText.final_clock (actual i) (S copy) 0 y).
  enough (After : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
      (read_result source i init es z choices own ret F (State L d)
        (NativeUnrTableSubtractText.final_result (actual i) (S copy) lhs 0 y) /\
       comparison_constraint source i init es z choices own a clock M first (Caller call :: K) ix copy y)).
  { destruct After as [Done|[Penalty Result]];[now left|].
    destruct (NativeUnrTablePathEqualityCall.builder_arranged _ _ _ _ _ _ _ Model) as (g & H & cs & Get).
    assert (Early : a < clock).
    { destruct At as (entry & suffix & site & h & _ & _ & _ & _ & Live).
      exact (running_below _ _ _ _ _ _ _ _ Live _ _ Get). }
    subst v.
    pose proof (comparison_reply i init es z Ready Ow Fit Earlier Prior _ source choices own a clock R' c call K
      ix y End Early Older Donor Result) as Reply.
    destruct (advance_comparison i init es z Ready Ow Fit Earlier Prior rho held mem op J End
      source choices own a clock R' c call K ix y Size Older Reply) as [Done|Advanced];[now left|].
    destruct (return_comparison i init es z Ready Ow Fit Earlier Prior rho held mem op J End
      source choices own a clock R' c call K ix y Size Wide Early Older Donor Advanced)
      as [Done|Finished];[now left|right].
    split;[exact Start|]. exists R',clock,call,pre,y. split;[exact Move|]. split;[exact Model|].
    split;[exact Back|]. split;[exact At|]. split;[reflexivity|]. split;[exact Same|].
    split;[exact Wide|]. split;[exact Paid|]. split.
    { exact (read_join _ _ _ _ _ _ _ _ _ _ _ _ Since Penalty). }
    split.
    { unfold comparison_constraint in Result |- *. destruct (NativeCxxInteger.in_kind (KI 128) (0-y)).
      - destruct Result as (start & R0 & Flow0 & Paid0). exists start,R0.
        exact (conj (through_join _ _ _ _ _ _ Since Flow0) Paid0).
      - exact (read_join _ _ _ _ _ _ _ _ _ _ _ _ Since Result). }
    exists source. split;[exact Since|]. split;[exact Donor|].
    exact (conj Reply (conj Advanced Finished)). }
  unfold comparison_constraint,NativeUnrTableSubtractText.final_result.
  destruct (NativeCxxInteger.in_kind (KI 128) (0-y)) eqn:Ok.
  - destruct (subtraction_sent i init es z Ready Ow Fit Earlier Prior _ choices own L (S copy)
      copy p q lhs 0 y ret F source End Ok Const Wide Scanned) as (origin & Reads & Returned & Carry).
    destruct (NativeUnrTablePathEqualityCall.builder_arranged _ _ _ _ _ _ _ Model) as (g & H & cs & Get).
    assert (Early : a < clock).
    { destruct At as (entry & suffix & site & h & _ & _ & _ & _ & Live).
      exact (running_below _ _ _ _ _ _ _ _ Live _ _ Get). }
    assert (Past : clock < S (S (S (S copy)))).
    { unfold copy,NativeUnrTableSubtractText.copied_clock. destruct (owns_storage (enc_expression lhs 0));lia. }
    destruct (constrain_difference i init es z Ready Ow Fit Earlier Prior rho held mem op J End origin choices
      own M clock a p q 0 (S (S (S (S copy)))) ix 1 [] (0-y) first (Caller call :: K) g H cs
      Early Past ltac:(unfold fits_wide;lia) Get (NativeKernelLinearVariable.evar_rows_fit ix Size)
      (proj1 (NativeKernelLinear.wide_in_kind _) Ok) Returned Carry) as [Done|(R0 & Complete)];[now left|right].
    unfold d,NativeUnrTableSubtractText.final_clock. rewrite Ok. split.
    + exists origin. exact (conj Reads Returned).
    + exists origin,R0. exact (conj Reads Complete).
  - assert (Reply : read_result source i init es z choices own ret F (State L d)
      (NativeUnrTableSubtractText.final_result (actual i) (S copy) lhs 0 y)).
    { refine (read_join _ _ _ _ _ _ _ _ _ _ _ _ Flow _).
      refine (advance_result_at later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (NativeUnrTableSubtractText.final_cost (S copy) 0 y) _ End Seen _).
      exact (NativeUnrTableSubtractText.end_subtract (actual i) L (S copy) copy p q 0 lhs 0 y ret F Low Const Wide). }
    unfold NativeUnrTableSubtractText.final_result in Reply. rewrite Ok in Reply.
    right. split;[exact Reply|].
    exact (constant_rejected _ _ _ _ Ready Ow Fit Earlier _ source choices own M clock a p q d first
      (Caller call :: K) (S (S (S (S copy)))) End Reply).
Qed.

Lemma lift_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall choices own pair n p f c ix v fw fs K R ds limits G r U operand pre clock,
  let N := completed R ix c v in
  a < c -> fits_index ix -> Syntax.int_ty_ok fw fs = true ->
  NativeKernelLinear.builder_at N a ds limits G r U ->
  NativeUnrTablePathConvertEqual.operand_is v operand ->
  calls_before (reads_field (range_field a)) i init a (List.length pre) ->
  fetch N (range_field a) = Some (map_value T_ranges []) ->
  fetch N (at_cell n) = Some (V_index ix) ->
  result_at pre i init es z choices own
    (fun _ => NativeUnrTablePathConvertLift.keep_bounds pair a n p f c fw fs) K
    (State N clock) (Normal (RVal VUnit)) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (List.length pre < List.length es /\ comparison_reached i init es z choices own a n K R c ix v ds limits G r
     (Linear.with_range U ix (Semantics.min_int fw fs,Semantics.max_int fw fs)) operand).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Low Size Width Model Operand Clear Empty Index Reached.
  destruct (lt_dec (List.length pre) (List.length es)) as [Short|Last].
  - pose proof (NativeKernelLinearWrap.admitted_bounds _ _ Width) as LimitsOp.
    destruct (range_return_in_run i init es z Ready Ow Fit Earlier Prior _ pre choices own a pair
      (at_cell n) (Semantics.min_int fw fs) (Semantics.max_int fw fs) (fun _ => equal_tail a n p f c)
      K N clock ix ds limits G r U [] End Short Model Empty Index Size
      ltac:(unfold narrow;lia) ltac:(unfold narrow;lia) Reached)
      as (afterRange & heapRange & timeRange & rangeAnswer & RangeMove & _ & RangeBuilt & RangeReply).
    right. split;[exact Short|].
    refine (compare_in_run i init es z Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Operand _).
    exact (advance_equal i init es z _ choices own a n p f K R c ix v ds limits G r _ operand
      afterRange heapRange timeRange rangeAnswer End Low Size Operand RangeMove RangeBuilt RangeReply).
  - assert (Same : pre = es).
    { destruct Reached as (entry & suffix & _ & _ & Cut & _).
      assert (List.length suffix = 0) by (rewrite Cut,length_app in Last;lia).
      apply length_zero_iff_nil in H. now rewrite Cut,H,app_nil_r. }
    subst pre. left.
    exact (lift_origin _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
       choices own pair n p f c ix fw fs K N clock Clear Empty Index Size Width Reached).
Qed.

Local Abbreviation covered w s fw fs :=
  (NativeUnrTablePathConvertMachine.covers_min w s fw fs && NativeUnrTablePathConvertMachine.covers_max w s fw fs).
Local Abbreviation inspect_machine_code := NativeUnrTablePathConvertMachine.inspect_machine.
Local Abbreviation next_machine := NativeUnrTablePathConvertMachine.machine_next.
Local Abbreviation after_machine := NativeUnrTablePathConvertMachine.machine_store.

From CppL Require NativeUnrTablePathFloorHost NativeUnrTablePathFloor NativeUnrTablePathWrapEntry
  NativeUnrTablePathWrapIndex NativeUnrTablePathWrapPush.

Local Abbreviation wrap_at := NativeUnrTablePathWrapIndex.wrap_start.
Local Abbreviation wrap_cell := NativeUnrTablePathWrapIndex.wrapped_store.
Local Abbreviation wrap_cont := NativeUnrTablePathWrapIndex.wrap_local.
Local Abbreviation wrap_exit := NativeUnrTablePathFloor.limits_leave.
Local Abbreviation wrap_here := NativeUnrTablePathWrapEntry.rejoin.
Local Abbreviation two_locals := NativeUnrTablePathFloorHost.limit_store.
Local Abbreviation two_frames := NativeUnrTablePathFloorHost.limit_stack.

Definition wrap_position i init es z choices own a n p f d put lo hi cont K M c ds limits G r U start :=
  let j := S c in let ix := List.length (Linear.svars U) in
  let R := wrap_cell M j ix in
  result_at start i init es z choices own (fun _ => wrap_at a n p f d put lo hi cont) K
    (State M c) (Normal (RVal VUnit)) /\
  ((~fits_index ix /\ exists fail,
      fail (NativeUnrTablePathRepeat.malformed_reply full_message) = cont (CReturn
        (RVal (VExp RUnit (RClass C_CoreError) false (NativeKernelSubtractDiagnostic.malformed full_message)))) /\
      read_result start i init es z choices own fail K
        (State M (NativeUnrTablePathRepeat.diagnostic_clock (actual i) j full_message))
        (NativeUnrTablePathRepeat.diagnostic_result (actual i) j full_message)) \/
   (fits_index ix /\ NativeKernelLinear.builder_at R a ds limits G r U /\
    read_result start i init es z choices own (fun _ => wrap_cont a n p f d put lo hi cont j)
      (Automatic j :: K) (State R (S j)) (Normal (RVal VUnit)))).

Lemma wrap_index_in_run : forall i init es z choices own a n p f d put lo hi cont K M c ds limits G r U start dest,
  calling (snd z) = Some dest -> NativeKernelLinear.builder_at M a ds limits G r U ->
  result_at start i init es z choices own (fun _ => wrap_at a n p f d put lo hi cont) K
    (State M c) (Normal (RVal VUnit)) ->
  wrap_position i init es z choices own a n p f d put lo hi cont K M c ds limits G r U start.
Proof.
  intros * End Built At. split;[exact At|].
  destruct (variables_in_builder _ _ _ _ _ _ _ Built) as (xs & Vars & _ & Size & Short).
  destruct (NativeUnrTablePathWrapIndex.index_case (actual i) a n p f d put lo hi cont K M c xs Vars Short)
    as (fail & Bad & Prep).
  rewrite Size in Prep. unfold NativeUnrTablePathWrapIndex.too_large in Prep.
  destruct (2^32 - 1 <? Z.of_nat (List.length (Linear.svars U)))%Z eqn:Full.
  - left. split;[apply Z.ltb_lt in Full;unfold fits_index;lia|].
    exists fail. split;[exact Bad|].
    refine (advance_result_at start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (NativeUnrTablePathRepeat.diagnostic_cost (S c) full_message) _ End At _).
    exact (passage_join _ _ _ _ _ _ Prep
      (NativeUnrTablePathRepeat.report_passage (actual i) full_message M (S c) K fail)).
  - right. split;[apply Z.ltb_ge in Full;unfold fits_index;lia|]. split.
    + destruct At as (entry & suffix & site & h & _ & _ & _ & _ & Seen).
      destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ Built) as [cl Get].
      apply NativeUnrTableBuildPrefix.builder_above;[exact Built|].
      exact (Nat.lt_trans _ _ _ (running_below _ _ _ _ _ _ _ _ Seen _ _ Get) (Nat.lt_succ_diag_r _)).
    + refine (advance_result_at start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ End At _). exact Prep.
Qed.

Definition wrap_route i init a n p f d tail K M clock w s fw fs pre
    (finish : bool -> nat -> nat -> (control -> command) -> list NativeUnrMachine.frame ->
       NativeCxxLogic.heap -> nat -> list event -> Prop) :=
  match fw with
  | 0 => finish false 0 0 (wrap_here a n p f d tail) K M clock pre
  | S _ =>
      covered w s fw fs = false ->
      exists lo hi after,
        clock < lo /\ lo < hi /\ only_reads i init pre after /\
        finish true lo hi (wrap_exit n) (two_frames lo hi K) (two_locals w s fw fs M lo hi) (S hi) after
  end.

Definition wrap_reached i init es z choices own a n p f d tail K M clock w s fw fs ds limits G r U pre :=
  wrap_route i init a n p f d tail K M clock w s fw fs pre
    (fun put lo hi cont J R c start =>
       wrap_position i init es z choices own a n p f d put lo hi cont J R c ds limits G r U start).

Lemma machine_wrap_in_run : forall i init es z choices own a n p f d body tail K M clock w s fw fs ds limits G r U pre dest,
  calling (snd z) = Some dest ->
  kernel_function 448 =
    Some (conversion_method type_of_call (NativeUnrTablePathConvertText.inspect_source
      (NativeUnrTablePathConverted.inspect_operand (NativeUnrTablePathConvertTarget.inspect_target
        (inspect_machine_code body tail))))) ->
  NativeKernelLinear.builder_at M a ds limits G r U ->
  fetch M (NativeUnrTablePathConvertTarget.target_place p) = Some (type_value w s) ->
  fetch M (at_cell (S f)) = Some (type_value fw fs) ->
  NativeKernelLinear.machine_width w -> Syntax.int_ty_ok fw fs = true ->
  result_at pre i init es z choices own (fun _ => next_machine a n p f d body tail w s fw fs)
    K (State M clock) (Normal (RVal VUnit)) ->
  wrap_reached i init es z choices own a n p f d tail K M clock w s fw fs ds limits G r U pre.
Proof.
  intros * End Site Model Target From Width Source Run.
  destruct fw as [|fw].
  - destruct (NativeUnrTablePathWrapPush.pushed_site _ _ Site) as (first & second & -> & _).
    exact (wrap_index_in_run i init es z choices own a n p f d false 0 0 (wrap_here a n p f d tail)
      K M clock ds limits G r U pre _ End Model Run).
  - intros Outside. unfold NativeUnrTablePathConvertMachine.machine_next in Run. rewrite Outside in Run.
    pose proof (NativeUnrTablePathFloor.floor_site _ _ Site) as Shape. subst tail.
    destruct Run as ([data point] & post & out & h & Cut & Beg & Tail & Here & At).
    cbn [snd] in Here. subst point.
    destruct (NativeUnrTablePathFloorHost.both_limits i (turn (actual i)) choices own h K M a n p f d clock
      w s (S fw) fs ds limits G r U Target From Width
      (NativeKernelLinearConstraints.type_machine _ _ Source (Nat.neq_succ_0 _)) Model At)
      as (events & tau & lo & hi & saved & Later & Last & _ & Seen & _ & _ & -> & path & Walk).
    destruct (client_prefix _ _ _ Walk data out post z dest Tail End)
      as (final & suffix & Parts & Steps & Rest).
    exists lo,hi,(pre ++ path). split;[exact Later|]. split;[exact Last|].
    split;[exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ out eq_refl) Walk)|].
    refine (wrap_index_in_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End _ _).
    + destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ Model) as [cl Get].
      pose proof (running_below _ _ _ _ _ _ _ _ At _ _ Get) as Old.
      apply NativeUnrTableBuildPrefix.builder_above;[|lia].
      apply NativeUnrTableBuildPrefix.builder_above;[exact Model|lia].
    + eexists _,suffix,out,saved. split;[now rewrite Cut,Parts,app_assoc|].
      split;[exact (routed_join _ _ _ _ _ Beg Steps)|]. exact (conj Rest (conj eq_refl Seen)).
Qed.

From CppL Require NativeUnrTableFactory NativeUnrTablePathWrapStore NativeUnrTablePathWrapText
  NativeUnrTableSubtractResult NativeUnrTableDepth.

Module WrapText := NativeUnrTablePathWrapText.
Module WrapTerm := NativeUnrTablePathWrapTerm.
Local Abbreviation work_at := NativeUnrTableSubtractResult.working.

Definition wrap_entry start i init es z choices own K N b y :=
  exists take, read_result start i init es z choices own (fun _ => Begin (enc_expression [] y) take)
    K (State N b) (Normal (RVal VUnit)).

Definition wrap_difference i init es z choices own a J L clock call start d index b ix v y :=
  let p := at_cell (S d) in let q := at_cell b in
  let ret := comparison_return a p q clock in
  let F := NativeUnrTableSubtractText.result_stack clock (first_comparison a p q) (Caller call :: J) in
  let copy := S (S clock) in let R := NativeUnrTableScaleText.factor_memory clock 0 L in
  difference_result i init es z choices own start copy R (S copy) [(index,1%Z)] ix v 0 y ret F.

Definition wrap_response i init es z choices own a J L clock call start d index b ix v y :=
  let copy := S (S clock) in let rs := [(index,1%Z)] in
  let p := at_cell (S d) in let q := at_cell b in
  let stop := S (S (S (access_clock (S copy) ix rs))) in
  difference_response i init es z choices own a L clock (first_comparison a p q) (Caller call :: J)
    start copy stop (difference_rows rs ix v) 0 y.

Lemma wrap_coefficient : forall index ix w,
  let v := WrapText.negative_modulus w in
  NativeKernelLinear.machine_width w ->
  fits_wide (entry_coefficient ix [(index,1%Z)] - v) /\
  (entry_coefficient ix [(index,1%Z)] - v <> 0)%Z.
Proof.
  intros * Width. pose proof (NativeKernelLinear.machine_powers _ Width) as Bound.
  unfold fits_wide,v,WrapText.negative_modulus. cbn [NativeArithmeticCertificate.coeff_at].
  destruct (Nat.eqb index ix);lia.
Qed.

Lemma singleton_scan : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op F, calling (snd z) = Some (at_host i rho held mem op F) ->
  forall choices own a J L clock call start addr gen key u x b tag ix v y origin first,
  let p := at_cell addr in let q := at_cell b in
  let ret := comparison_return a p q clock in
  let K := NativeUnrTableSubtractText.result_stack clock first (Caller call :: J) in
  let copy := S (S clock) in let R := NativeUnrTableScaleText.factor_memory clock 0 L in
  b < clock -> rows_fit [(key,u)] -> fits_index ix -> fits_wide v -> fits_wide y ->
  fits_wide (entry_coefficient ix [(key,u)] - v) -> (entry_coefficient ix [(key,u)] - v <> 0)%Z ->
  copied_source i init es start clock b tag [(ix,v)] y ->
  lookup b L = Some (Cell tag (enc_expression [(ix,v)] y)) -> only_reads i init start origin ->
  ordered_scan first i init es z choices own a J L clock call origin addr gen [(key,u)] x q [(ix,v)] ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  difference_result i init es z choices own start copy R (S copy) [(key,u)] ix v x y ret K.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros choices own a J L clock call start addr gen key u x b tag ix v y origin first p q ret K copy R
    Before Fits Size Wide Y Range Different Given Old Flow Scan.
  destruct Scan as (_ & source & Next & Previous & Scanned).
  destruct Scanned as (pre & entry & Local & At & Beg & Stored).
  refine (single_difference _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op F End start clock choices own copy R
    [(key,u)] x (S copy) p b tag ix v y ret K ltac:(unfold copy;lia) ltac:(unfold copy;lia)
    ltac:(repeat constructor) Fits Size Wide Range Different Y Given _ _).
  - unfold R,NativeUnrTableScaleText.factor_memory. now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
  - exists pre,entry. split;[exact (through_join _ _ _ _ _ _ Flow (through_join _ _ _ _ _ _ Next Local))|].
    exact (conj At (conj Beg Stored)).
Qed.

Lemma wrap_difference_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op F, calling (snd z) = Some (at_host i rho held mem op F) ->
  forall choices own a J L clock call start d index b ix w y gen origin,
  let v := WrapText.negative_modulus w in let p := at_cell (S d) in let q := at_cell b in
  let ret := comparison_return a p q clock in
  let K := NativeUnrTableSubtractText.result_stack clock (first_comparison a p q) (Caller call :: J) in
  let copy := S (S clock) in let R := NativeUnrTableScaleText.factor_memory clock 0 L in
  fits_index index -> fits_wide y -> fits_index ix -> NativeKernelLinear.machine_width w -> b < clock ->
  copied_source i init es start clock b gen [(ix,v)] y ->
  lookup b L = Some (Cell gen (enc_expression [(ix,v)] y)) -> only_reads i init start origin ->
  comparison_scan i init es z choices own a J L clock call origin (S d) 1 [(index,1%Z)] 0 q [(ix,v)] ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  wrap_difference i init es z choices own a J L clock call start d index b ix v y.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros choices own a J L clock call start d index b ix w y gen origin v p q ret K copy R
    Index Y Size Width Before Given Old Flow Scan.
  pose proof (wrap_coefficient index ix w Width) as Range.
  refine (singleton_scan _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op F End
    choices own a J L clock call start (S d) 1 index 1 0 b gen ix v y origin (first_comparison a p q)
    Before _ Size (WrapText.negative_modulus_fits _ Width) Y (proj1 Range) (proj2 Range) Given Old Flow Scan).
  split;[split;[exact Index|change (fits_wide 1);unfold fits_wide;lia]|exact I].
Qed.

Definition difference_settled i init es z choices own a M clock first K start copy ps x y :=
  exists g H cs Q n answer pre,
    lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) /\
    clock < n /\ through_calls i init start pre (writes_terms copy) /\
    result_at pre i init es z choices own first K (State Q n) (Normal answer) /\
    NativeUnrTableBuildConstrain.constraint_recorded a M g H cs
      (NativeUnrTableFinishInvocation.kept_pairs ps) (x-y+0)%Z Q (Normal answer).

Lemma settle_difference : forall i init es z dest choices own a M clock first K start copy stop ps x y g H cs,
  calling (snd z) = Some dest -> a < clock -> clock < stop ->
  lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) ->
  difference_response i init es z choices own a M clock first K start copy stop ps x y ->
  difference_settled i init es z choices own a M clock first K start copy ps x y.
Proof.
  intros * End Early Later CellAt Paid.
  set (d := NativeUnrTableSubtractText.final_clock (actual i) stop x y).
  assert (Time : clock < d).
  { unfold d,NativeUnrTableSubtractText.final_clock.
    destruct (NativeCxxInteger.in_kind _ _);[lia|].
    unfold NativeUnrTablePathRepeat.diagnostic_clock. destruct (serve _ _ _ _);lia. }
  destruct Paid as (origin & Flow & Recorded).
  destruct (NativeCxxInteger.in_kind (KI 128) (x-y)) eqn:OK.
  2: { destruct Recorded as (last & Local & Error).
       exists g,H,cs,M,(S (S d)),comparison_error,last.
       split;[exact CellAt|]. split;[lia|]. split;[|split;[exact Error|right;now split]].
       refine (through_join _ _ _ _ _ _ Flow _).
       intros allow Read _ base Before. exact (Local allow Read (fun _ _ _ Bad => False_rect _ Bad) base Before). }
  destruct Recorded as (D & g0 & H0 & cs0 & N & f & v & pre & state & tail & site & h &
    Get & Next & Cut & Beg & Rest & Where & At & Tick & Accepted & _).
  change (S (S d) <= f) in Tick.
  assert (Seen : result_at pre i init es z choices own comparison_end (difference_stack d clock first K)
      (State N f) (Normal v)).
  { exists state,tail,site,h. exact (conj Cut (conj Beg (conj Rest (conj Where At)))). }
  assert (Stored : lookup a M = Some (Cell g0 (NativeUnrTableRegistrationBound.around H0 cs0))).
  { unfold NativeUnrTableBuildText.held_sub,NativeUnrTableScaleText.factor_memory in Get.
    fold d in Get. now rewrite !NativeCxxHeapLogic.lookup_cons_ne in Get by lia. }
  destruct (NativeUnrTablePathBeforeText.before_depart (actual i) M clock d 0 ps (x-y) first K f (Normal v)
    a g0 H0 cs0 _ _ N Early Time Accepted) as (Q & Kept & Exited).
  pose proof (NativeUnrTableSubtractReference.recording_cost _ _ _ _
    (NativeUnrTableSubtractReference.recorded_client _ _ _ _ Exited)) as Leave.
  destruct (advance_result_at pre i init es z choices own comparison_end _ N f (Normal v)
    first K (State Q f) (Normal v) [] dest End Seen Leave) as (last & Local & Resumed).
  exists g0,H0,cs0,Q,f,v,last. split;[exact Stored|]. split;[lia|]. split;[|exact (conj Resumed Kept)].
  refine (through_join _ _ _ _ _ _ Flow _).
  intros allow Read _ base Before.
  exact (through_join _ _ _ _ _ _ Next Local allow Read (fun _ _ _ Bad => False_rect _ Bad) base Before).
Qed.


Lemma donor_after_write : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest start c b g xs x pre stamp a tag ps y copy post choices own cmd K M d,
  calling (snd z) = Some dest ->
  copied_source i init es start c b g xs x ->
  copied_source i init es pre stamp a tag ps y ->
  c < stamp -> stamp < d -> a <> copy ->
  through_calls i init start post (writes_terms copy) ->
  lookup a M = Some (Cell tag (enc_expression ps y)) ->
  result_at post i init es z choices own (fun _ => cmd) K (State M d) (Normal (RVal VUnit)) ->
  (forall h, at_table (at_host i choices own h cmd K) = false) ->
  copied_source i init es post d a tag ps y.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Initial Middle Early Later Apart Flow New Enter Idle.
  destruct Initial as (r & site & tau & who & h & first & F & N & Len & Start & One & Old & Held).
  destruct Middle as (s & nextSite & pi & owner & live & second & G & L & Short & Mid & Two & Here & Saved).
  assert (Order : List.length start <= List.length pre).
  { set (u := (r,(A.outside false site (at_host i tau who h first F),0))) in *.
    set (v := (s,(A.outside false nextSite (at_host i pi owner live second G),0))) in *.
    assert (T1 : NativeUnrTableRouting.clock u = c).
    { change (next (client h) + 0 = c). rewrite <- (NativeUnrBufferHost.view_next who h).
      change (next (src who h) + 0 = c). rewrite (running_view _ _ _ _ _ _ _ One). cbn [next];lia. }
    assert (T2 : NativeUnrTableRouting.clock v = stamp).
    { change (next (client live) + 0 = stamp). rewrite <- (NativeUnrBufferHost.view_next owner live).
      change (next (src owner live) + 0 = stamp). rewrite (running_view _ _ _ _ _ _ _ Two). cbn [next];lia. }
    destruct (NativeUnrTableLastCache.routed_order _ _ _ _ _ Start Mid)
      as [Eq|[(e & pos & fs & Step & Tail & Cut)|(e & pos & fs & Step & Tail & Cut)]].
    - rewrite Eq,T2 in T1. lia.
    - rewrite Cut,length_app. lia.
    - assert (Back : runs v (e::fs) u) by (econstructor;eassumption).
      pose proof (NativeUnrTableLastCache.routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _
        Back pre Mid ltac:(rewrite Cut,length_app in Len;lia)) as Rev.
      change (NativeUnrTableRouting.clock v <= NativeUnrTableRouting.clock u) in Rev. lia. }
  destruct Enter as ([t pt] & tail & out & state & Cut & Beg & Rest & Written & At).
  cbn [snd] in Written. subst pt.
  assert (Length : List.length post < List.length es).
  { destruct tail;[|rewrite Cut,length_app;cbn [List.length];lia].
    assert (Reached : (t,(A.outside false out (at_host i choices own state cmd K),0)) = z) by now inversion Rest.
    rewrite <- Reached in End.
    set (client0 := at_host i choices own state cmd K).
    change ((if at_table client0 then Some client0 else None) = Some dest) in End.
    unfold client0 in End. rewrite Idle in End. discriminate. }
  exists t,out,choices,own,state,cmd,K,M. split;[exact Length|]. split;[exact Beg|].
  split;[exact At|]. split;[exact New|].
  refine (terms_apart i init (List.length es) Ready Ow Fit Earlier Prior pre s nextSite pi owner live second G L stamp
    post t out choices own state cmd K M d a tag ps y Mid Beg Two At (Nat.lt_le_incl _ _ Short)
    (Nat.lt_le_incl _ _ Length) Later _ Here New Saved).
  intros allow Read Exception base Previous.
  refine (proj2 (subscript_effects _ _ _ _ _ Flow) a Apart allow Read Exception base _).
  intros prefix point tick owns memory0 stack id args k Run Shorter Active Asked.
  exact (Previous _ _ _ _ _ _ _ _ _ Run (Nat.lt_le_trans _ _ _ Shorter Order) Active Asked).
Qed.


Definition wrap_changes a M index ix v y Q answer :=
  (answer = comparison_error /\ Q = M) \/
  exists g H cs,
    let ps := difference_rows [(index,1%Z)] ix v in
    let rs := difference_rows [(ix,v)] index 1 in
    let more := cs ++ [NativeUnrTableFinishText.constraint_value
      (NativeUnrTableFinishInvocation.kept_pairs ps) (0-y+0)%Z] in
    let N := update a (Cell (S g) (NativeUnrTableRegistrationBound.around H more)) M in
    lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) /\
    fits_wide (0-y+0) /\ fits_size (S (List.length cs)) /\
    NativeUnrTableBuildConstrain.constraint_recorded a N (S g) H more
      (NativeUnrTableFinishInvocation.kept_pairs rs) (y-0+0)%Z Q (Normal answer).

Lemma reverse_coefficient : forall index ix w,
  let v := WrapText.negative_modulus w in
  NativeKernelLinear.machine_width w ->
  fits_wide (entry_coefficient index [(ix,v)] - 1) /\
  (entry_coefficient index [(ix,v)] - 1 <> 0)%Z.
Proof.
  intros * Width. pose proof (NativeKernelLinear.machine_powers _ Width) as Bound.
  unfold fits_wide,v,WrapText.negative_modulus. cbn [NativeArithmeticCertificate.coeff_at].
  destruct (Nat.eqb ix index);lia.
Qed.

Lemma wrapped_model : forall M a ds limits G r U index ix w operand y Q answer,
  let v := WrapText.negative_modulus w in
  NativeKernelLinear.builder_at M a ds limits G r U ->
  fits_index index -> fits_index ix -> NativeKernelLinear.machine_width w ->
  expr_same [] y operand -> wrap_changes a M index ix v y Q answer ->
  NativeKernelLinearMembers.moved a M Q /\
  exists V, NativeKernelLinear.builder_at Q a ds limits G r V /\
    equality_value U index (Linear.eplus operand ix v) V answer.
Proof.
  intros * Model Index Size Width Same Change.
  pose proof (NativeKernelLinearTranslation.same_equiv _ _ _ (NativeKernelLinearVariable.evar_same index)) as Left.
  pose proof (NativeKernelLinearSteps.same_plus [] y operand ix v Same I) as Added.
  pose proof (NativeKernelLinearTranslation.same_equiv _ _ _ Added) as Right.
  pose proof (wrap_coefficient index ix w Width) as Fwd.
  pose proof (reverse_coefficient index ix w Width) as Back.
  assert (Nonzero : (v <> 0)%Z).
  { unfold v,WrapText.negative_modulus. pose proof (NativeKernelLinear.machine_powers _ Width). lia. }
  assert (Ordered1 : occupied [(index,1%Z)]) by repeat constructor.
  assert (Ordered2 : occupied [(ix,v)]) by repeat constructor.
  assert (Rows : rows_fit [(ix,v)])
    by (split;[split;[exact Size|exact (WrapText.negative_modulus_fits _ Width)]|exact I]).
  refine (comparison_model_with M a ds limits G r U index (Linear.eplus operand ix v) y Q answer
    (difference_rows [(index,1%Z)] ix v) (difference_rows [(ix,v)] index 1) Model _ _
    (difference_fits _ _ _ Ordered1 (NativeKernelLinearVariable.evar_rows_fit _ Index) Size (proj1 Fwd))
    (difference_fits _ _ _ Ordered2 Rows Index (proj1 Back)) Change).
  - rewrite (difference_subtract _ _ _ Ordered1 Nonzero (proj2 Fwd)).
    exact (NativeKernelLinearConstraints.equiv_subtract _ _ _ _ _ _ Left Right).
  - rewrite (difference_subtract _ index 1 Ordered2 ltac:(lia) (proj2 Back)).
    exact (NativeKernelLinearConstraints.equiv_subtract _ _ _ _ _ _ Right Left).
Qed.

Definition wrap_returned i init es z choices own a J M clock call start index ix v y :=
  exists prefix Q j answer,
    clock < j /\ terms_only i init start prefix /\
    result_at prefix i init es z choices own call J (State Q j) (Normal answer) /\
    wrap_changes a M index ix v y Q answer.

Lemma reverse_difference : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op F, calling (snd z) = Some (at_host i rho held mem op F) ->
  forall choices own a J M clock call start d index b ix w y gen origin g0 H0 cs0,
  let v := WrapText.negative_modulus w in let p := at_cell (S d) in let q := at_cell b in
  let copy := S (S clock) in let rs := [(index,1%Z)] in
  let stop := S (S (S (access_clock (S copy) ix rs))) in
  let ps := difference_rows rs ix v in let K := Caller call :: J in
  fits_index index -> fits_wide y -> fits_index ix -> NativeKernelLinear.machine_width w ->
  a < b -> S d < b -> b < clock ->
  lookup (S d) M = Some (Cell 1 (enc_expression rs 0)) ->
  lookup b M = Some (Cell gen (enc_expression [(ix,v)] y)) ->
  lookup a M = Some (Cell g0 (NativeUnrTableRegistrationBound.around H0 cs0)) ->
  copied_source i init es start clock b gen [(ix,v)] y ->
  comparison_scan i init es z choices own a J M clock call origin (S d) 1 rs 0 q [(ix,v)] ->
  wrap_response i init es z choices own a J M clock call start d index b ix v y ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  wrap_returned i init es z choices own a J M clock call start index ix v y.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros choices own a J M clock call start d index b ix w y gen origin g0 H0 cs0 v p q copy rs stop ps K
    Index Y Size Width Low Older Age OldLeft OldRight Get Given Scan Paid.
  assert (Dead : clock < stop).
  { unfold stop,access_clock,copy. destruct (NativeKernelCertificate.row_found ix rs);lia. }
  destruct (settle_difference i init es z _ choices own a M clock (first_comparison a p q) K start copy stop
    ps 0 y g0 H0 cs0 End ltac:(lia) Dead Get Paid)
    as (g & H & cs & N & f & answer & pre & Stored & Later & Flow & Returned & Recorded).
  destruct Recorded as [(-> & Wide & Count & ->)|[-> ->]].
  2: { destruct (advance_result_at pre i init es z choices own (first_comparison a p q) K M f
         (Normal comparison_error) call J (State M (S f)) (Normal comparison_error) [] _ End Returned
         (NativeUnrTablePathEqualityText.equality_declined (actual i) M f a p q call J _))
         as (last & Local & Back).
       right. exists last,M,(S f),comparison_error. split;[lia|]. split.
       - exact (through_join _ _ _ _ _ _ (proj1 (subscript_effects _ _ _ _ _ Flow)) (reads_terms_only _ _ _ _ Local)).
       - exact (conj Back (or_introl (conj eq_refl eq_refl))). }
  set (more := cs ++ [NativeUnrTableFinishText.constraint_value
    (NativeUnrTableFinishInvocation.kept_pairs ps) (0-y+0)%Z]) in *.
  set (N := update a (Cell (S g) (NativeUnrTableRegistrationBound.around H more)) M) in *.
  assert (New : lookup a N = Some (Cell (S g) (NativeUnrTableRegistrationBound.around H more)))
    by exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Stored).
  assert (Away : S d <> a) by (intros <-;rewrite OldLeft in Stored;discriminate).
  assert (Left : lookup (S d) N = Some (Cell 1 (enc_expression rs 0))).
  { unfold N. now rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. }
  assert (Right : lookup b N = Some (Cell gen (enc_expression [(ix,v)] y))).
  { unfold N. now rewrite NativeCxxHeapLogic.lookup_update_other by lia. }
  set (cmd := NativeUnrTablePathEqualityText.comparison a q p reverse_reply).
  destruct (advance_result_at pre i init es z choices own (first_comparison a p q) K N f _
    (fun _ => cmd) K (State N (S f)) (Normal (RVal VUnit)) [] _ End Returned
    (NativeUnrTablePathEqualityText.equality_reverse (actual i) N f a p q call J _ _ _ New))
    as (post & Read & At).
  assert (Route : through_calls i init start post (writes_terms copy)).
  { refine (through_join _ _ _ _ _ _ Flow _). intros allow Reads _ base Prev.
    exact (Read allow Reads (fun _ _ _ Bad => False_rect _ Bad) base Prev). }
  destruct Scan as (_ & source & Next & Previous & _).
  assert (Source : copied_source i init es post (S f) (S d) 1 rs 0).
  { exact (donor_after_write _ _ _ _ Ready Ow Fit Earlier Prior _ start clock b gen [(ix,v)] y
      source (S clock) (S d) 1 rs 0 copy post choices own cmd K N (S f) End Given Previous
      ltac:(lia) ltac:(lia) ltac:(unfold copy;lia) Route Left At ltac:(intro;reflexivity)). }
  pose proof (enter_comparison _ _ _ _ Ready Ow Fit Earlier Prior _ choices own a J N (S f) call post
    b gen [(ix,v)] y p rs 0 reverse_reply cmd K End At ltac:(apply resting) Right
    (NativeCxxHeapLogic.fetch_cell _ _ _ _ Left) eq_refl) as Second.
  set (lhs := [(ix,v)]). set (fresh := S (S (S f))).
  set (back := S (S (S (access_clock (S fresh) index lhs)))).
  pose proof (reverse_coefficient index ix w Width) as Range.
  assert (FitL : rows_fit lhs)
    by (split;[split;[exact Size|exact (WrapText.negative_modulus_fits _ Width)]|exact I]).
  destruct (singleton_scan _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op F End
    choices own a J N (S f) call post b gen ix v y (S d) 1 index 1 0 post reverse_reply
    ltac:(lia) FitL Index ltac:(unfold fits_wide;lia) ltac:(unfold fits_wide;lia)
    (proj1 Range) (proj2 Range) Source Left (fun _ _ _ _ before => before) Second)
    as [Done|Difference];[now left|].
  destruct (charge_difference _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op F End
    choices own a N (S f) q p reverse_reply K post fresh (S fresh) lhs index 1 y 0 (S g) H more
    ltac:(lia) ltac:(unfold fresh;lia) New ltac:(unfold lhs;repeat constructor)
    FitL Index (proj1 Range) Difference) as [Done|Charged];[now left|].
  assert (Time : S f < back).
  { unfold back,access_clock,fresh. destruct (NativeKernelCertificate.row_found index lhs);lia. }
  destruct (settle_difference i init es z _ choices own a N (S f) reverse_reply K post fresh back
    (difference_rows lhs index 1) y 0 (S g) H more End ltac:(lia) Time New Charged)
    as (g' & H' & cs' & Q & j & ans & last & AtBuilder & Tick & Written & Replied & Kept).
  rewrite New in AtBuilder.
  assert (Values : g' = S g /\ H' = H /\ cs' = more).
  { destruct H,H'. unfold NativeUnrTableRegistrationBound.around in AtBuilder. cbn in AtBuilder.
    injection AtBuilder as <- <- <- <- <- <- <- <- <-. auto. }
  destruct Values as [-> [-> ->]].
  assert (Shape : exists ok value, ans = RVal (VExp RUnit (RClass C_CoreError) ok value)).
  { destruct Kept as [(-> & _)|[-> _]];do 2 eexists;reflexivity. }
  destruct Shape as (ok & value & ->).
  destruct (advance_result_at last i init es z choices own reverse_reply K Q j _ call J (State Q j)
    (Normal (RVal (VExp RUnit (RClass C_CoreError) ok value))) [] _ End Replied
    (NativeUnrTablePathEqualityText.equality_exit (actual i) Q j call J ok value)) as (final & Local & Back).
  right. exists final,Q,j,(RVal (VExp RUnit (RClass C_CoreError) ok value)). split;[lia|]. split.
  - exact (through_join _ _ _ _ _ _ (proj1 (subscript_effects _ _ _ _ _ Route))
      (through_join _ _ _ _ _ _ (proj1 (subscript_effects _ _ _ _ _ Written)) (reads_terms_only _ _ _ _ Local))).
  - split;[exact Back|]. right. exists g,H,cs. exact (conj Stored (conj Wide (conj Count Kept))).
Qed.

Definition wrap_install_waiting i init es z choices own a n p f d put lo hi j cont K N b w y :=
  let c := S (S b) in
  let J := Automatic b :: K in let M := work_at b N 0 [] y in
  (result_at es i init es z choices own (fun _ => WrapText.ask_wrap a n p f d put lo hi j cont b w)
     J (State M c) (Normal (RVal VUnit)) /\
   exists take prefix r out h post,
     let q := at_host i choices own h (Begin (enc_expression [] y) take) K in
     let t := (r,(A.outside false out q,0)) in
     es = prefix ++ post /\ runs (initial i init) prefix t /\ runs t post z /\
     client_at i q (choices,Running (Begin (enc_expression [] y) take) K (State N b)) /\
     detached (fst r) <> Leaf).


Definition wrap_indexed_with (finish : Prop -> Prop -> Prop) start i init es z choices own a n p f d put lo hi j cont K N b ix w y :=
  let v := WrapText.negative_modulus w in let c := S (S b) in
  let k := WrapText.reduced_then a n p f d put lo hi j cont b in
  let J := Automatic b :: K in let M := work_at b N 0 [] y in
  wrap_install_waiting i init es z choices own a n p f d put lo hi j cont K N b w y \/
  (serve (actual i) c 0 [Row (i_key T_terms) (i_value T_terms)] = None /\
   exists prefix t post out h answer tag call,
     let L := work_at b N tag [(ix,v)] y in let ret := k answer in
     let q := at_host i choices own h ret J in
     terms_only i init start prefix /\ es = prefix ++ post /\
     runs (initial i init) prefix t /\ runs t post z /\
     snd t = (A.outside false out q,0) /\ client_at i q (choices,Running ret J (State L (S c))) /\
     stored_terms (fst (fst t)) b [(ix,v)] /\
     WrapText.reduced_return cont call /\
     exists index origin, only_reads i init prefix origin /\
       lookup (S d) L = Some (Cell 1 (enc_expression [(index,1%Z)] 0)) /\
       result_at origin i init es z choices own (fun _ => WrapText.reduced_equality a d b call)
         J (State L (S c)) (Normal (RVal VUnit)) /\
       finish (comparison_scan i init es z choices own a J L (S c) call origin (S d) 1 [(index,1%Z)] 0 (at_cell b) [(ix,v)])
         (wrap_difference i init es z choices own a J L (S c) call prefix d index b ix v y /\
          wrap_response i init es z choices own a J L (S c) call prefix d index b ix v y /\
          wrap_returned i init es z choices own a J L (S c) call prefix index ix v y)).

Definition wrap_indexed := wrap_indexed_with (fun P _ => P).

Lemma wrap_insert_with : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op F, calling (snd z) = Some (at_host i rho held mem op F) ->
  forall start choices own a n p f d put lo hi j cont K N b ix w y fields index g context cs,
  let c := S (S b) in let M := work_at b N 0 [] y in
  let J := Automatic b :: K in let cmd := WrapText.ask_wrap a n p f d put lo hi j cont b w in
  a < b -> j < b -> fetch N (at_cell j) = Some (V_index ix) ->
  fetch N (at_cell a) = Some (VObj C_Builder fields) ->
  S d < b -> lookup (S d) N = Some (Cell 1 (enc_expression [(index,1%Z)] 0)) ->
  lookup a N = Some (Cell g (NativeUnrTableRegistrationBound.around context cs)) ->
  fits_index ix -> NativeKernelLinear.machine_width w ->
  wrap_entry start i init es z choices own K N b y ->
  read_result start i init es z choices own (fun _ => cmd) J (State M c) (Normal (RVal VUnit)) ->
  forall finish : Prop -> Prop -> Prop,
  (forall X Y : Prop, X -> (fits_index index -> fits_wide y ->
     row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/ Y) ->
     row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/ finish X Y) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  wrap_indexed_with finish start i init es z choices own a n p f d put lo hi j cont K N b ix w y.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Low Fresh Key Builder Young Source ShapeAt Size Width
    (take & begin & _ & [before node] & tail & st & live & Split & Reach & Back & Here & View)
    (pre & Reads & Receipt) finish Continue.
  change (node = (A.outside false st (at_host i choices own live (Begin (enc_expression [] y) take) K),0)) in Here.
  subst node.
  change (client_at i (at_host i choices own live (Begin (enc_expression [] y) take) K)
    (choices,Running (Begin (enc_expression [] y) take) K (State N b))) in View.
  pose proof Receipt as ([data pt] & post & site & h & Cut & Start & Rem & Place & At).
  set (request := at_host i choices own h cmd J).
  change (pt = (A.outside false site request,0)) in Place. subst pt.
  change (client_at i request (choices,Running cmd J (State M c))) in At.
  set (v := WrapText.negative_modulus w).
  set (k := WrapText.reduced_then a n p f d put lo hi j cont b).
  assert (Ix : fetch M (at_cell j) = Some (V_index ix)).
  { unfold M,NativeUnrTableSubtractResult.working. now rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Fresh). }
  pose proof (WrapText.negative_modulus_fits _ Width) as Wide.
  pose proof (WrapTerm.reduced_arguments M put _ Wide) as Args.
  destruct post as [|e rest].
  - rewrite app_nil_r in Cut. subst pre.
    destruct (detached (fst before)) eqn:Shape.
    2: { right. left. split;[exact Receipt|]. exists take,begin,before,st,live,tail.
         split;[exact Split|]. split;[exact Reach|]. split;[exact Back|]. split;[exact View|].
         rewrite Shape. discriminate. }
    assert (Open : installed_operand i init es 0 b (enc_expression [] y)).
    { exists begin,before,st,choices,own,live,take,K,tail. split;[exact Split|]. split;[exact Reach|].
      split.
      - rewrite <- (NativeUnrBufferHost.view_next own live). change (next (src own live) = b).
        now rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ View).
      - unfold installed_count. split;[reflexivity|]. change (match outgoing (fst before) with
          | Some t => 0 = List.length (cells t) | None => true = true /\ 0 = 0 end).
        unfold detached in Shape. destruct (outgoing (fst before)) as [t|].
        + subst t. reflexivity.
        + now split. }
    destruct (installed_in_prefix _ _ _ Ready Ow Fit Earlier Prior 0 b _ es data site choices own h cmd J M c
      Open (Nat.le_refl _) Start At (NativeCxxHeapLogic.lookup_cons_eq _ _ _) eq_refl)
      as (slot & tag & Addr & Stored).
    set (at_call := (data,(A.outside false site request,0))) in *.
    assert (Eq : at_call = z) by now inversion Rem.
    rewrite <- Eq in End. change ((if at_table request then Some request else None) =
      Some (at_host i rho held mem op F)) in End.
    assert (Ask : at_table request = true) by (unfold request,cmd;destruct put;reflexivity).
    rewrite Ask in End. unfold request in End. injection End as Eq1 Eq2 Eq3 Eq4 Eq5. subst rho op F held mem.
    left. left. left. intros _ _ _ _. rewrite <- Eq,(NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At).
    refine (NativeUnrTableScaleReturn.range_append_link put (fst data) b 0 ix M c [] y (at_cell j)
      (RVal (V_wide v)) v k (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Ix Size Wide Args _ _).
    + exact (ordered_keys [] ltac:(constructor) I).
    + exists slot,tag,Leaf. exact (conj Addr (conj Stored eq_refl)).
  - destruct (NativeUnrTableScaleReturn.appended_range put i init es z Ready Ow Fit Earlier Prior
      pre data site e rest choices own h J M c b 0 [] y (at_cell j) ix (RVal (V_wide v)) v k _
      Cut Start Rem End At (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Ix Wide Args Size (Forall_nil _)
      (ordered_keys [] ltac:(constructor) I))
      as (fs & t & more & out & raw & result & gen & L & tree & Flow & Parts & Head & Tail & After & Seen &
          Written & Field & Rows & Saved & _ & _ & _ & Paid).
    pose proof (NativeUnrTableSubtractResult.saved_working b N 0 [] y _ _ _ L gen tree _ _ Written Field Rows)
      as Update. subst L.
    assert (Whole : es = (pre ++ fs) ++ more) by now rewrite Cut,Parts,app_assoc.
    pose proof (routed_join _ _ _ _ _ Start Head) as Past.
    set (next := NativeUnrTableCallbacks.at_clock raw (S c)) in *.
    destruct result as [answer|err].
    2: { exfalso. refine (no_thrown_result _ _ _ _ Ready Ow Fit Earlier choices own k J
           (State (work_at b N gen [] y) (S c)) err _ End (serve_kind _ _ _ _ _ Paid) _).
         exists (pre ++ fs),t,more,out,next. exact (conj Whole (conj Past (conj Tail (conj After Seen)))). }
    set (P := work_at b N gen [(ix,v)] y).
    assert (Get : fetch P (at_cell a) = Some (VObj C_Builder fields)).
    { unfold P,NativeUnrTableSubtractResult.working. now rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Low). }
    destruct (WrapText.call_reduced (actual i) a n p f d put lo hi j cont b J P (S c) _ Get) as (call & Exit & Text).
    assert (Returned : result_at (pre ++ fs) i init es z choices own k J (State P (S c)) (Normal answer)).
    { exists t,more,out,next. exact (conj Whole (conj Past (conj Tail (conj After Seen)))). }
    destruct (advance_result_at (pre ++ fs) i init es z choices own k J P (S c) (Normal answer)
      (fun _ => WrapText.reduced_equality a d b call) J (State P (S c)) (Normal (RVal VUnit)) [] _ End Returned Text)
      as (origin & Local & Entry).
    assert (Left : lookup (S d) P = Some (Cell 1 (enc_expression [(index,1%Z)] 0))).
    { unfold P,NativeUnrTableSubtractResult.working. now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. }
    assert (Scan : comparison_scan i init es z choices own a J P (S c) call origin
      (S d) 1 [(index,1%Z)] 0 (at_cell b) [(ix,v)]).
    { refine (comparison_at i init es z Ready Ow Fit Earlier Prior _ choices own a J P (S c) call origin
        (S d) 1 [(index,1%Z)] 0 (at_cell b) [(ix,v)] y g context cs End Entry _ Left
        (NativeCxxLogic.fetch_here _ _ _ [] _) eq_refl).
      unfold P,NativeUnrTableSubtractResult.working. now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. }
    assert (Progress : fits_index index -> fits_wide y ->
        row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
        wrap_difference i init es z choices own a J P (S c) call (pre ++ fs) d index b ix v y /\
        wrap_response i init es z choices own a J P (S c) call (pre ++ fs) d index b ix v y /\
        wrap_returned i init es z choices own a J P (S c) call (pre ++ fs) index ix v y).
    { intros Narrow Amount.
      assert (Staged : copied_source i init es (pre ++ fs) (S c) b gen [(ix,v)] y).
      { destruct t as [state pt]. cbn [snd] in After. subst pt.
        exists state,out,choices,own,next,(k answer),J,P. split.
        - destruct more;[|rewrite Whole,!length_app;cbn [List.length];lia].
          assert (Hit : (state,(A.outside false out (at_host i choices own next (k answer) J),0)) = z) by now inversion Tail.
          rewrite <- Hit in End.
          change ((if at_table (at_host i choices own next (k answer) J)
            then Some (at_host i choices own next (k answer) J) else None) = Some (at_host i rho held mem op F)) in End.
          assert (Quiet : at_table (at_host i choices own next (k answer) J) = false)
            by (destruct put;reflexivity).
          rewrite Quiet in End. discriminate.
        - exact (conj Past (conj Seen (conj (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Saved))). }
      destruct (wrap_difference_in_run _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op F End
        choices own a J P (S c) call (pre ++ fs) d index b ix w y gen origin Narrow Amount Size Width
        ltac:(unfold c;lia) Staged (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Local Scan)
        as [Done|Difference];[now left|].
      set (lhs := [(index,1%Z)]).
      set (copy := S (S (S c))).
      set (p0 := at_cell (S d)). set (q0 := at_cell b).
      assert (HereBuilder : lookup a P = Some (Cell g (NativeUnrTableRegistrationBound.around context cs))).
      { unfold P,NativeUnrTableSubtractResult.working. now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. }
      assert (LeftFits : rows_fit lhs)
        by (split;[split;[exact Narrow|change (fits_wide 1);unfold fits_wide;lia]|exact I]).
      destruct (charge_difference _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op F End
        choices own a P (S c) p0 q0 (first_comparison a p0 q0) (Caller call::J) (pre ++ fs) copy (S copy)
        lhs ix v 0 y g context cs ltac:(unfold c;lia) ltac:(unfold copy;lia) HereBuilder
        ltac:(unfold lhs;repeat constructor) LeftFits Size (proj1 (wrap_coefficient index ix w Width)) Difference)
        as [Done|Charged];[now left|].
      destruct (reverse_difference _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op F End
        choices own a J P (S c) call (pre ++ fs) d index b ix w y gen origin g context cs
        Narrow Amount Size Width Low Young ltac:(unfold c;lia) Left (NativeCxxHeapLogic.lookup_cons_eq _ _ _)
        HereBuilder Staged Scan Charged) as [Done|Reply];[now left|].
      right. exact (conj Difference (conj Charged Reply)). }
    destruct (Continue _ _ Scan Progress) as [Done|Finished];[now left|].
    right. right. split;[exact Paid|]. exists (pre ++ fs),t,more,out,next,answer,gen,call.
    split;[exact (through_join _ _ _ _ _ _ (reads_terms_only _ _ _ _ Reads) Flow)|].
    split;[exact Whole|]. split;[exact Past|]. split;[exact Tail|]. split;[exact After|].
    split;[exact Seen|]. split;[exact Saved|]. split;[exact Exit|].
    exists index,origin. split;[exact Local|]. split;[exact Left|]. split;[exact Entry|]. exact Finished.
Qed.

Lemma wrap_insert_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op F, calling (snd z) = Some (at_host i rho held mem op F) ->
  forall start choices own a n p f d put lo hi j cont K N b ix w y fields index g context cs,
  let c := S (S b) in let M := work_at b N 0 [] y in
  let J := Automatic b :: K in let cmd := WrapText.ask_wrap a n p f d put lo hi j cont b w in
  a < b -> j < b -> fetch N (at_cell j) = Some (V_index ix) ->
  fetch N (at_cell a) = Some (VObj C_Builder fields) ->
  S d < b -> lookup (S d) N = Some (Cell 1 (enc_expression [(index,1%Z)] 0)) ->
  lookup a N = Some (Cell g (NativeUnrTableRegistrationBound.around context cs)) ->
  fits_index ix -> NativeKernelLinear.machine_width w ->
  wrap_entry start i init es z choices own K N b y ->
  read_result start i init es z choices own (fun _ => cmd) J (State M c) (Normal (RVal VUnit)) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  wrap_indexed start i init es z choices own a n p f d put lo hi j cont K N b ix w y.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Low Fresh Key Builder Young Source ShapeAt Size Width Open Read.
  exact (wrap_insert_with _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op F End
    start choices own a n p f d put lo hi j cont K N b ix w y fields index g context cs
    Low Fresh Key Builder Young Source ShapeAt Size Width Open Read (fun P _ => P)
    (fun P Q Scan _ => or_intror Scan)).
Qed.

Definition wrap_registered_with (finish : Prop -> Prop -> Prop) (progress : Prop -> Prop -> Prop) i init es z choices own a n p f d put lo hi cont K M c ds limits G r U start
    w s x expr y :=
  let ix := List.length (Linear.svars U) in let j := S c in
  let R := wrap_cell M j ix in let tick := quotient_cell (S j) in let b := S tick in
  exists xs cell, let N := update a cell R in
    List.length xs = ix /\
    serve (actual i) (S (S j)) 0 (NativeUnrTablePathWrapPush.wrap_copy x) = None /\
    serve (actual i) tick 0 (NativeUnrTableDepth.variable_cost xs) = None /\
    NativeKernelLinear.builder_at N a ds limits G r
      (NativeUnrTablePathWrapPush.with_wrap U w s x expr) /\
    wrap_entry start i init es z choices own (Automatic j :: K) N b y /\
    progress (read_result start i init es z choices own
      (fun _ => NativeUnrTablePathWrapText.ask_wrap a n p f d put lo hi j (fun u => Leave (cont u)) b w)
      (Automatic b :: Automatic j :: K)
      (State (NativeUnrTableSubtractResult.working b N 0 [] y) (S (S b))) (Normal (RVal VUnit)))
      (wrap_indexed_with finish start i init es z choices own a n p f d put lo hi j (fun u => Leave (cont u))
        (Automatic j :: K) N b ix w y).

Definition wrap_registered_by := wrap_registered_with (fun P _ => P).
Definition wrap_registered := wrap_registered_by (fun request _ => request).

Lemma register_wrap_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest, calling (snd z) = Some dest ->
  forall choices own a n p f d put lo hi cont K M c ds limits G r U start w s x expr y l u,
  let ix := List.length (Linear.svars U) in let j := S c in let R := wrap_cell M j ix in
  a < d -> d < c -> root p <> a ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) ->
  lookup d M = Some (Cell 0 (NativeUnrTablePathConverted.operand_box true (enc_expression [] y))) ->
  Syntax.int_ty_ok w s = true -> NativeKernelLinear.machine_width w -> NativeKernelTrees.term_fits x ->
  NativeUnrTablePathWrapPush.wrap_read put R lo hi l u -> fits_wide l -> fits_wide u ->
  wrap_position i init es z choices own a n p f d put lo hi cont K M c ds limits G r U start ->
  fits_index ix ->
  wrap_registered i init es z choices own a n p f d put lo hi cont K M c ds limits G r U start w s x expr y.
Proof.
  intros * Ready Ow Fit Earlier dest End. intros * Low Late Apart Prim Stored OK Width Term Hint LowFit HighFit
    [At [[Bad _]|[_ [Builder Read]]]] Index;[contradiction|].
  assert (Below : NativeCxxLogic.below c M).
  { destruct At as (entry & suffix & site & h & _ & _ & _ & _ & Live).
    exact (running_below _ _ _ _ _ _ _ _ Live). }
  assert (Main : fetch R p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x])).
  { unfold R,NativeUnrTablePathWrapIndex.wrapped_store. rewrite NativeCxxLogic.fetch_there;[exact Prim|].
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Prim Below). unfold j. lia. }
  destruct (NativeUnrTablePathWrapPush.wrap_variable _ _ _ _ _ _ _ _ _ _ expr _ _
    Builder Index OK Term LowFit HighFit) as (xs & cons & dis & cell & System & Vars & Size & Put & Updated).
  assert (Target : fetch R (NativeUnrTablePathConvertTarget.target_place p) = Some (type_value w s))
    by (eapply NativeCxxLogic.fetch_member;[exact Main|reflexivity]).
  assert (Vector : fetch R (NativeCxxValue.member p F_arguments) = Some (NativeUnrTableFactory.arg_value [x]))
    by (eapply NativeCxxLogic.fetch_member;[exact Main|reflexivity]).
  set (next := fun u => Leave (cont u)).
  set (J := Automatic j :: K).
  destruct (NativeUnrTablePathWrapPush.before_factory i a n p f d put lo hi j next J R (S j)
    w s x xs cons dis l u System Target Vector Term Hint LowFit HighFit) as (call & Before & After).
  set (invoke := Invoke 235 (NativeUnrTablePathWrapPush.factory_id w s x) call).
  set (cost := NativeUnrTablePathWrapPush.wrap_copy x).
  pose proof (read_advance start i init es z choices own _ J R (S j) _ (fun _ => invoke) J
    (State R (S (S (S j)))) (granted i (S (S j)) cost) _ _ End Read Before) as Paid.
  unfold granted in Paid. destruct (serve (actual i) (S (S j)) 0 cost) as [err|] eqn:Copy.
  { exfalso. refine (no_thrown_result _ _ _ _ Ready Ow Fit Earlier choices own (fun _ => invoke) J
      (State R (S (S (S j)))) err _ End (serve_kind _ _ _ _ _ Copy) _).
    exact (read_forget _ _ _ _ _ _ _ _ _ _ _ Paid). }
  set (tick := quotient_cell (S j)). set (N := update a cell R).
  pose proof (paired_after start i init es z choices own invoke J _ _ _ _ _ End Paid
    (NativeUnrTableFactory.build_primitive R (S (S (S j))) J call Syntax.OConvert w s [x])) as Made.
  set (ret := NativeUnrTablePathWrapPush.after_wrap_push a n p f d put lo hi j next).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (cls & Get).
  pose proof (NativeUnrTablePathWrapStore.append_issued i a _ ret J R N tick _ cls Get Vars Put) as Append.
  pose proof (passage_join _ _ _ _ _ _ After Append) as Tail.
  set (price := NativeUnrTableDepth.variable_cost xs).
  pose proof (read_advance start i init es z choices own _ J R tick _ ret J
    (State (NativeUnrTablePathWrapStore.append_store i tick xs R N) (S tick))
    (granted i tick price) _ _ End Made Tail) as Pushed.
  unfold granted,NativeUnrTablePathWrapStore.append_store in Pushed. fold price in Pushed.
  destruct (serve (actual i) tick 0 price) as [err|] eqn:Pay.
  { exfalso. refine (no_thrown_result _ _ _ _ Ready Ow Fit Earlier choices own ret J
      (State R (S tick)) err _ End (serve_kind _ _ _ _ _ Pay) _).
    exact (read_forget _ _ _ _ _ _ _ _ _ _ _ Pushed). }
  assert (CellAt : lookup d N = Some (Cell 0 (NativeUnrTablePathConverted.operand_box true (enc_expression [] y)))).
  { unfold N. rewrite NativeCxxHeapLogic.lookup_update_other by lia.
    unfold R,NativeUnrTablePathWrapIndex.wrapped_store.
    rewrite NativeCxxHeapLogic.lookup_cons_ne by (unfold j;lia). exact Stored. }
  assert (Ty : fetch N (NativeUnrTablePathConvertTarget.target_place p) = Some (type_value w s)).
  { unfold N,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Apart. exact Target. }
  assert (Small : NativeCxxLogic.below (S tick) N).
  { destruct Pushed as (pr & _ & entry & suffix & site & h & _ & _ & _ & _ & Live).
    exact (running_below _ _ _ _ _ _ _ _ Live). }
  pose proof (NativeUnrTablePathWrapText.reduced_prefix (actual i) a n p f d put lo hi j next J
    N (S tick) [] y w s CellAt Ty Width Small) as Passage.
  exists xs,cell. split;[exact Size|]. split;[exact Copy|]. split;[exact Pay|]. split;[exact Updated|].
  split.
  { destruct (WrapText.reduced_begin (actual i) a n p f d put lo hi j next J N (S tick) y CellAt) as (take & Open).
    exists take. exact (read_advance start i init es z choices own ret J N (S tick) _
      (fun _ => Begin (enc_expression [] y) take) J (State N (S tick)) (Normal (RVal VUnit)) [] _ End Pushed Open). }
  exact (read_advance start i init es z choices own ret J N (S tick) _
    (fun _ => NativeUnrTablePathWrapText.ask_wrap a n p f d put lo hi j next (S tick) w)
    (Automatic (S tick) :: J) (State (NativeUnrTableSubtractResult.working (S tick) N 0 [] y)
      (S (S (S tick)))) (Normal (RVal VUnit))
    (NativeUnrTableSubtractText.copy_questions (S tick) [] y) _ End Pushed Passage).
Qed.

Definition wrap_advanced_with (finish : Prop -> Prop -> Prop) (progress : Prop -> Prop -> Prop) i init es z choices own a n p f d tail K M clock w s fw fs ds limits G r U pre x v expr :=
  wrap_route i init a n p f d tail K M clock w s fw fs pre
    (fun put lo hi cont J R c start =>
       wrap_position i init es z choices own a n p f d put lo hi cont J R c ds limits G r U start /\
       (fits_index (List.length (Linear.svars U)) -> exists y, v = enc_expression [] y /\
          wrap_registered_with finish progress i init es z choices own a n p f d put lo hi cont J R c ds limits G r U start
            w s x expr y)).

Definition wrap_advanced_by := wrap_advanced_with (fun P _ => P).
Definition wrap_advanced := wrap_advanced_by (fun request _ => request).

Lemma advance_wrap : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest, calling (snd z) = Some dest ->
  forall choices own a n p f d tail K M clock w s fw fs ds limits G r U pre x v expr,
  a < d -> NativeCxxLogic.below clock M -> root p <> a ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) ->
  lookup d M = Some (Cell 0 (NativeUnrTablePathConverted.operand_box true v)) ->
  Syntax.int_ty_ok w s = true -> NativeKernelLinear.machine_width w -> Syntax.int_ty_ok fw fs = true ->
  NativeKernelTrees.term_fits x -> delivered_operand i init es d v ->
  wrap_reached i init es z choices own a n p f d tail K M clock w s fw fs ds limits G r U pre ->
  wrap_advanced i init es z choices own a n p f d tail K M clock w s fw fs ds limits G r U pre x v expr.
Proof.
  intros * Ready Ow Fit Earlier dest End. intros * Low Bound Away Prim Stored OK Width Checked Term
    (y & -> & _) Wrap.
  pose proof (Bound d _ Stored) as Late.
  destruct fw as [|fw].
  - split;[exact Wrap|]. intro Index. exists y. split;[reflexivity|].
    refine (register_wrap_in_run i init es z Ready Ow Fit Earlier _ End choices own a n p f d
      false 0 0 _ K M clock ds limits G r U pre w s x expr y 1 0 Low Late Away Prim Stored OK Width Term
      (conj eq_refl eq_refl) _ _ Wrap Index);unfold fits_wide;lia.
  - intros Outside. destruct (Wrap Outside) as (lo & hi & next & Later & Last & Reads & Position).
    exists lo,hi,next. split;[exact Later|]. split;[exact Last|]. split;[exact Reads|]. split;[exact Position|].
    intro Index. exists y. split;[reflexivity|].
    pose proof (NativeKernelLinearConstraints.type_machine _ _ Checked (Nat.neq_succ_0 _)) as Source.
    set (l := NativeUnrTablePathFloor.limit_value true w s (S fw) fs).
    set (u := NativeUnrTablePathFloor.limit_value false w s (S fw) fs).
    refine (register_wrap_in_run i init es z Ready Ow Fit Earlier _ End choices own a n p f d
      true lo hi (wrap_exit n) (two_frames lo hi K) (two_locals w s (S fw) fs M lo hi) (S hi)
      ds limits G r U next w s x expr y l u Low ltac:(lia) Away _ _ OK Width Term _ _ _ Position Index).
    + pose proof (NativeCxxLogic.fetch_root _ _ _ _ Prim Bound).
      unfold NativeUnrTablePathFloorHost.limit_store,NativeUnrTablePathFloorHost.limit_cell,
        NativeUnrTablePathFloor.floor_heap. now rewrite !NativeCxxLogic.fetch_there by lia.
    + unfold NativeUnrTablePathFloorHost.limit_store,NativeUnrTablePathFloorHost.limit_cell,
        NativeUnrTablePathFloor.floor_heap. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
    + unfold NativeUnrTablePathWrapPush.wrap_read,NativeUnrTablePathWrapIndex.wrapped_store,
        NativeUnrTablePathFloorHost.limit_store,NativeUnrTablePathFloorHost.limit_cell,
        NativeUnrTablePathFloor.floor_heap.
      split;rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
      * rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
        exact (NativeCxxLogic.fetch_here _ _ _ [] _).
      * exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    + exact (proj2 (proj2 (proj2 (proj2 (NativeUnrTablePathFloor.floor_range true w s (S fw) fs Width Source))))).
    + exact (proj2 (proj2 (proj2 (proj2 (NativeUnrTablePathFloor.floor_range false w s (S fw) fs Width Source))))).
Qed.

Definition wrap_index_ready := wrap_advanced_by and.
Definition wrap_return_ready := wrap_advanced_with and and.

Definition wrap_install_pending i init es z choices own a n p f d w :=
  exists put lo hi j cont K N b y,
    a < d /\ S d < j /\ j < b /\
    wrap_install_waiting i init es z choices own a n p f d put lo hi j cont K N b w y.

Lemma registered_reply : forall i init es z dest choices own a n p f d put lo hi cont K M c ds limits G r U
    start w s x expr y index,
  let ix := List.length (Linear.svars U) in
  calling (snd z) = Some dest -> a < d -> S d < c ->
  lookup (S d) M = Some (Cell 1 (enc_expression [(index,1%Z)] 0)) ->
  fits_index index -> fits_index ix -> NativeKernelLinear.machine_width w -> expr_same [] y expr ->
  wrap_registered_with and and i init es z choices own a n p f d put lo hi cont K M c ds limits G r U start
    w s x expr y ->
  wrap_install_pending i init es z choices own a n p f d w \/
  equality_at i init es z choices own a M (fun v => cont (CReturn v)) K ds limits G r
    (NativeUnrTablePathWrapPush.with_wrap U w s x expr) index (Linear.eplus expr ix (WrapText.negative_modulus w)).
Proof.
  intros * End Early Age Given Index Size Width Same.
  intros (xs & cell & _ & _ & _ & Built & Open & Read & Result).
  set (j := S c) in *. set (N := update a cell (wrap_cell M j ix)) in *.
  set (b := S (quotient_cell (S j))) in *.
  assert (Later : j < b) by (unfold b,quotient_cell,arg_cell;lia).
  destruct Result as [Pending|Written].
  { left. exists put,lo,hi,j,(fun u => Leave (cont u)),(Automatic j :: K),N,b,y.
    split;[exact Early|]. split;[unfold j;lia|exact (conj Later Pending)]. }
  right.
  assert (Before : S d < j) by (unfold j;lia).
  set (v := WrapText.negative_modulus w) in *.
  destruct Written as (_ & prefix & t & post & out & live & arg & gen & call &
    _ & _ & _ & _ & _ & _ & _ & Resume & key & origin & _ & Left & _ & _ & _ & _ &
    trail & Q & final & ans & Vary & Flow & Returned & Change).
  set (P := work_at b N gen [(ix,v)] y) in *.
  assert (Identical : key = index).
  { assert (Other : lookup (S d) P = Some (Cell 1 (enc_expression [(index,1%Z)] 0))).
    { unfold P,NativeUnrTableSubtractResult.working,N,NativeUnrTablePathWrapIndex.wrapped_store.
      rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. rewrite NativeCxxHeapLogic.lookup_update_other by lia.
      now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. }
    change (lookup (S d) P = Some (Cell 1 (enc_expression [(key,1%Z)] 0))) in Left.
    rewrite Other in Left. injection Left as Eq. lia. }
  subst key.
  set (A0 := NativeUnrTablePathWrapPush.with_wrap U w s x expr).
  set (B0 := Linear.eplus expr ix v).
  assert (Model : NativeKernelLinear.builder_at P a ds limits G r A0)
    by (apply NativeUnrTableBuildPrefix.builder_above;[exact Built|lia]).
  destruct (wrapped_model P a ds limits G r A0 index ix w expr y Q ans Model Index Size Width Same Change)
    as (Moved & V & Checked & Value).
  pose proof (pop_equality i init es z dest choices own a N (fun t => Leave (cont (CReturn t)))
    (Automatic j::K) ds limits G r A0 index B0 b (Cell gen (enc_expression [(ix,v)] y)) call
    End ltac:(lia) Resume (ex_intro _ trail (ex_intro _ Q (ex_intro _ final (ex_intro _ ans
      (ex_intro _ V (conj Returned (conj Moved (conj Checked Value))))))))) as One.
  unfold N,NativeUnrTablePathWrapIndex.wrapped_store in One.
  rewrite NativeUnrTableTree.update_cons_ne in One by lia.
  destruct (pop_equality i init es z dest choices own a (update a cell M) (fun t => cont (CReturn t))
    K ds limits G r A0 index B0 j (Cell 0 (V_index ix)) (fun t => Leave (cont (CReturn t)))
    End ltac:(lia) ltac:(intros;reflexivity) One)
    as (last & R & clock & answer & W & At & [new ->] & Good).
  exists last,(update a new (update a cell M)),clock,answer,W.
  exact (conj At (conj (NativeKernelLinearMembers.moved_step _ _ _ _ (ex_intro _ cell eq_refl)) Good)).
Qed.

Lemma release_wrap : forall i init es z dest choices own a M N n k K ds limits G r St f fw fs R d index v
    p tail clock w s U pre x operand,
  let stack := conversion_stack n k K in
  let L := NativeUnrTablePathConverted.read_heap a N n index r f fw fs in
  let J := NativeUnrTablePathConverted.operand_stack f d stack in
  let ix := List.length (Linear.svars U) in
  let V := NativeUnrTablePathWrapPush.with_wrap U w s x operand in
  let e := Linear.eplus operand ix (WrapText.negative_modulus w) in
  calling (snd z) = Some dest -> a < n -> n < f -> f < d -> S d < clock ->
  fits_index index -> NativeKernelLinear.machine_width w ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) N -> NativeKernelLinearMembers.moved a L R ->
  NativeUnrTablePathConvertEqual.operand_is v operand ->
  wrap_return_ready i init es z choices own a n p f d tail J (completed R index d v)
    clock w s fw fs ds limits G r U pre x v operand ->
  (fw = 0 \/ covered w s fw fs = false) -> fits_index ix ->
  wrap_install_pending i init es z choices own a n p f d w \/
  equality_returned i init es z choices own a M k K ds limits G r V index e.
Proof.
  intros * End Low Fresh Old Age Index Width Base Take Move
    (rows & y & Enc & Same & Rows & Wide) Ready Active Size.
  set (B := completed R index d v) in *.
  set (returning := fun v => NativeUnrTablePathConvertMachine.operand_leave n (CReturn v)).
  assert (Model : forall z0, v = enc_expression [] z0 -> expr_same [] z0 operand).
  { intros z0 Eq. rewrite Eq in Enc. destruct rows;[|discriminate].
    assert (z0 = y) by (injection Enc;intros;congruence). now subst z0. }
  enough (Back : wrap_install_pending i init es z choices own a n p f d w \/
      equality_at i init es z choices own a B returning J ds limits G r V index e).
  { destruct Back as [Wait|(prefix & Q & j & answer & W & Result & Put & Checked & Value)];[now left|right].
    assert (Updated : NativeKernelLinearMembers.moved a (completed L index d v) Q).
    { destruct Move as [cl Eq], Put as [written ->]. subst R.
      unfold B,NativeUnrTablePathConvertEqual.completed_heap,NativeUnrTablePathConverted.operand_store.
      apply NativeKernelLinearMembers.moved_step. exists cl.
      now rewrite !NativeUnrTableTree.update_cons_ne by lia. }
    exact (release_completed i init es z dest choices own a M N n k K ds limits G r St f fw fs d index v V e
      prefix Q j answer W returning End Low Fresh Old Base Take Updated Checked Value ltac:(unfold NativeUnrTablePathConvertTarget.equal_resume;intros;reflexivity) Result). }
  destruct fw as [|fw].
  - destruct Ready as [_ Paid]. destruct (Paid Size) as (z0 & Eq & Registered).
    exact (registered_reply i init es z dest choices own a n p f d false 0 0
      (wrap_here a n p f d tail) J B clock ds limits G r U pre w s x operand z0 index
      End ltac:(lia) Age (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Index Size Width (Model _ Eq) Registered).
  - assert (Cut : covered w s (S fw) fs = false) by (destruct Active;[discriminate|assumption]).
    destruct (Ready Cut) as (lo & hi & next & Early & Later & _ & _ & Paid).
    destruct (Paid Size) as (z0 & Eq & Registered).
    set (A0 := two_locals w s (S fw) fs B lo hi) in *.
    assert (Given : lookup (S d) A0 = Some (Cell 1 (enc_expression [(index,1%Z)] 0))).
    { unfold A0,NativeUnrTablePathFloorHost.limit_store,NativeUnrTablePathFloorHost.limit_cell,
        NativeUnrTablePathFloor.floor_heap.
      rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _). }
    destruct (registered_reply i init es z dest choices own a n p f d true lo hi (wrap_exit n)
      (two_frames lo hi J) A0 (S hi) ds limits G r U next w s x operand z0 index
      End ltac:(lia) ltac:(lia) Given Index Size Width (Model _ Eq) Registered) as [Wait|Finished];[now left|right].
    pose proof (pop_equality i init es z dest choices own a _ (fun t => Leave (returning t))
      (Automatic lo::J) ds limits G r V index e hi _ (fun t => wrap_exit n (CReturn t))
      End ltac:(lia) ltac:(intros;reflexivity) Finished) as Lower.
    exact (pop_equality i init es z dest choices own a B returning J ds limits G r V index e lo _
      (fun t => Leave (returning t)) End ltac:(lia) ltac:(intros;reflexivity) Lower).
Qed.

Lemma pay_wrap_with : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op F, calling (snd z) = Some (at_host i rho held mem op F) ->
  forall choices own a n p f d tail K M clock w s fw fs ds limits G r U pre x v expr,
  forall index, a < d -> S d < clock ->
  lookup (S d) M = Some (Cell 1 (enc_expression [(index,1%Z)] 0)) -> NativeKernelLinear.machine_width w ->
  wrap_advanced i init es z choices own a n p f d tail K M clock w s fw fs ds limits G r U pre x v expr ->
  forall finish : Prop -> Prop -> Prop,
  (forall y, v = enc_expression [] y -> forall X Y : Prop, X -> (fits_index index -> fits_wide y ->
     row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/ Y) ->
     row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/ finish X Y) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  wrap_advanced_with finish and i init es z choices own a n p f d tail K M clock w s fw fs ds limits G r U pre x v expr.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Young Early Input Width Advanced finish Continue.
  set (ix := List.length (Linear.svars U)) in *.
  assert (Pay : forall put lo hi cont J R c start, S d < c ->
    lookup (S d) R = Some (Cell 1 (enc_expression [(index,1%Z)] 0)) ->
    (fits_index ix -> exists y, v = enc_expression [] y /\
      wrap_registered i init es z choices own a n p f d put lo hi cont J R c ds limits G r U start w s x expr y) ->
    row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
    (fits_index ix -> exists y, v = enc_expression [] y /\
      wrap_registered_with finish and i init es z choices own a n p f d put lo hi cont J R c ds limits G r U start w s x expr y)).
  { intros * Old Original Resume.
    assert (Low : a < c) by lia.
    destruct (Z_lt_dec (Z.of_nat ix) (2^32)) as [Index|Full].
    2: { right. intros Bad. contradiction. }
    destruct (Resume Index) as (y & Same & xs & cell & Size & Copy & Push & Built & Open & Read).
    set (j := S c) in *. set (N := update a cell (wrap_cell R j ix)) in *.
    set (b := S (quotient_cell (S j))) in *.
    assert (Get : fetch N (at_cell j) = Some (V_index ix)).
    { unfold N,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by (unfold j;cbn;lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Built) as (fields & Class).
    assert (Later : j < b) by (unfold b,quotient_cell,arg_cell;lia).
    assert (Frame : lookup (S d) N = Some (Cell 1 (enc_expression [(index,1%Z)] 0))).
    { unfold N. rewrite NativeCxxHeapLogic.lookup_update_other by lia.
      unfold wrap_cell,NativeUnrTablePathWrapIndex.wrapped_store. now rewrite NativeCxxHeapLogic.lookup_cons_ne by (unfold j;lia). }
    destruct (NativeUnrTablePathEqualityCall.builder_arranged _ _ _ _ _ _ _ Built) as (g & H & cs & Obj).
    destruct (wrap_insert_with _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op F End
      start choices own a n p f d put lo hi j (fun u => Leave (cont u)) (Automatic j :: J) N b ix w y fields index g H cs
      (Nat.lt_trans _ _ _ (Nat.lt_lt_succ_r _ _ Low) Later) Later Get Class ltac:(unfold j in Later;lia) Frame Obj Index Width Open Read
      finish (Continue y Same)) as [Done|Next];[now left|right].
    intros _. exists y. split;[exact Same|]. exists xs,cell.
    exact (conj Size (conj Copy (conj Push (conj Built (conj Open (conj Read Next)))))). }
  destruct fw as [|fw].
  - destruct Advanced as [Start Registered].
    destruct (Pay false 0 0 (wrap_here a n p f d tail) K M clock pre Early Input Registered)
      as [Done|Next];[now left|right;exact (conj Start Next)].
  - destruct (covered w s (S fw) fs) eqn:Test.
    { right. intro Outside. congruence. }
    destruct (Advanced Test) as (lo & hi & next & Upper & Lower & Read & Start & Registered).
    assert (Original : lookup (S d) (two_locals w s (S fw) fs M lo hi) = Some (Cell 1 (enc_expression [(index,1%Z)] 0))).
    { unfold NativeUnrTablePathFloorHost.limit_store,NativeUnrTablePathFloorHost.limit_cell,
        NativeUnrTablePathFloor.floor_heap. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
    destruct (Pay true lo hi (wrap_exit n) (two_frames lo hi K)
      (two_locals w s (S fw) fs M lo hi) (S hi) next ltac:(lia) Original Registered) as [Done|More];[now left|right].
    intros _. exists lo,hi,next. exact (conj Upper (conj Lower (conj Read (conj Start More)))).
Qed.

Lemma pay_wrap : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op F, calling (snd z) = Some (at_host i rho held mem op F) ->
  forall choices own a n p f d tail K M clock w s fw fs ds limits G r U pre x v expr,
  forall index, a < d -> S d < clock ->
  lookup (S d) M = Some (Cell 1 (enc_expression [(index,1%Z)] 0)) -> NativeKernelLinear.machine_width w ->
  wrap_advanced i init es z choices own a n p f d tail K M clock w s fw fs ds limits G r U pre x v expr ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  wrap_index_ready i init es z choices own a n p f d tail K M clock w s fw fs ds limits G r U pre x v expr.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Young Early Input Width Advanced.
  exact (pay_wrap_with _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op F End
    choices own a n p f d tail K M clock w s fw fs ds limits G r U pre x v expr
    index Young Early Input Width Advanced (fun P _ => P) (fun _ _ X Y Scan _ => or_intror Scan)).
Qed.

Definition conversion_after_with (paid : (nat -> nat) -> Linear.state -> Linear.expr -> Prop)
    i init es z own a n p f rest k caller ix w s fw fs ds limits G r St x
    (choices : nat -> nat) origin c R v :=
  let stack := conversion_stack n k caller in
  exists code, rest = NativeUnrTablePathConvertTarget.inspect_target code /\
    let L := NativeUnrTablePathConverted.operand_store R c v in
    exists prefix, terms_only i init origin prefix /\
      (w = 0 -> fw <> 0 -> List.length prefix < List.length es) /\
      result_at prefix i init es z choices own
      (fun _ =>
      (NativeUnrTablePathConvertTarget.conversion_next a n p f c code w fw fs))
      (NativeUnrTablePathConverted.operand_stack f c stack)
      (NativeUnrTablePathConvertTarget.next_store (inserted (S c) ix L) w fw) (Normal (RVal VUnit)) /\
      exists U operand,
      NativeKernelLinear.builder_at R a ds limits G r U /\
      NativeKernelLinearMembers.value_good ds limits G St x fw fs v U /\
      NativeUnrTablePathConvertEqual.operand_is v operand /\
      let K := NativeUnrTablePathConverted.operand_stack f c stack in
      let T := inserted (S c) ix L in
      let same := fun V e => first_subtraction i init es z choices own a n K R c ix v ds limits G r V e /\
        paid choices V e in
      let lifted := Linear.with_range U ix (Semantics.min_int fw fs,Semantics.max_int fw fs) in
      (w = 0 -> same (match fw with 0 => U | S _ => lifted end) operand) /\
      (w <> 0 -> exists body tail pre,
        code = inspect_machine_code body tail /\ only_reads i init prefix pre /\
        result_at pre i init es z choices own
          (fun _ => next_machine a n p f c body tail w s fw fs) K
          (after_machine T w s fw fs) (Normal (RVal VUnit)) /\
        wrap_return_ready i init es z choices own a n p f c tail K (memory T) (next (after_machine T w s fw fs))
          w s fw fs ds limits G r U pre x v operand /\
        ((fw = 0 \/ covered w s fw fs = false) -> fits_index (List.length (Linear.svars St)) ->
          wrap_install_pending i init es z choices own a n p f c w \/
          paid choices (NativeUnrTablePathWrapPush.with_wrap U w s x operand)
            (Linear.eplus operand (List.length (Linear.svars U)) (WrapText.negative_modulus w))) /\
        (fw <> 0 -> covered w s fw fs = true -> same lifted operand)).

Definition conversion_after i init es z own a n p f rest k caller M ix w s fw fs ds limits G r St x :=
  conversion_after_with (fun choices V e =>
    equality_returned i init es z choices own a M k caller ds limits G r V ix e)
    i init es z own a n p f rest k caller ix w s fw fs ds limits G r St x.

Definition conversion_read_with (deliver : Prop -> Prop) paid i init es z own a ix p k K M n w s x ds limits G r St :=
  loaded_operand_with (fun f tail fw fs picks operand ty ret F st =>
    exists rest, tail = NativeUnrTablePathConverted.inspect_operand rest /\
      converted_value i init es z own a r St ds limits G x
        (conversion_insert a n p f rest (conversion_stack n k K) ix)
        (fun choices origin c R v => deliver (conversion_after_with paid i init es z own a n p f rest
          k K ix w s fw fs ds limits G r St x choices origin c R v)) fw fs picks operand ty ret F st)
    a ix p k K M n w s x ds limits G r St.
Definition conversion_read_by deliver i init es z own a ix p k K M n w s x ds limits G r St :=
  conversion_read_with deliver (fun choices V e =>
    equality_returned i init es z choices own a M k K ds limits G r V ix e)
    i init es z own a ix p k K M n w s x ds limits G r St.
Definition conversion_read := conversion_read_by (fun P => P).

Lemma recursive_operand_with : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own ix p k K M n w s x ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  a < n -> Linear.svalues St = [] ->
  loaded_operand i init es z own a ix p k K M n w s x ds limits G r St ->
  (exists fuel, Nat.pred r = S fuel) ->
  (forall pre, clear_fields i init a pre ->
    division_guard None i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) pre) ->
  forall paid : (nat -> nat) -> Linear.state -> Linear.expr -> Prop,
  (forall choices V e, equality_returned i init es z choices own a M k K ds limits G r V ix e ->
     row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/ paid choices V e) ->
  forall deliver : Prop -> Prop,
  (forall P : Prop, (fits_index ix -> Syntax.int_ty_ok w s = true -> Linear.sranges St = [] ->
    row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/ P) ->
    row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/ deliver P) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  failed_definition i init es z own k K M \/
  conversion_read_with deliver paid i init es z own a ix p k K M n w s x ds limits G r St.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Model Low Empty
    (N & tail & picks & f & fw & fs & cl & ret & Take & Late & Site & Cb & Good & Valid & TypeOf &
     Active & Field & Input & Away & Ty & Early & At) [fuel Level] Guard paid PaidBack deliver Provide.
  set (frame := conversion_frame a N n ix (S r)) in *.
  set (stack := conversion_stack n k K) in *.
  set (st := after_types (memory frame) f fw fs) in *.
  set (arg := NativeUnrTablePathConvertText.first_operand p cl) in *.
  destruct At as (pre & Clear & Run).
  destruct (recursive_value_in_run _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    pre picks own ret (reading_stack f stack) (memory st) (next st) arg (at_cell (S f)) ds limits G r St x fw fs
    Active Empty Input Away Good Ty ltac:(change (S f <> a);lia) Valid Run _
      (fun later Flow => conj (Guard later (clear_through_reads _ _ _ _ _ Clear Flow)) Flow))
    as [Done|[(tau & d & answer & Error & Past)|Next]];[now left| |].
  - right. left.
    set (leave := fun v => Leave (Leave (return_from_type n v))).
    assert (Pass : forall clock result,
      passage (actual i) [] (ends leave (reading_stack f stack) (State (memory st) clock) result)
        (ends k K (State M clock) result)).
    { intros clock result.
      refine (passage_join _ [] _ _ [] _ _ (conversion_return _ a N n ix M r clock k K result Low
        (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Take))
        (undo_level _ _ _ _ _ _ _ _ Model Take))).
      destruct result;cbn [ends].
      - apply pass_leave. apply pass_leave. apply resting.
      - apply pass_drop. apply pass_drop. apply resting. }
    destruct answer as [v|e].
    + destruct Error as (err & -> & Core).
      destruct (NativeUnrTablePathConverted.converted_site _ Site) as (rest & ->).
      exists tau,(rejection_clock d err),(rejected_type (actual i) d err).
      split;[exact (rejected_type_result _ _ _ Core)|].
      refine (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End _ (Pass _ _)).
      refine (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Past _).
      cbn [ends]. rewrite (Cb false err).
      exact (NativeUnrTablePathConverted.reject_operand _ a n p f rest d (memory st) stack err Core).
    + exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End Error Past).
  - destruct Next as [[_ Bad]|Next];[exfalso;exact (Bad (proj1 Clear F_values_ ltac:(discriminate) ltac:(discriminate)))|].
    destruct (NativeUnrTablePathConverted.converted_site _ Site) as (rest & ->).
    set (resume := conversion_insert a n p f rest stack ix).
    assert (Continue : forall c R v, NativeKernelLinearMembers.moved a (memory st) R -> NativeCxxLogic.below c R ->
      insertion_ready (actual i) ret (reading_stack f stack) c R v resume).
    { intros c R v Mover Below.
      assert (Old : n < f) by
        (unfold frame,conversion_frame,frame_at in Late;cbn [next born] in Late;lia).
      assert (Index : fetch R (at_cell n) = Some (V_index ix)).
      { destruct Mover as [cell ->]. unfold fetch at 1.
        rewrite NativeCxxHeapLogic.lookup_update_other by (change (n <> a);lia).
        change (fetch (memory st) (at_cell n) = Some (V_index ix)).
        unfold st,after_types,typed_state,frame,conversion_frame,frame_at. cbn [tick born memory next].
        rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
        exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
      assert (Bound : n < c) by exact (NativeCxxLogic.fetch_root _ _ _ _ Index Below).
      unfold insertion_ready,resume,conversion_insert. cbv zeta.
      unfold NativeUnrTablePathConverted.operand_box. rewrite (Cb true v).
      split;[exact (NativeUnrTablePathConverted.converted_call _ a n p f rest c R stack v)|].
      split;[unfold NativeUnrTablePathConverted.operand_store;now rewrite NativeCxxLogic.fetch_there by (change (n <> c);lia)|].
      split;[change (n < S c);lia|].
      eexists. eexists. eexists. eexists. split;[reflexivity|].
      apply seen_pass_begin. cbn [born memory next].
      expose_operand. eapply seen_pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
      expose_operand. apply seen_resting. }
    set (finish := fun choices origin c R v =>
      deliver (conversion_after_with paid i init es z own a n p f rest k K ix w s fw fs ds limits G r St x choices origin c R v)).
    assert (Forward : forall choices origin c R v,
      NativeKernelLinearMembers.moved a (memory st) R -> NativeCxxLogic.below c R ->
      Syntax.int_ty_ok fw fs = true ->
      through_calls i init pre origin (cache_put a) -> recorded_cache i init es z a R origin ->
      (exists U, NativeKernelLinearMembers.value_good ds limits G St x fw fs v U /\
        Linear.sranges U = Linear.sranges St /\ Linear.svars U = Linear.svars St /\
        division_guard (Some (List.length origin)) i init es z a
          (map division_row (Linear.sdivs U),Linear.svarmap U) origin /\
        NativeKernelLinear.builder_at R a ds limits G r U) ->
      delivered_operand i init es c v -> insertion_progress i init es z choices own origin c R v resume ->
      row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/ finish choices origin c R v).
    { intros * Move Below Checked Writes Cache0 (U & ValidOperand & Ranges & Variables & _ & Built) Delivery (later & Reads & _ & Insert).
      apply Provide. intros Size Width EmptyRanges.
      destruct (NativeUnrTablePathConvertTarget.target_site _ Site) as (code & ->).
      set (L := NativeUnrTablePathConverted.operand_store R c v).
      set (T := inserted (S c) ix L).
      assert (Prim : fetch R p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x])).
      { destruct Move as [cell ->]. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away.
        exact Field. }
      assert (From : fetch R (at_cell (S f)) = Some (type_value fw fs)).
      { destruct Move as [cell ->]. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by
          (change (S f <> a);lia). exact Ty. }
      assert (Above : forall q val, fetch R q = Some val -> fetch (memory T) q = Some val).
      { intros q val Get. pose proof (NativeCxxLogic.fetch_root _ _ _ _ Get Below) as Older.
        unfold T,L,NativeUnrTablePathConverted.operand_store. cbn [memory].
        now rewrite !NativeCxxLogic.fetch_there by lia. }
      pose proof (Insert Size) as Written.
      pose proof (NativeUnrTablePathConvertTarget.target_passage (actual i) a n p f c code T
        (NativeUnrTablePathConverted.operand_stack f c stack) w s fw fs
        (NativeCxxLogic.fetch_member _ _ F_type _ _ (Above _ _ Prim) eq_refl) (Above _ _ From)
        Width Checked) as Text.
      destruct (advance_insert _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Reads Written _ _ _ Text)
        as (prefix & Flow & Reached).
      assert (FetchIndex : fetch L (at_cell n) = Some (V_index ix)).
      { destruct Written as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ix). exact Ix. }
      assert (LateN : n < c) by (
        pose proof (NativeCxxLogic.fetch_root _ _ _ _ From Below) as EarlierF;
        change (S f < c) in EarlierF;unfold frame,conversion_frame,frame_at in Late;cbn [next born] in Late;lia).
      assert (RangeIndex : fetch (memory T) (at_cell n) = Some (V_index ix)).
      { unfold T. cbn [memory]. rewrite NativeCxxLogic.fetch_there by (change (n <> S c);lia). exact FetchIndex. }
      pose proof (Above _ _ (no_saved_ranges _ _ _ _ _ _ _ Built (eq_trans Ranges EmptyRanges))) as RangeEmpty.
      pose proof ValidOperand as [_ (rsOp & zOp & exprOp & EncOp & SameOp & RowsOp & WideOp & _)].
      assert (OperandFits : NativeUnrTablePathConvertEqual.operand_is v exprOp)
        by (exists rsOp,zOp;exact (conj EncOp (conj SameOp (conj RowsOp WideOp)))).
      destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ Built) as (builderCell & CellAt).
      assert (OlderBuilder : a < c) by exact (Below _ _ CellAt).
      assert (BuilderHere : NativeKernelLinear.builder_at (memory T) a ds limits G r U).
      { apply NativeUnrTableBuildPrefix.builder_above;[|lia].
        apply NativeUnrTableBuildPrefix.builder_above;[exact Built|exact OlderBuilder]. }
      set (J' := NativeUnrTablePathConverted.operand_stack f c stack).
      pose proof (other_fields _ _ _ _ Flow a F_ranges_ ltac:(discriminate)
        (ranges_unwritten _ _ _ _ _ Clear Writes)) as FirstRange.
      set (lifted := Linear.with_range U ix (Semantics.min_int fw fs,Semantics.max_int fw fs)).
      set (same := fun V e => first_subtraction i init es z choices own a n J' R c ix v ds limits G r V e /\
        paid choices V e).
      assert (Compare : forall V, comparison_reached i init es z choices own a n J' R c ix v ds limits G r V exprOp ->
        row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/ same V exprOp).
      { intros V Start.
        destruct (finish_comparison i init es z Ready Ow Fit Earlier Prior rho held mem op J End
          choices own a n J' R c ix v ds limits G r V exprOp Size Delivery Start) as [Done|Finished];[now left|].
        enough (Result : equality_returned i init es z choices own a M k K ds limits G r V ix exprOp).
        { destruct (PaidBack choices V exprOp Result) as [Done|Resumed];[now left|right;exact (conj Finished Resumed)]. }
        refine (release_comparison i init es z _ choices own a M N n k K ds limits G r St f fw fs R c ix v
          V exprOp End Low _ _ Size Model Take Move Finished).
        - unfold frame,conversion_frame,frame_at in Late. cbn [born next] in Late. lia.
        - pose proof (NativeCxxLogic.fetch_root _ _ _ _ From Below) as Small. change (S f < c) in Small. lia. }
      enough (NextAt : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
        ((w = 0 -> fw <> 0 -> List.length prefix < List.length es) /\
         (w = 0 -> same (match fw with 0 => U | S _ => lifted end) exprOp) /\
         (w <> 0 -> exists body tail pre',
            code = inspect_machine_code body tail /\ only_reads i init prefix pre' /\
            result_at pre' i init es z choices own
              (fun _ => next_machine a n p f c body tail w s fw fs) J'
              (after_machine T w s fw fs) (Normal (RVal VUnit)) /\
            wrap_return_ready i init es z choices own a n p f c tail J' (memory T) (next (after_machine T w s fw fs))
              w s fw fs ds limits G r U pre' x v exprOp /\
            ((fw = 0 \/ covered w s fw fs = false) -> fits_index (List.length (Linear.svars St)) ->
              wrap_install_pending i init es z choices own a n p f c w \/
              paid choices (NativeUnrTablePathWrapPush.with_wrap U w s x exprOp)
                (Linear.eplus exprOp (List.length (Linear.svars U)) (WrapText.negative_modulus w))) /\
            (fw <> 0 -> covered w s fw fs = true -> same lifted exprOp)))).
      { destruct NextAt as [DoneNow|(Short & Cases)];[now left|right].
        exists code. split;[reflexivity|]. exists prefix. split;[exact Flow|].
        split;[exact Short|]. split;[exact Reached|]. exists U,exprOp.
        exact (conj Built (conj ValidOperand (conj OperandFits Cases))). }
      destruct w as [|w].
      - destruct fw as [|fw].
        + enough (Step : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/ same U exprOp).
          { destruct Step as [Solved|Complete];[now left|right].
            split;[intros _ Bad;contradiction|]. split;[intros;exact Complete|intros Bad;contradiction]. }
          apply (Compare U).
          refine (compare_in_run i init es z Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End OperandFits _).
          exact (advance_equal i init es z _ choices own a n p f J' R c ix v ds limits G r U exprOp
            prefix (memory T) (next T) (RVal VUnit) End OlderBuilder Size OperandFits
            (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ BuilderHere) BuilderHere Reached).
        + destruct (lift_in_run i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
            choices own false n p f c ix v (S fw) fs J' R ds limits G r U exprOp prefix (S (next T))
            OlderBuilder Size Checked BuilderHere OperandFits FirstRange RangeEmpty RangeIndex Reached)
            as [DoneNow|[Short Same]];[now left|].
          destruct (Compare lifted Same) as [DoneNow|Scanned];
            [now left|right].
          split;[intros;exact Short|]. split;[intros;exact Scanned|intros Bad;contradiction].
      - destruct (NativeUnrTablePathConvertMachine.machine_site _ Site) as (body & tail & ->).
        pose proof (NativeUnrTablePathConvertMachine.machine_suffix (actual i) a n p f c body tail T J'
          (S w) s fw fs (NativeCxxLogic.fetch_member _ _ F_type _ _ (Above _ _ Prim) eq_refl) (Above _ _ From)
          (NativeKernelLinearConstraints.type_machine _ _ Width (Nat.neq_succ_0 _)) Checked) as Machine.
        destruct (advance_result_at prefix i init es z choices own _ J' (memory T) (next T) _
          (fun _ => next_machine a n p f c body tail (S w) s fw fs) J'
          (after_machine T (S w) s fw fs) (Normal (RVal VUnit)) [] _ End Reached Machine)
          as (late & More & Actual).
        assert (MachineHeap : memory (after_machine T (S w) s fw fs) = memory T).
        { unfold NativeUnrTablePathConvertMachine.machine_store,NativeUnrTablePathConvertMachine.within_clock.
          destruct fw as [|fw];[reflexivity|].
          destruct (NativeUnrTablePathConvertMachine.covers_min (S w) s (S fw) fs);
            destruct (NativeUnrTablePathConvertMachine.covers_max (S w) s (S fw) fs);reflexivity. }
        assert (Wrap : wrap_reached i init es z choices own a n p f c tail J' (memory T)
          (next (after_machine T (S w) s fw fs)) (S w) s fw fs ds limits G r U late).
        { refine (machine_wrap_in_run i init es z choices own a n p f c body tail J' (memory T)
            _ (S w) s fw fs ds limits G r U late _ End Site BuilderHere
            (NativeCxxLogic.fetch_member _ _ F_type _ _ (Above _ _ Prim) eq_refl) (Above _ _ From)
            (NativeKernelLinearConstraints.type_machine _ _ Width (Nat.neq_succ_0 _)) Checked _).
          rewrite <- MachineHeap. destruct (after_machine T (S w) s fw fs) in Actual |- *. exact Actual. }
        assert (MachineBound : NativeCxxLogic.below (next (after_machine T (S w) s fw fs)) (memory T)).
        { rewrite <- MachineHeap.
          destruct (after_machine T (S w) s fw fs) in Actual |- *.
          destruct Actual as (entry & suffix & site & h & _ & _ & _ & _ & Live).
          exact (running_below _ _ _ _ _ _ _ _ Live). }
        assert (Offered : wrap_advanced i init es z choices own a n p f c tail J' (memory T)
          (next (after_machine T (S w) s fw fs)) (S w) s fw fs ds limits G r U late x v exprOp).
        { refine (advance_wrap i init es z Ready Ow Fit Earlier _ End choices own a n p f c tail J'
            (memory T) (next (after_machine T (S w) s fw fs)) (S w) s fw fs ds limits G r U late x v exprOp
            OlderBuilder MachineBound Away (Above _ _ Prim) _ Width
            (NativeKernelLinearConstraints.type_machine _ _ Width (Nat.neq_succ_0 _)) Checked
            Good Delivery Wrap).
          unfold T,L,NativeUnrTablePathConverted.operand_store. cbn [memory].
            rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _). }
        destruct (pay_wrap_with i init es z Ready Ow Fit Earlier Prior rho held mem op J End choices own a n p f c tail J'
          (memory T) (next (after_machine T (S w) s fw fs)) (S w) s fw fs ds limits G r U late x v exprOp
          ix OlderBuilder (MachineBound (S c) _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)) (NativeCxxHeapLogic.lookup_cons_eq _ _ _)
          (NativeKernelLinearConstraints.type_machine _ _ Width (Nat.neq_succ_0 _)) Offered and
          ltac:(intros newY EncY FstQ SndQ ScannedQ ChargeQ;rewrite EncOp in EncY;
            assert (AmountY : newY = zOp) by (injection EncY;intros;congruence);subst newY;
            destruct (ChargeQ Size WideOp) as [OriginQ|ResultQ];[now left|right;exact (conj ScannedQ ResultQ)]))
          as [DoneNow|Registered];[now left|].
        assert (MachinePaid :
          row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
          ((fw = 0 \/ covered (S w) s fw fs = false) -> fits_index (List.length (Linear.svars St)) ->
           wrap_install_pending i init es z choices own a n p f c (S w) \/
           paid choices (NativeUnrTablePathWrapPush.with_wrap U (S w) s x exprOp)
             (Linear.eplus exprOp (List.length (Linear.svars U)) (WrapText.negative_modulus (S w))))).
        { destruct (Z_lt_dec (Z.of_nat (List.length (Linear.svars St))) (2^32)) as [Available|Full];
            [|right;intros _ Bad;contradiction].
          destruct (orb (Nat.eqb fw 0) (negb (covered (S w) s fw fs))) eqn:Route.
          2: { right. intros [Zero|Bad].
               - rewrite Zero in Route. discriminate.
               - rewrite Bad in Route. destruct (Nat.eqb fw 0);discriminate. }
          apply Bool.orb_true_iff in Route.
          assert (PathChosen : fw = 0 \/ covered (S w) s fw fs = false).
          { destruct Route;[left;now apply Nat.eqb_eq|right;now apply Bool.negb_true_iff]. }
          destruct (release_wrap i init es z _ choices own a M N n k K ds limits G r St f fw fs R c ix v
            p tail (next (after_machine T (S w) s fw fs)) (S w) s U late x exprOp End Low
            ltac:(unfold frame,conversion_frame,frame_at in Late;cbn [born next] in Late;lia)
            ltac:(pose proof (NativeCxxLogic.fetch_root _ _ _ _ From Below) as Small;change (S f < c) in Small;lia)
            (MachineBound (S c) _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)) Size
            (NativeKernelLinearConstraints.type_machine _ _ Width (Nat.neq_succ_0 _)) Model Take Move
            OperandFits Registered PathChosen ltac:(rewrite Variables;exact Available)) as [Waiting|Complete];
            [right;intros;now left|].
          destruct (PaidBack choices _ _ Complete) as [DoneNow|PaidNow];[now left|right;intros;now right]. }
        destruct MachinePaid as [DoneNow|ResumedWrap];[now left|].
        enough (WideCase : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
          (fw <> 0 -> covered (S w) s fw fs = true -> same lifted exprOp)).
        { destruct WideCase as [DoneNow|Equal];[now left|right].
          split;[discriminate|]. split;[discriminate|]. intros _.
          exists body,tail,late. exact (conj eq_refl (conj More (conj Actual (conj Registered (conj ResumedWrap Equal))))). }
        destruct fw as [|fw];[right;intros Bad;contradiction|].
        destruct (covered (S w) s (S fw) fs) eqn:OK;[|right;discriminate].
        unfold NativeUnrTablePathConvertMachine.machine_next,NativeUnrTablePathConvertMachine.machine_store in Actual.
        rewrite OK in Actual.
        pose proof (other_fields _ _ _ _ (reads_terms_only _ _ _ _ More) a F_ranges_ ltac:(discriminate) FirstRange) as NoWrites.
        unfold NativeUnrTablePathConvertMachine.within_clock in Actual.
        destruct (NativeUnrTablePathConvertMachine.covers_min (S w) s (S fw) fs) eqn:Lower;
          [|discriminate].
        destruct (lift_in_run i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
          choices own true n p f c ix v (S fw) fs J' R ds limits G r U exprOp late (S (S (S (next T))))
          OlderBuilder Size Checked BuilderHere OperandFits NoWrites RangeEmpty RangeIndex Actual)
          as [DoneNow|[_ Same]];[now left|].
        destruct (Compare lifted Same)
          as [DoneNow|Scanned];[now left|right;intros;exact Scanned]. }
    destruct (recursive_expression _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
      own r St (at_cell (S f)) ret (reading_stack f stack) st fuel ds limits G x fw fs resume finish pre Level ltac:(change (S f <> a);lia) Continue Forward Next)
      as [Done|Step];[now left|do 2 right]. exists N,(NativeUnrTablePathConverted.inspect_operand rest),picks,f,fw,fs,cl,ret.
    do 13 (split;[assumption|]). exists rest. split;[reflexivity|].
    exists pre. split;[exact Run|]. exact (conj Next (ex_intro _ fuel (conj Level Step))).
Qed.

Lemma recursive_operand_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own ix p k K M n w s x ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  a < n -> Linear.svalues St = [] ->
  loaded_operand i init es z own a ix p k K M n w s x ds limits G r St ->
  (exists fuel, Nat.pred r = S fuel) ->
  (forall pre, clear_fields i init a pre ->
    division_guard None i init es z a (map division_row (Linear.sdivs St),Linear.svarmap St) pre) ->
  forall deliver : Prop -> Prop,
  (forall P : Prop, (fits_index ix -> Syntax.int_ty_ok w s = true -> Linear.sranges St = [] ->
    row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/ P) ->
    row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/ deliver P) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  failed_definition i init es z own k K M \/
  conversion_read_by deliver i init es z own a ix p k K M n w s x ds limits G r St.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Model Low Empty Read Enough Guard.
  exact (recursive_operand_with i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    own ix p k K M n w s x ds limits G r St Model Low Empty Read Enough Guard
    (fun choices V e => equality_returned i init es z choices own a M k K ds limits G r V ix e)
    (fun _ _ _ Paid => or_intror Paid)).
Qed.

Definition remainder_insert a p n d j code J s (ix : nat) c R v :=
  (S c,NativeUnrTablePathConvertText.payload j,ix,
   NativeUnrTableBuildRemainderInsert.after_emplace a p n d j c code,
   NativeUnrTableBuildRemainderInsert.remainder_stack c J,
   NativeUnrTableBuildRemainderInsert.sign_heap R c v s).

From CppL Require NativeUnrTableBuildDivisor NativeUnrTableBuildLiteral.
Definition divisor_after i init es z own a p n d j code stack s ix w x y ds limits G r before
    (choices : nat -> nat) origin c R v :=
  let L := NativeUnrTableBuildRemainderInsert.sign_heap R c v s in
  let T := inserted (S (S c)) ix L in let l := next T in
  let F := Automatic l :: NativeUnrTableBuildRemainderInsert.remainder_stack c stack in
  exists known rest, code = NativeUnrTableBuildDivisor.literal_prefix known rest /\
    ((exists addr value, y = Syntax.Lit w s value /\
       fetch (memory T) addr = Some (NativeUnrTableBuildDivisor.encoded_literal w s value) /\
       reached_from_insert i init es z choices own origin
         (NativeUnrTableBuildDivisor.known_start a p n d j c l known rest)
         F (State (NativeUnrTableBuildDivisor.literal_store (memory T) l (Some addr)) (S (S l))) /\
       exists tail picks tick,
         let val := Semantics.twrap w s value in
         known = NativeUnrTableBuildLiteral.known_code tail /\ S (S l) <= tick /\
         if NativeUnrTableBuildLiteral.small_value val then
           exists base outer index last,
             stack = Automatic j :: Automatic d :: outer /\
             R = quotient_store (quotient_store base d (V_index index)) j (V_index ix) /\
             terms_only i init origin last /\
             result_at last i init es z picks own (finish_quotient n) outer
               (State base (S (S tick))) (Normal (accepted VUnit))
         else reached_from_insert i init es z picks own origin
           (NativeUnrTableBuildLiteral.checked_wide a p n d j c l tick rest tail) (Automatic tick :: F)
           (State (NativeUnrTableBuildLiteral.divisor_store
             (NativeUnrTableBuildDivisor.literal_store (memory T) l (Some addr)) tick val) (S (S tick)))) \/
     (exists ptr clock, (forall value, y <> Syntax.Lit w s value) /\ l < clock /\
       reached_from_insert i init es z choices own origin
         (NativeUnrTableBuildDivisor.test_literal a p n d j c l
           (SSeq NativeUnrTableBuildDivisor.divisor_decl rest))
         F (State (NativeUnrTableBuildDivisor.literal_store (memory T) l ptr) clock) /\
       exists cl ret,
         lookup (root p) (memory T) = Some cl /\ current p cl = true /\
         NativeUnrTableBuildDivisor.divisor_callback a p n d j c l rest ret /\
         let arg := NativeUnrTableBuildDivisor.second_operand p cl in
         let ty := NativeCxxValue.member p F_type in
         let M := NativeUnrTableBuildDivisor.literal_store (memory T) l ptr in
         exists pre U,
           terms_only i init origin pre /\
           result_at pre i init es z choices own (fun _ => builder_value a arg ty ret) F (State M (S clock)) (Normal (RVal VUnit)) /\
           NativeKernelLinearMembers.value_good ds limits G before x w s v U /\
           NativeKernelLinear.builder_at M a ds limits G (S (S r)) U /\
           recorded_cache i init es z a M pre /\
           (value_declined i init es z own ret F M \/
            lookup_returned i init es z a own ret F M arg ty ds limits G (S (S r)) U y w s pre) /\
            second_factor_read i init es z a own ret F M arg ty ds limits G r U y w s pre (List.length origin))).

Definition dividend_read i init es z own a p k K M n w s x y ds limits G r St :=
  let first := quotient_choice St w s x y in
  let second := variable_choice (fst first) w s (remainder_term w s x y) in
  fits_index (snd second) /\
  dividend_start_with (fun d j tail fw fs picks arg ty ret J st =>
    exists code, tail = NativeUnrTableBuildRemainderInsert.division_expression_tail code /\
      converted_value i init es z own a (S (S r)) (fst second) ds limits G x
        (remainder_insert a p n d j code J s (snd second))
        (divisor_after i init es z own a p n d j code J s (snd second) w x y ds limits G r (fst second)) fw fs picks arg ty ret J st)
    own a p k K M n w s x y ds limits G r St.

Lemma recursive_dividend_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own p k K M n w s x y ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G (S (S (S r))) St ->
  a < n -> root p <> a -> Linear.svalues St = [] -> fits_width w -> NativeKernelTrees.term_fits x ->
  dividend_start i init es z own a p k K M n w s x y ds limits G r St ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (exists V, NativeKernelLinearMembers.moved a M V /\ NativeKernelLinear.level_at V a (S (S (S r))) /\
    failed_definition i init es z own k K V) \/
  dividend_read i init es z own a p k K M n w s x y ds limits G r St.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Base Low Away Empty Width Good
    (N & L & rest & f & Decl & Put & Write & New & Get & LateAt & Fresh & Clean &
     d & j & W & picks & tail & cl & ret & Site & Cb & Moved & Later & High &
     Live & Found & Current & Input & Ty & [tag Prim] & At).
  set (q := quotient_address n) in *.
  set (F := Automatic q :: division_stack n k K).
  set (first := quotient_choice St w s x y) in *.
  set (second := variable_choice (fst first) w s (remainder_term w s x y)) in *.
  set (H := quotient_store (quotient_store W d (index_word (snd first))) j (index_word (snd second))) in *.
  set (arg := NativeUnrTablePathConvertText.first_operand p cl) in *.
  assert (Free : Linear.svalues (fst second) = []).
  { unfold second,first,quotient_choice. cbv zeta. rewrite !choice_values. exact Empty. }
  destruct At as (pre & Clear & Run).
  destruct (recursive_value_in_run _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    pre picks own ret (Automatic j :: Automatic d :: F) H (S (S j)) arg (NativeCxxValue.member p F_type)
    ds limits G (S (S r)) (fst second) x w s Live Free Input Away Good Ty Away Width Run _
      (fun later Flow => conj (guard_reads None _ _ _ _ _ _ _ _ Clear Flow) Flow))
    as [Done|[(tau & clock & answer & Error & Past)|Next]];[now left| |].
  - right. left.
    pose proof (proj1 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Live))) as Level.
    unfold NativeKernelLinear.level_at,H,quotient_store in Level.
    rewrite NativeCxxLogic.fetch_there in Level by (change (a <> j);lia).
    rewrite NativeCxxLogic.fetch_there in Level by (change (a <> d);lia).
    pose proof (proj1 (proj2 (nested_debit _ _ _ _ _ _ _ Base))) as Small.
    assert (Late : a < q) by (unfold q,quotient_address,quotient_cell,arg_cell;lia).
    destruct answer as [v|e].
    + destruct Error as (err & -> & Core).
      destruct (NativeUnrTableBuildRemainderInsert.rest_site _ Site) as (code & ->).
      refine (finish_insert_after NativeCxxLogic.only_allocation i init es z tau own a k K M n (S (S r)) N q
        (quotient_value w s x y) _ L W (rejection_clock clock err) (rejected_type (actual i) clock err)
        _ End Low Late Small Put Write Moved Level (rejected_type_result _ _ _ Core) _).
      refine (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Past _).
      cbn [ends]. rewrite (Cb false err).
      exact (NativeUnrTableBuildRemainderInsert.dividend_rejected _ a p n d j
        (Cell 0 (NativeUnrTablePathRemainderText.index_box true (index_word (snd first)))) (Cell 0 (NativeUnrTablePathRemainderText.index_box true (index_word (snd second))))
        code clock W F err Core).
    + exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End Error Past).
  - destruct Next as [[_ Bad]|Next];[exfalso;exact (Bad (proj1 Clear))|].
    pose proof (NativeKernelLinearConstraints.builder_state_fits _ _ _ _ _ _ _ Live) as Fits.
    assert (Position : snd second < List.length (Linear.svars (fst second))).
    { unfold second, variable_choice in Fits |- *.
      destruct (Linear.find_var _ _ _ _) as [ix|] eqn:FoundIndex;cbn [fst snd] in Fits |- *.
      - destruct Fits as (_ & _ & _ & _ & _ & _ & _ & Consistent & _).
        exact (LinearConsistency.variable_bound _ _ _ _ _ Consistent FoundIndex).
      - unfold NativeKernelLinearVariable.variable_registered.
        rewrite Linear.vars_bound,Linear.vars_with_varmap.
        cbn [Linear.with_var Linear.svars]. rewrite length_app. cbn [List.length]. lia. }
    assert (Size : fits_index (snd second)) by exact (NativeKernelLinearMembers.state_index_fits _ _ Fits Position).
    destruct (NativeUnrTableBuildRemainderInsert.rest_site _ Site) as (code & ->).
    set (stack := Automatic j :: Automatic d :: F) in *.
    set (resume := remainder_insert a p n d j code stack s (snd second)).
    assert (Continue : forall c R v, NativeKernelLinearMembers.moved a H R -> NativeCxxLogic.below c R ->
      insertion_ready (actual i) ret stack c R v resume).
    { intros c R v Mover Below.
      assert (TypeAt : fetch R (NativeCxxValue.member p F_type) = Some (type_value w s)).
      { destruct Mover as [cell ->]. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away.
        exact Ty. }
      set (box := NativeUnrTablePathRemainderText.index_box true (index_word (snd second))).
      assert (Index : lookup j R = Some (Cell 0 box)).
      { destruct Mover as [cell ->]. rewrite NativeCxxHeapLogic.lookup_update_other by lia.
        apply NativeCxxHeapLogic.lookup_cons_eq. }
      assert (Bound : j < c) by exact (Below _ _ Index).
      unfold box in Index. rewrite (NativeKernelLinearMembers.convert_index _ Size) in Index.
      unfold insertion_ready,resume,remainder_insert. cbv zeta.
      unfold NativeUnrTablePathConverted.operand_box. rewrite (Cb true v).
      assert (OperandType : fetch (NativeUnrTablePathConverted.operand_store R c v)
          (NativeCxxValue.member p F_type) = Some (type_value w s)).
      { unfold NativeUnrTablePathConverted.operand_store. rewrite NativeCxxLogic.fetch_there by
          (pose proof (NativeCxxLogic.fetch_root _ _ _ _ TypeAt Below);lia).
        exact TypeAt. }
      split.
      - refine (NativeUnrTableBuildRemainderInsert.emplace_rest _ a p n d j c v w s (snd second) R stack code OperandType _ _).
        + unfold NativeUnrTableBuildRemainderInsert.sign_heap,NativeUnrTablePathConverted.operand_store.
          unfold fetch. cbn [root at_cell]. do 3 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. now rewrite Index.
        + unfold NativeUnrTableBuildRemainderInsert.sign_heap,NativeUnrTablePathConverted.operand_store.
          do 3 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Index.
      - split.
        + unfold NativeUnrTableBuildRemainderInsert.sign_heap,NativeUnrTablePathConverted.operand_store.
          do 2 rewrite NativeCxxLogic.fetch_there by (change (root (NativeUnrTablePathConvertText.payload j)) with j;lia).
          unfold NativeUnrTablePathConvertText.payload,fetch. cbn [root at_cell extend]. now rewrite Index.
        + split;[change (j < S (S c));lia|]. do 4 eexists. split;[reflexivity|].
          apply seen_pass_begin. cbn [born memory next].
          expose_operand. eapply seen_pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
          expose_operand. eapply seen_pass_load.
          * exact (NativeCxxLogic.fetch_member _ _ F_signedness _ (VEnum E_Signedness (Z.of_nat (sign_number s))) OperandType eq_refl).
          * reflexivity.
          * reflexivity.
          * expose_operand. apply seen_pass_begin. cbn [born memory next]. expose_operand. apply seen_resting. }
    set (finish := divisor_after i init es z own a p n d j code stack s (snd second) w x y ds limits G r (fst second)).
    assert (Forward : forall choices origin c R v,
      NativeKernelLinearMembers.moved a H R -> NativeCxxLogic.below c R -> Syntax.int_ty_ok w s = true ->
      through_calls i init pre origin (cache_put a) -> recorded_cache i init es z a R origin ->
      (exists U, NativeKernelLinearMembers.value_good ds limits G (fst second) x w s v U /\
        Linear.sranges U = Linear.sranges (fst second) /\ Linear.svars U = Linear.svars (fst second) /\
        division_guard (Some (List.length origin)) i init es z a
          (map division_row (Linear.sdivs U),Linear.svarmap U) origin /\
        NativeKernelLinear.builder_at R a ds limits G (S (S r)) U) ->
      delivered_operand i init es c v -> insertion_progress i init es z choices own origin c R v resume ->
      row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/ finish choices origin c R v).
    { intros * Move Below OK ToHere Recorded (U & Passed & Ranges & Variables & GuardAtSave & Built) Delivered (later & Reads & _ & Insert).
      destruct (NativeUnrTableBuildDivisor.divisor_site _ Site) as (known & tail & ->).
      set (cells := NativeUnrTableBuildRemainderInsert.sign_heap R c v s).
      set (T := inserted (S (S c)) (snd second) cells).
      set (frames := NativeUnrTableBuildRemainderInsert.remainder_stack c stack).
      assert (FreshT : NativeCxxLogic.below (next T) (memory T)).
      { unfold T,cells,NativeUnrTableBuildRemainderInsert.sign_heap,NativeUnrTablePathConverted.operand_store.
        cbn [next memory]. do 3 (apply NativeCxxLogic.below_cons;[|lia]).
        eapply NativeCxxLogic.below_later;[exact Below|lia]. }
      assert (Look : lookup (root p) R = Some cl).
      { destruct Move as [cell ->]. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. exact Found. }
      assert (Above : root p < c) by exact (Below _ _ Look).
      assert (Here : lookup (root p) (memory T) = Some cl).
      { unfold T,cells,NativeUnrTableBuildRemainderInsert.sign_heap,NativeUnrTablePathConverted.operand_store.
        cbn [memory]. do 3 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Look. }
      assert (GetP : fetch (memory T) p = Some (NativeKernelLinear.enc_prim tag w s [x;y])).
      { unfold fetch in Prim |- *. rewrite Found in Prim. rewrite Here. exact Prim. }
      destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ Built) as (builderCell & CellAt).
      assert (Older : a < c) by exact (Below _ _ CellAt).
      set (l := next T).
      assert (Builder : forall ptr, NativeKernelLinear.builder_at
          (NativeUnrTableBuildDivisor.literal_store (memory T) l ptr) a ds limits G (S (S r)) U).
      { intro ptr. unfold NativeUnrTableBuildDivisor.literal_store,l,T,cells,
          NativeUnrTableBuildRemainderInsert.sign_heap,NativeUnrTablePathConverted.operand_store.
        cbn [memory next]. do 4 (apply NativeUnrTableBuildPrefix.builder_above;[|lia]). exact Built. }
      assert (AtRoot : forall ptr, lookup (root p) (NativeUnrTableBuildDivisor.literal_store (memory T) l ptr) = Some cl).
      { intro ptr. unfold NativeUnrTableBuildDivisor.literal_store.
        rewrite NativeCxxHeapLogic.lookup_cons_ne;[exact Here|]. unfold l,T. cbn [next]. lia. }
      assert (YFit : NativeKernelTrees.term_fits y).
      { set (u := quotient w s x y).
        destruct (proj2 New) as (gen & ob & pc & pl & lv & rev & q0 & offset & ty0 & before & after &
          _ & (hints & vt & xt & dt & rt & _ & _ & _ & _ & EqD & _ & _ & Tables & _) & _).
        assert (InKey : In (w,s,u) dt).
        { apply (proj2 (proj2 EqD w s u)). cbn [Linear.sdivs Linear.with_div].
          rewrite NativeKernelLinearValues.mem_div_app. cbn [Linear.mem_div].
          rewrite (proj2 (NativeKernelLinearValues.key_eqb_same _ _ _ _ _ _) eq_refl). apply orb_true_r. }
        pose proof (NativeKernelLinearValues.division_keys_fit _ _ _ _ Tables) as Valid.
        rewrite every_forall in Valid.
        destruct (proj1 (Forall_forall _ _) Valid (w,s,u) InKey) as (_ & _ & _ & _ & Right & _).
        exact Right. }
      set (J' := Automatic l :: frames).
      destruct (NativeUnrTableBuildDivisor.select_divisor (actual i) a p n d j c l
        (memory T) frames x y tag w s cl known tail FreshT Here Current GetP)
        as [(value & Lit & Enc & Step)|(ptr & clock & Other & LaterClock & Step)].
      - right. exists known,tail. split;[reflexivity|]. left. set (addr := NativeUnrTableBuildDivisor.literal_at p cl) in *.
        exists addr,value. split;[exact Lit|]. split;[exact Enc|].
        pose proof (advance_insert _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Reads (Insert Size) _ _ _ Step) as Start.
        split;[exact Start|]. destruct Start as (start & Trace & Arrived).
        destruct (NativeUnrTableBuildLiteral.known_site _ _ Site) as (body & ->).
        set (M0 := NativeUnrTableBuildDivisor.literal_store (memory T) l (Some addr)).
        pose proof (Builder (Some addr)) as Model.
        destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
        assert (Wide : fits_wide value) by (rewrite Lit in YFit;exact (proj2 YFit)).
        assert (GetLit : fetch M0 addr = Some (NativeUnrTableBuildDivisor.encoded_literal w s value)).
        { unfold fetch in Enc |- *. change (root addr) with (root p) in Enc |- *.
          unfold M0. rewrite AtRoot. rewrite Here in Enc. exact Enc. }
        destruct (NativeUnrTableBuildLiteral.enter_literal (actual i) a p n d j c l (memory T)
          J' addr (S (S l)) body tail) as (back & Return & Text).
        destruct (advance_result_at start i init es z choices own _ J' M0 (S (S l)) _
          (fun _ => Invoke 309 [RLoc addr] back) J' (State M0 (S (S l))) (Normal (RVal VUnit)) [] _ End Arrived Text)
          as (call & Local & InvokeAt).
        destruct (NativeUnrTableFactorReturn.scalar_call_in_run call i init es z choices own J' M0 (S (S l))
          back false w s value a C_Builder fields _ 309 [RLoc addr] Ow Fit End Obj
          (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Model) ltac:(vm_compute;reflexivity)
          (fun Bound => NativeUnrTableBuildLiteral.literal_report _ _ _ _ _ _ _ Bound GetLit OK Wide)
          (RVal VUnit) InvokeAt) as (tau & tick & result & LaterTick & Value & last & Read & Returned).
        destruct result as [out|err].
        2: { exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End Value
               (ex_intro _ last Returned)). }
        set (val := Semantics.twrap w s value). change (out = RVal (V_wide val)) in Value. subst out.
        pose proof (NativeKernelLinearSteps.twrap_wide w s value OK Wide) as Range.
        set (qword := NativeCxxInteger.convert (KU 32) (Z.of_nat (snd first))).
        assert (Positive : (0 <= qword)%Z).
        { unfold qword,NativeCxxInteger.convert. destruct (NativeCxxInteger.in_kind _ _);[lia|].
          exact (proj1 (Z.mod_pos_bound _ _ (Z.pow_pos_nonneg 2 32 ltac:(lia) ltac:(lia)))). }
        destruct Move as (cell & Move).
        set (base := update a cell W).
        assert (Shape : R = quotient_store (quotient_store base d (V_index (Z.to_nat qword))) j (V_index (snd second))).
        { rewrite Move. unfold H,quotient_store,base. rewrite !NativeUnrTableTree.update_cons_ne by lia.
          rewrite Z2Nat.id by exact Positive. rewrite (NativeKernelLinearMembers.convert_index _ Size). reflexivity. }
        pose proof (NativeUnrTableBuildLiteral.check_literal (actual i) a p n d j c l tick tail body
          F base (Z.to_nat qword) (snd second) v s addr val Range) as Check.
        rewrite <- Shape in Check.
        assert (Flow : terms_only i init origin last).
        { exact (through_join _ _ _ _ _ _ Trace (reads_terms_only _ _ _ _ (through_join _ _ _ _ _ _ Local Read))). }
        exists body,tau,tick. split;[reflexivity|]. split;[exact LaterTick|].
        destruct (NativeUnrTableBuildLiteral.small_value val).
        + destruct (advance_result_at last i init es z tau own back J' M0 tick (Normal (RVal (V_wide val)))
            (finish_quotient n) F (State base (S (S tick))) (Normal (accepted VUnit)) [] _ End Returned
            ltac:(cbn [ends];rewrite (Return val Range);exact Check)) as (final & Rest & Reached).
          exists base,F,(Z.to_nat qword),final. split;[reflexivity|]. split;[exact Shape|]. split;[|exact Reached].
          exact (through_join _ _ _ _ _ _ Flow (reads_terms_only _ _ _ _ Rest)).
        + destruct (advance_result_at last i init es z tau own back J' M0 tick (Normal (RVal (V_wide val)))
            (fun _ => NativeUnrTableBuildLiteral.checked_wide a p n d j c l tick tail body)
            (Automatic tick :: J') (State (NativeUnrTableBuildLiteral.divisor_store M0 tick val) (S (S tick)))
            (Normal (RVal VUnit)) [] _ End Returned ltac:(cbn [ends];rewrite (Return val Range);exact Check))
            as (final & Rest & Reached).
          exists final. split;[|exact Reached]. exact (through_join _ _ _ _ _ _ Flow (reads_terms_only _ _ _ _ Rest)).
      - pose proof (advance_insert _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Reads (Insert Size) _ _ _ Step) as Start.
        pose proof Start as (start & Trace & Arrived).
        set (M0 := NativeUnrTableBuildDivisor.literal_store (memory T) l ptr).
        destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ (Builder ptr)) as (fields & Obj).
        assert (ReadP : fetch M0 p = Some (NativeKernelLinear.enc_prim tag w s [x;y])).
        { unfold M0,fetch. rewrite AtRoot. unfold fetch in GetP. rewrite Here in GetP. exact GetP. }
        destruct (primitive_parts _ _ _ _ _ _ _ ReadP) as (ReadTy & Args).
        destruct (NativeUnrTableBuildDivisor.read_divisor (actual i) a p n d j c l tail clock M0 J' x y cl fields
          Args (AtRoot ptr) Current Obj) as (back & Return & Text).
        destruct (advance_result_at start i init es z choices own _ J' M0 clock _
          (fun _ => builder_value a (NativeUnrTableBuildDivisor.second_operand p cl) (NativeCxxValue.member p F_type) back)
          J' (State M0 (S clock)) (Normal (RVal VUnit)) [] _ End Arrived Text) as (last & Local & Reached).
        pose proof (through_join _ _ _ _ _ _ Trace (reads_terms_only _ _ _ _ Local)) as Flow.
        assert (Cache : recorded_cache i init es z a M0 last).
        { refine (cache_in_memory _ _ _ _ _ _ _ _ (cache_through_terms _ _ _ _ _ _ _ _ Recorded Flow) _).
          unfold M0,NativeUnrTableBuildDivisor.literal_store,l,T,cells,
            NativeUnrTableBuildRemainderInsert.sign_heap,NativeUnrTablePathConverted.operand_store.
          cbn [memory next]. rewrite !NativeCxxLogic.fetch_there by (change (root _) with a;lia). reflexivity. }
        set (term := NativeUnrTableBuildDivisor.second_operand p cl).
        assert (Operand : fetch M0 term = Some (enc_of_term y)).
        { unfold term,NativeUnrTableBuildDivisor.second_operand.
          eapply NativeCxxLogic.fetch_extend;[exact (AtRoot ptr)|exact Args|reflexivity]. }
        destruct (value_after_save i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
          last choices own back J' M0 (S clock) term (NativeCxxValue.member p F_type) ds limits G (S (S r)) U y w s
          (Builder ptr) Cache Operand Away YFit ReadTy Away Width Reached) as [Done|Lookup];[now left|].
        pose proof (next_operand_room _ _ _ _ _ _ _ _ _ _ _ _ Live Free ltac:(lia) Passed) as Room.
        destruct (second_operand_in_run _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
          own back J' M0 term (NativeCxxValue.member p F_type) ds limits G (S r) U y w s last
          (proj2 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ (Builder ptr)))) (uncharged_space _ Room) Lookup)
          as [Done|ReadValue];[now left|].
        destruct (second_factor_in_run i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
          own back J' M0 term (NativeCxxValue.member p F_type) ds limits G r U y w s last (List.length origin)
          Away (guard_terms _ _ _ _ _ _ _ _ _ GuardAtSave Flow) ReadValue)
          as [Done|ReadNext];[now left|].
        right. exists known,tail. split;[reflexivity|]. right. exists ptr,clock.
        split;[exact Other|]. split;[exact LaterClock|]. split;[exact Start|].
        exists cl,back. split;[exact Here|]. split;[exact Current|]. split;[exact Return|].
        exists last,U. exact (conj Flow (conj Reached (conj Passed (conj (Builder ptr) (conj Cache (conj Lookup ReadNext)))))). }
    destruct (recursive_expression _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
      own (S (S r)) (fst second) (NativeCxxValue.member p F_type) ret (Automatic j :: Automatic d :: F)
      (State H (S (S j))) r ds limits G x w s resume finish pre eq_refl Away Continue Forward Next) as [Done|Step];[now left|do 2 right].
    split;[exact Size|]. exists N,L,rest,f. do 8 (split;[assumption|]).
    exists d,j,W,picks,(NativeUnrTableBuildRemainderInsert.division_expression_tail code),cl,ret. do 10 (split;[assumption|]).
    split;[now exists tag|]. exists code. split;[reflexivity|]. exists pre. split;[exact Run|]. exact (conj Next (ex_intro _ r (conj eq_refl Step))).
Qed.

(* Rejection returns through the caller's prepared expression.  Both
   copies of the error must have succeeded if another table is reached. *)
Definition rejected_factor i init es z a own k K ty w s parts :=
  exists tau count term f key d M cf ms v F U c err,
    let poly := ((parts,cf)::ms,v) in let env := prepared_env a term ty count f key in
    let route := first_route poly d in let ret := fun v => prepared_exit count (CReturn v) in
    K = expression_stack d F /\ k = factor_callback env (prepared_exit count) d w 0 route /\
    a < d /\ root ty <> a /\ fetch M ty = Some (type_value w s) /\
    Syntax.int_ty_ok w s = true /\ NativeKernelLinear.polynomial_fits w s poly /\
    NativeKernelLinearMembers.moved a M U /\ NativeKernelInterface.core_error err /\
    past_result i init es z tau own k K (State (expression_cells U d w s poly 0 [] 0) c)
      (Normal (factor_error err)) /\
    past_result i init es z tau own ret F (State U (after err (S c)))
      (Normal (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err))).

Definition resumed_index i init es z a picks own k K r base ty w s parts ds limits G n V origin c :=
  variable_return_at (fun pre L =>
     NativeUnrTableVariableState.live_index i init es k K n L c /\
     only_reads i init origin pre /\ NativeKernelLinear.builder_at L a ds limits G (S r) V)
    i init es z a picks own k K r base ty w s parts c (Normal (as_index 0)).

Lemma defined_after_insert : forall i init es z a own k K r base ty w s parts q n f idx b sf x y t cell R d ptr
    nested Q dest ds limits G V picks origin c,
  let M := (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: memory (frame_at a R n true) in
  let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  let next := definition_resume nested a ty q Return n f idx b sf d in
  owed i -> fit (environment i) -> calling (snd z) = Some dest ->
  a < n -> n < f -> f < idx -> idx < b -> b < sf -> a < d -> S r <= fuel_bound ->
  factor_caller a base k K ty w s parts -> NativeKernelLinearMembers.moved a base R ->
  fetch M (at_cell idx) = Some (V_index 0) ->
  NativeKernelLinearMembers.moved a ((d,ptr) :: M) Q ->
  NativeKernelLinear.builder_at Q a ds limits G r V ->
  result_at origin i init es z picks own next (Automatic d :: F) (State Q c) (Normal (NativeUnrTableRegistrationBound.accepted VUnit)) ->
  resumed_index i init es z a picks own k K r base ty w s parts ds limits G n V origin (S c).
Proof.
  intros * Ow Fit End Low Fresh First Second Last Early Bound Caller Moved Key [cl ->] Built Paid.
  assert (Kept : fetch (update a cl M) (at_cell idx) = Some (V_index 0)).
  { unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by (change (idx <> a);lia). exact Key. }
  set (H := update a cl M).
  rewrite NativeCxxHeapLogic.update_cons_ne in Paid by lia.
  destruct (advance_result_at origin i init es z picks own next (Automatic d :: F) ((d,ptr) :: H) c
    (Normal (NativeUnrTableRegistrationBound.accepted VUnit)) (return_index Return n) F (State H (S c)) (Normal (as_index 0)) [] dest End
    Paid (defined_success (actual i) nested a ty q Return n f idx b sf d ptr H c F 0 Kept))
    as (pre & Seen & Returned).
  unfold H,M,frame_at in Returned,Built. cbn [born memory NativeCxxValue.next] in Returned,Built.
  rewrite !NativeCxxHeapLogic.update_cons_ne in Returned by lia.
  rewrite !NativeCxxHeapLogic.update_cons_ne in Built by lia.
  do 6 (apply NativeKernelLinearConstraints.builder_at_pop in Built;[|lia]).
  pose proof (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Built) as Level.
  assert (Small : (Z.of_nat (S r) < 4294967296)%Z).
  { apply Nat2Z.inj_le in Bound. change (Z.of_nat (S r) <= 4096)%Z in Bound. lia. }
  destruct (restored_level _ _ _ Level Small) as (L & Up & _).
  destruct (release_index_in_run pre i init es z a picks own k K r n f idx b sf x y t cell (update a cl R)
    (S c) (Normal (as_index 0)) L dest End Low Level Up Returned) as (post & Reads & Back).
  refine (return_to_factor i init es z a picks own k K r base ty w s parts (update a cl R) L (S c)
    (Normal (as_index 0)) dest Ow Fit End Caller (NativeKernelLinearMembers.moved_step _ _ _ _ Moved)
    Level Up (or_introl eq_refl) post Back _ _).
  split.
  - exact (NativeUnrTableVariableState.record_index i init es z a picks own k K n f idx b sf x y t cell
      (update a cl R) r L (S c) Low Level Up (ex_intro _ pre Returned)).
  - split;[exact (through_join _ _ _ _ _ _ Seen Reads)|].
    rewrite (fuel_restored _ Small) in Up.
    exact (proj1 (NativeKernelLinearRanges.builder_fuel_set _ _ _ _ _ _ _ _ _ Built Bound Up)).
Qed.

Definition resumed_coefficient i init es z a own k K ty w s parts ds limits G r base V origin c :=
  exists term n addr key d M cf ms v F U,
    let poly := ((parts,cf)::ms,v) in let route := first_route poly d in
    let amount := operand_amount route w cf in
    base = expression_cells M d w s poly 0 [] 0 /\
    K = expression_stack d F /\ k = factor_callback (prepared_env a term ty n addr key) (prepared_exit n) d w 0 route /\
    a < d /\ root ty <> a /\ fetch M ty = Some (type_value w s) /\
    Syntax.int_ty_ok w s = true /\ NativeKernelLinear.polynomial_fits w s poly /\
    NativeKernelLinearMembers.moved a M U /\ NativeKernelLinear.builder_at U a ds limits G (S r) V /\
    ((prior_tree i init es d /\ previous_write i init es) \/
     exists tau clock, S d < c /\ fits_wide amount /\
       serve (actual i) clock 0 [Row (RInt (KU 32)) (RInt (KI 128))] = None /\
       coefficient_exit_with (terms_only i init origin) i init es z tau own U n a term ty addr key d F
         w s poly route clock amount).

Lemma resume_coefficient : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall a picks own k K r base ty w s parts ds limits G n V origin c,
  factor_declaration i init es K ->
  resumed_index i init es z a picks own k K r base ty w s parts ds limits G n V origin c ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  resumed_coefficient i init es z a own k K ty w s parts ds limits G r base V origin c.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Opened
    (R & N & pre & _ & _ & _ & (_ & Reads & Built) & Past &
     (term & count & addr & key & d & M & cf & ms & v & F & U &
      Layout & Frame & Call & Low & Apart & Typed & Width & Good & Store & Moved & Answer) & _).
  destruct Answer as [[_ Operand]|(failure & Bad & _)];[|discriminate].
  set (poly := ((parts,cf)::ms,v)) in *.
  rewrite Store in Built,Past. unfold expression_cells in Built.
  do 2 (apply NativeKernelLinearConstraints.builder_at_pop in Built;[|lia]).
  assert (Fresh : S d < c).
  { destruct Past as (x & post & out & h & _ & _ & _ & _ & At).
    exact (running_below _ _ _ _ _ _ _ _ At (S d) _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
  rewrite Frame in Opened.
  destruct (paid_in_run_with (terms_only i init origin) i init es z Ready Ow Fit Earlier Prior
    own U count a term ty addr key d F w s poly c cf (first_route poly d) rho held mem op J
    End Opened Fresh pre (fun later Steps =>
      through_join _ _ _ _ _ _ (reads_terms_only _ _ _ _ Reads) Steps) Operand)
    as [Done|Later];[now left|right].
  exists term,count,addr,key,d,M,cf,ms,v,F,U.
  split;[exact Layout|]. split;[exact Frame|]. split;[exact Call|]. split;[exact Low|].
  split;[exact Apart|]. split;[exact Typed|]. split;[exact Width|]. split;[exact Good|].
  split;[exact Moved|]. split;[exact Built|].
  destruct Later as [(tau & j & err & Kind & Failed)|[Previous|(tau & clock & prefix & last & suffix &
    out & saved & _ & _ & _ & _ & _ & Wide & _ & _ & Continue)]].
  - exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End Kind Failed).
  - now left.
  - right. exists tau,clock. split;[exact Fresh|]. split;[exact Wide|].
    specialize (Continue (NativeKernelLinearSteps.residue_wide w s (snd poly) Width (proj1 (proj2 Good)))).
    split;[|exact Continue]. unfold coefficient_exit_with in Continue.
    destruct (serve (actual i) clock 0 [Row (RInt (KU 32)) (RInt (KI 128))]) as [err|] eqn:Cost;[|reflexivity].
    exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End
      (serve_kind _ _ _ _ _ Cost) Continue).
Qed.

Definition conversion_paid_for (failure : Prop) i init es z a own k K ty w s parts ds limits G r base n
    M ret frames choices U expr :=
  equality_returned i init es z choices own a M ret frames ds limits G r U 0 expr /\
  (failure \/
   exists pre Q c,
      result_at pre i init es z choices own ret frames (State Q c) (Normal (NativeUnrTableRegistrationBound.accepted VUnit)) /\
      NativeKernelLinearMembers.moved a M Q /\
      let V := Linear.equal U (Linear.evar 0) expr in
      NativeKernelLinear.builder_at Q a ds limits G (S r) V /\
      resumed_index i init es z a choices own k K (S r) base ty w s parts ds limits G n V pre (S c) /\
      resumed_coefficient i init es z a own k K ty w s parts ds limits G (S r) base V pre (S c)).

Definition conversion_paid i init es z a own k K ty w s parts :=
  conversion_paid_for (rejected_factor i init es z a own k K ty w s parts) i init es z a own k K ty w s parts.

Definition applied_with (failure : Prop) i init es z own a k K ty base n p (resume : bool -> rv -> command) F H d w s parts ds limits G r St :=
  match branch w s parts with
  | Direct => False
  | Convert u => fits_index 0 /\ fits_index (List.length (Linear.svars St)) /\ conversion_read_with (fun P => P)
      (conversion_paid_for failure i init es z a own k K ty w s parts ds limits G r base n H (resume false) F)
      i init es z own a 0 p (resume false) F H
      (S (conversion_clock d)) w s u ds limits G r St
  | Divide op u v => match r with
    | 0 => False
    | S budget => rendering_quotient i init es z own a p (resume true) F H
        (selector_clock d op) w s u v ds limits G budget St /\

         quotient_progress i init es z own a p (resume true) F H
           (selector_clock d op) w s u v ds limits G budget St /\
         after_quotient_search i init es z own a p (resume true) F H
           (selector_clock d op) w s u v ds limits G budget St /\
         exists h stack, factor_declaration i init es (expression_stack h stack) /\
           a < h /\ S h < d /\ lookup (S h) H = Some (Cell 0 (enc_expression [] 0)) /\
           limited_quotient i init es z own a p (resume true) F H
             (selector_clock d op) w s u v ds limits G budget St h /\
           match budget with
           | 0 => False
           | S fuel => (prior_tree i init es h /\ previous_write i init es) \/ pending_expression i init es z \/
             completed_quotient i init es z own a p (resume true) F H
               (selector_clock d op) w s u v ds limits G fuel St /\
             remainder_start i init es z own a p (resume true) F H
               (selector_clock d op) w s u v ds limits G fuel St /\
             dividend_read i init es z own a p (resume true) F H
               (selector_clock d op) w s u v ds limits G fuel St
           end
    end
  end.

Definition applied_definition i init es z own a k K ty base n p resume F H d w s parts :=
  applied_with (rejected_factor i init es z a own k K ty w s parts) i init es z own a k K ty base n p resume F H d w s parts.

Lemma index_failure_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest, calling (snd z) = Some dest ->
  forall tau own k K r base ty w s parts n c result,
    failed_as factor_error NativeCxxLogic.only_allocation result ->
    index_result i init es z a tau own k K r base ty w s parts n c result ->
    rejected_factor i init es z a own k K ty w s parts.
Proof.
  intros * Ready Ow Fit Earlier. intros * End. intros * Kind
    (R & N & pre & _ & _ & _ & _ & Returned & Resumed & _).
  destruct Kind as [(err & -> & Core)|(ex & -> & Alloc)].
  2: { exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End Alloc (ex_intro _ pre Returned)). }
  destruct Resumed as (term & count & f & key & d & M & cf & ms & v & F & U &
    _ & Stack & Callback & Low & Away & Typed & Valid & Poly & -> & Move &
    [[Impossible _]|(msg & Same & _ & Past)]).
  { discriminate. }
  injection Same as <-. unfold rejected_answer in Past.
  destruct (refusal (actual i) err (S c)) as [ex|] eqn:Cost.
  { exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End
      (refusal_allocation _ _ _ _ Cost) Past). }
  exists tau,count,term,f,key,d,M,cf,ms,v,F,U,c,err.
  split;[exact Stack|]. split;[exact Callback|]. split;[exact Low|]. split;[exact Away|].
  split;[exact Typed|]. split;[exact Valid|]. split;[exact Poly|]. split;[exact Move|].
  exact (conj Core (conj (ex_intro _ pre Returned) Past)).
Qed.

(* The receiver of the first factor is declared before the variable
   search. Registration itself cannot supply its detached tree. *)
Definition older_dispatch := NativeUnrTableSystemResume.older_dispatch.

Definition factor_birth i init es a (K : list NativeUnrMachine.frame) :=
  forall d F, K = expression_stack d F ->
    ~ prior_tree i init es d \/
    (prior_tree i init es d /\ older_dispatch i init es a).

Lemma before_registration : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  runs (initial i init) es z ->
  forall prefix x d F, runs (initial i init) prefix x ->
  List.length prefix <= List.length es ->
  reads_from i init a (List.length prefix) ->
  S d < NativeUnrTableRouting.clock x ->
  factor_declaration i init es (expression_stack d F) ->
  ~ prior_tree i init es d \/ (prior_tree i init es d /\ older_dispatch i init es a).
Proof.
  intros * Ready Ow Fit Earlier Prior Run. intros * Reach Len Reads Age Birth.
  destruct (Birth d F eq_refl) as (pre & r & site & choices & own & live & K & k & y & tail &
    Split & Start & Head & Time & Next).
  set (first := at_host i choices own live (Begin (enc_expression [] 0) k) K).
  set (v := (r,(A.outside false site first,0))) in *.
  change (runs (initial i init) pre v) in Start.
  assert (Short : List.length pre <= List.length es) by (rewrite Split,length_app;lia).
  assert (Tick : NativeUnrTableRouting.clock v = S d).
  { change (next (client live) + 0 = S d). now rewrite Nat.add_0_r. }
  destruct (detached (fst r)) eqn:Shape.
  - left. intros (old & more & other & mark & picks & owner & saved & J & cb & History & Past & Clock & Pending).
    rewrite History in Run.
    pose proof (drop_walk _ _ _ _ _ Past _ _ Run) as Steps.
    inversion Steps as [|? ev [t w] ? ? Two _];subst ev.
    assert (Early : List.length old <= List.length es) by (rewrite History,length_app;lia).
    destruct (NativeUnrTableLastCache.same_advancing_step _ _ _ Ready Ow Fit Earlier _ _ _ _ Start Past Short Early
      _ _ _ _ Head Two) as [Same _].
    + rewrite Tick. change (S d = next (client saved) + 0). now rewrite Clock,Nat.add_0_r.
    + rewrite Tick,Next. lia.
    + change (next (client saved) + 0 < NativeUnrTablePosted.clock w). rewrite Nat.add_0_r.
      destruct other as [hdr saved']. exact (declaration_time _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Two).
    + apply Pending. change (detached (fst (fst v)) = Leaf) in Shape.
      now rewrite Same in Shape.
  - right. split.
    { exists pre,tail,r,site,choices,own,live,K,k. split;[exact Split|]. split;[exact Start|].
      split;[exact Time|]. rewrite Shape. discriminate. }
    assert (Before : List.length pre < List.length prefix).
    { destruct (NativeUnrTableLastCache.routed_order _ _ _ _ _ Start Reach) as
        [Same|[(e & u & rest & _ & _ & Whole)|(e & u & rest & One & Later & Whole)]].
      - rewrite Same in Tick. lia.
      - rewrite Whole,length_app. cbn [List.length]. lia.
      - assert (Back : runs x (e::rest) v) by (econstructor;eassumption).
        pose proof (NativeUnrTableLastCache.routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _ Back _ Reach
          ltac:(now rewrite <- length_app,<- Whole)). lia. }
    destruct (reads_from_launch _ _ _ Ready Ow Fit Earlier Prior _ _ _ Start Short (ex_intro _ site eq_refl))
      as [(front & u & e & rest & rho & held & saved & J & id & args & resume & Cut & Access & Call & Mut)|[[_ Empty] _]].
    + exists front,u,e,(rest ++ BeginCell (enc_expression [] 0) :: tail),rho,held,saved,J,id,args,resume.
      split;[rewrite Split,Cut,<- app_assoc;reflexivity|]. split;[exact Access|].
      split;[exact Call|]. split;[exact Mut|]. apply Nat.nlt_ge. intro Late.
      pose proof (Reads _ _ _ _ _ _ _ _ _ Access ltac:(rewrite Cut,length_app in Before;lia) Late Call)
        as Read. congruence.
    + change (detached (fst r) = Leaf) in Empty. congruence.
Qed.

Definition registered_site cs i init es a n k K ty w s parts :=
  framed_site cs i init es a n k K ty w s parts /\ factor_birth i init es a K.

Lemma registration_birth : forall cs i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall (carry : (nat -> bool) -> NativeCxxLogic.heap -> nat -> (rv -> command) ->
                    list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop),
  (forall held M n k J ty w sign parts,
     carry held M n k J ty w sign parts -> framed_site cs i init es a n k J ty w sign parts) ->
  variable_miss_using cs carry i init es z a ->
  variable_miss_using cs (fun held M n k J ty w sign parts =>
    carry held M n k J ty w sign parts /\ factor_birth i init es a J) i init es z a.
Proof.
  intros cs. intros * Ready Ow Fit Earlier Prior carry View
    (prefix & [data node] & suffix & rho & held & mem & J & f & tail & ty & q & n & w & sign & key & k &
      M & c & ds & limits & G & budget & Cut & Start & Rem & (out & Here) & At & Model & Valid & Key &
      Empty & Tick & Low & Site & Typed & Apart & TKey & Width & (parts & U & Factors & Other & FKey & Proper & Frame & Opened) & Reads).
  cbn [snd] in Here. subst node.
  assert (Birth : factor_birth i init es a J).
  { intros d F Stack.
    destruct (View _ _ _ _ _ _ _ _ _ Opened) as [Birth (pre & z0 & armed & st & tau & own & h & L & b & term & start & j & old & J0 & cf &
      ms & v & ds0 & lm & G0 & code & _ & _ & _ & SiteAt & _ & _ & _ & _ & _ & _ & Same & _)].
    rewrite Stack in Same,Birth. unfold expression_stack in Same. injection Same as <- _ _.
    destruct Frame as (_ & _ & _ & base & N & _ & _ & Older & _).
    assert (Early : S d < n) by
      (exact (running_below _ _ _ _ _ _ _ _ SiteAt _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _))).
    assert (Run : runs (initial i init) es z) by (rewrite Cut;exact (routed_join _ _ _ _ _ Start Rem)).
    refine (before_registration _ _ _ _ _ Ready Ow Fit Earlier Prior Run _ _ _ _ Start _ Reads _ Birth).
    - rewrite Cut,length_app. lia.
    - change (S d < next (src held mem) + 0).
      rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At). cbn [next]. lia. }
  eexists prefix,_,suffix,rho,held,mem,J,f,tail,ty,q,n,w,sign,key,k,M,c,ds,limits,G,budget.
  split;[exact Cut|]. split;[exact Start|]. split;[exact Rem|]. split;[now exists out|].
  split;[exact At|]. split;[exact Model|]. split;[exact Valid|]. split;[exact Key|].
  split;[exact Empty|]. split;[exact Tick|]. split;[exact Low|]. split;[exact Site|].
  split;[exact Typed|]. split;[exact Apart|]. split;[exact TKey|]. split;[exact Width|].
  split;[|exact Reads]. exists parts. exact (conj U (conj Factors (conj Other
    (conj FKey (conj Proper (conj Frame (conj Opened Birth))))))).
Qed.

Lemma registered_at_miss : forall cs i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  variable_miss_with cs (framed_site cs i init es a) i init es z a ->
  variable_miss_with cs (registered_site cs i init es a) i init es z a.
Proof.
  intros * Ready Ow Fit Earlier Prior.
  exact (registration_birth cs i init es z a Ready Ow Fit Earlier Prior
    (fun _ _ => framed_site cs i init es a) (fun _ _ _ _ _ _ _ _ _ x => x)).
Qed.

Definition direct_continuation := bool -> (nat -> bool) -> NativeCxxLogic.heap -> nat ->
  list NativeUnrMachine.frame -> nat -> Normalize.poly -> option (list place) -> Z -> list Syntax.term -> Prop.

Definition wrap_continuation := bool -> (nat -> bool) -> nat -> list NativeUnrMachine.frame ->
  NativeCxxLogic.heap -> list (nat * Z) -> Z -> Prop.

Definition direct_step (keep : slot_history) (resume : direct_continuation) (stop : Prop -> Prop) (wrapped : wrap_continuation) cs i init es z a (found : Prop) (own : nat -> bool) :=
  wrap_failure keep stop i init es z a own /\
  (forall first U n F M ys x, keep n F U -> NativeKernelLinearMembers.moved a U M ->
    saved_factor_caller i init es z a first own n F M ys x -> found \/ wrapped first own n F M ys x) /\
  forall s U count F w poly route amount parts,
    (forall pre, clear_fields i init a pre ->
      variable_guard i init es z a (Linear.svarmap (NativeKernelLinearVariable.variable_registered
        (NativeUnrTableFreshTerms.constraints_only cs) w s (Normalize.rfactors w s parts))) pre) ->
    keep count F U /\ direct_saved cs i init es z a s own U count F w poly route amount parts ->
    found \/ resume s own U count F w poly route amount parts.

(* A later factor may update the Builder repeatedly, but returns on
   the same prepared stack. Keep the heap at the point of rejection. *)
Lemma loop_on_stack : forall (keep : slot_history) (stop : Prop -> Prop)
  (wrapped : wrap_continuation) (found : Prop) i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest, calling (snd z) = Some dest ->
  forall cs state own M n F w s poly term ty f key d,
  wrap_failure keep stop i init es z a own -> keep n F M ->
  (forall first U rows x, NativeKernelLinearMembers.moved a M U ->
     saved_factor_caller i init es z a first own n F U rows x ->
     found \/ wrapped first own n F U rows x) ->
  loop_delivered False cs i init es z state a own M n F w s poly term ty f key d ->
  found \/ loop_delivered_for (wrapped false own n F) (fun U rows P => P /\ (w = 0 -> wrapped false own n F U rows (snd poly)))
    stop False cs i init es z state a own M n F w s poly term ty f key d.
Proof.
  intros keep stop wrapped found. intros * Ready Ow Fit Earlier. intros * End. intros * Stop Slot Resume
    [First (U & Move & Input & Later)].
  assert (Failure : forall W N picks tick msg,
    (forall L, NativeKernelLinearMembers.moved a W L -> NativeKernelLinearMembers.moved a M L) ->
    value_released i init es z a own n F W picks N tick (Normal (NativeUnrTableSubtractResult.diagnostic_value msg)) ->
    forall P : Prop, P -> stop P).
  { intros W N picks tick msg Reach (Moved & Paid & Past & _).
    exact (Stop M n F N picks tick msg Slot (Reach N Moved) Paid Past). }
  assert (Limit : forall W,
    (forall L, NativeKernelLinearMembers.moved a W L -> NativeKernelLinearMembers.moved a M L) ->
    rejected_at_limit i init es z a own W n F -> stop (rejected_at_limit i init es z a own W n F)).
  { intros W Reach Full. pose proof Full as (picks & tick & result & Exit & [(err & Kind & ->)| ->]).
    - destruct Exit as (_ & _ & Past & _).
      exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End Kind Past).
    - exact (Failure W W picks tick NativeUnrTablePathMove.full_message Reach Exit _ Full). }
  assert (Changed : forall N, NativeKernelLinearMembers.moved a U N -> NativeKernelLinearMembers.moved a M N).
  { intros N [cell ->]. exact (NativeKernelLinearMembers.moved_step _ _ _ _ Move). }
  assert (Origin : loop_observed stop False cs (fun _ _ P => P) (fun _ P => P)
    i init es z state a own M n F w s poly term ty f key d).
  { destruct First as [Loss|[[Full|Next]|Complete]].
    + now left.
    + right;left;left. exact (Limit M (fun _ x => x) Full).
    + right;left;now right.
    + right;now right. }
  destruct Later as [Loss|[[Full|(j & g & rows & c & remaining & Count & [Pending|[[Need Choice] Registered]])]|
      (picks & clock & gen & rows & Gathered & Exact & At & Wrapped)]].
    + right. split;[exact Origin|]. exists U. split;[exact Move|]. split;[exact Input|]. now left.
    + right. split;[exact Origin|]. exists U. split;[exact Move|]. split;[exact Input|].
      right;left;left. exact (Limit U Changed Full).
    + right. split;[exact Origin|]. exists U. split;[exact Move|]. split;[exact Input|].
      right;left;right. exists j,g,rows,c,remaining. exact (conj Count (or_introl Pending)).
    + right. split;[exact Origin|]. exists U. split;[exact Move|]. split;[exact Input|].
      right;left;right. exists j,g,rows,c,remaining. split;[exact Count|]. right.
      split;[split;[exact Need|]|exact Registered]. destruct Choice as [Nested|Report];[now left|right].
      pose proof Report as (tau & N & tick & msg & _ & Exit).
      unfold rejected_answer in Exit.
      destruct (refusal (actual i) (NativeKernelSubtractDiagnostic.malformed msg) (S tick)) as [err|] eqn:Cost.
      * destruct Exit as (_ & _ & Past & _). exfalso.
        exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End
          (refusal_allocation _ _ _ _ Cost) Past).
      * exact (Failure U N tau _ msg Changed Exit _ Report).
    + assert (Continued : found \/ (w = 0 -> wrapped false own n F U rows (snd poly))).
      { destruct w;[|right;discriminate].
        destruct (Exact eq_refl) as [[_ Bad]|Saved];[contradiction|].
        destruct (Resume false U rows _ Move (repeated_caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ Saved)) as [Done|Next].
        - now left.
        - right. intros _. exact Next. }
      destruct Continued as [Done|Returned];[now left|].
      assert (Bounded : found \/ (w <> 0 ->
        finite_caller_for (wrapped false own n F) stop False i init es z state a own U n F w poly rows)).
      { destruct (Nat.eq_dec w 0) as [Zero|Width];[right;contradiction|].
        destruct (proj2 (Wrapped Width)) as [Pending|[Loss|[Report|(N & ix & Moved & Pos & FitIx & Read & [Bad|Back])]]].
        - right. intros _. now left.
        - right. intros _. right;now left.
        - right. intros _. right;right;left.
          pose proof Report as (tau & N & tick & msg & _ & Exit).
          exact (Failure U N tau tick msg Changed Exit _ Report).
        - contradiction.
        - destruct (Resume false N _ _ (Changed N Moved) Back) as [Done|Next];[now left|right].
          intros _. right;right;right. exists N,ix.
          exact (conj Moved (conj Pos (conj FitIx (conj Read Next)))). }
      destruct Bounded as [Done|Finish];[now left|right].
      split;[exact Origin|]. exists U. split;[exact Move|]. split;[exact Input|].
      right;right. exists picks,clock,gen,rows. split;[exact Gathered|]. split;[exact Exact|].
      split;[exact (conj At Returned)|]. intro Width. exact (conj (proj1 (Wrapped Width)) (Finish Width)).
Qed.

Definition factor_completion (keep : slot_history) (resume : direct_continuation) (stop : Prop -> Prop) (wrapped : wrap_continuation) prefix_rows i init es z state a
    own U count term ty addr key d F w s poly route amount parts :=
  (prior_tree i init es d /\ previous_write i init es) \/
  match route,w with
  | None,_ | Some [],0 => resume s own U count F w poly route amount parts
  | Some [],S _ =>
      registered_cache_with keep stop False i init es z a state own U count term ty addr key d F w s poly amount /\
      ((exists clock, prior_tree i init es clock) \/
       (exists M who tick r, NativeKernelLinearMembers.moved a U M /\
          stop (value_released i init es z a own count F U who M tick r)) \/
       exists M j, NativeKernelLinearMembers.moved a U M /\ 0 < j /\ fits_index j /\
         wrapped true own count F M [(0,amount);(j,NativeUnrTablePathWrapText.negative_modulus w)]
           (Linear.centered w (snd poly)))
  | Some (_::_),_ =>
      loop_delivered_for (wrapped false own count F) (fun M rows P => P /\ (w = 0 -> wrapped false own count F M rows (snd poly)))
        stop False prefix_rows i init es z state a own U count F w s poly term ty addr key d
  end.

Definition selection_for (keep : slot_history) (resume : direct_continuation) (stop : Prop -> Prop) (wrapped : wrap_continuation) (failure : Prop) prefix_rows i init es z state a own k K ty w s parts :=
  (failure \/
   branch w s parts = Direct /\
   exists picks term count addr key d M cf ms v F U b,
     let poly := ((parts,cf)::ms,v) in let env := prepared_env a term ty count addr key in
     let route := first_route poly d in let amount := operand_amount route w cf in
     K = expression_stack d F /\ k = factor_callback env (prepared_exit count) d w 0 route /\
     a < d /\ root ty <> a /\ fetch M ty = Some (type_value w s) /\
     Syntax.int_ty_ok w s = true /\ NativeKernelLinear.polynomial_fits w s poly /\
     NativeKernelLinearMembers.moved a M U /\
     cache_payment_at (fun _ _ _ _ => False) (delivered_progress_for keep False prefix_rows i init es z state a s term ty addr key d)
       i init es z state a (registered_cache_with keep stop False i init es z a state) picks own U count term ty addr key d F
       w s poly b cf route (Normal (as_index 0)) /\
     factor_completion keep resume stop wrapped prefix_rows i init es z state a own U count term ty addr key d F w s poly route amount parts) \/
  exists q n f idx b sf ds limits G r base R x y t cell d cl,
    let key := Normalize.rfactors w s parts in
    let St := NativeKernelLinearVariable.variable_registered (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s key in
    let M := (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: memory (frame_at a R n true) in
    let p := prim_at (at_cell b) (generation cl) in
    let H := (d,Cell 0 (VPtr (Some p))) :: M in
    let F := Automatic d :: Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
    let resume := fun nested => definition_resume nested a ty q Return n f idx b sf d in
    framed_site prefix_rows i init es a n k K ty w s parts /\ factor_caller a base k K ty w s parts /\
    NativeKernelLinearValues.key_fits (w,s,key) /\ Syntax.int_ty_ok w s = true /\
    Nat.pred fuel_bound = S (S r) /\ a < n /\ NativeKernelLinearMembers.moved a base R /\
    NativeKernelLinear.level_at R a (S r) /\ fetch M (at_cell idx) = Some (V_index 0) /\
    lookup b M = Some cl /\ root p <> a /\ NativeKernelLinear.builder_at H a ds limits G (S r) St /\
    applied_with failure i init es z own a k K ty base n p resume F H d w s parts ds limits G r St.

Definition selection_with (failure : Prop) cs i init es z state a :=
  selection_for (fun _ _ _ => True) (direct_saved cs i init es z a) (fun P => P) (saved_factor_caller i init es z a) failure cs i init es z state a.

Definition dispatched_selection prefix_rows i init es z state a own k K ty w s parts :=
  selection_with (rejected_factor i init es z a own k K ty w s parts) prefix_rows i init es z state a own k K ty w s parts.

Definition after_dispatch prefix_rows i init es z state a :=
  registration_result (fun _ own k K ty w s parts => factor_birth i init es a K /\
    dispatched_selection prefix_rows i init es z state a own k K ty w s parts) i init es z a.

Definition index_refusal i init es z a own M k K ty w s parts n (failure : Prop) :=
  forall tau r base c result, Nat.pred fuel_bound = S r ->
    (forall cl, update a cl base = update a cl (tl (tl (M : NativeCxxLogic.heap)))) ->
    failed_as factor_error NativeCxxLogic.only_allocation result ->
    index_result i init es z a tau own k K r base ty w s parts n c result -> failure.

Lemma original_cell : forall a M n f w s parts L base fuel,
  M = (f,Cell 0 (enc_typed w s (Normalize.rfactors w s parts))) :: memory (frame_at a L n true) ->
  took_level a base (S fuel) L ->
  forall cl, update a cl base = update a cl (tl (tl M)).
Proof.
  intros * -> Take cl.
  destruct (NativeUnrTableVariableLayout.assignment_root _ _ _ _ _ Take) as [old ->].
  symmetry. exact (NativeCxxHeapLogic.update_update a cl old base).
Qed.

Lemma returned_on_stack : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest, calling (snd z) = Some dest ->
  forall own ret K N size cl tau c result, invocation_before i init es a size -> a < c ->
  allocation_exit result ->
  past_result i init es z tau own (fun v => Leave (ret (CReturn v)))
    (Automatic a::K) (State ((a,cl)::N) c) result ->
  builder_finish i init es z a own ret K N size.
Proof.
  intros * Ready Ow Fit Earlier. intros * End. intros * (pre & x & Start & <- & Bound & Time) Late Only At.
  destruct result as [v|e].
  2: { exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End Only At). }
  destruct At as (post & [data node] & tail & site & h & Cut & Beg & Rest & Here & View).
  right. exists cl,post,(data,node),tail,tau,h,c,(Normal v).
  split;[exact Cut|]. split;[exact Beg|]. split;[exact Rest|].
  split.
  { cbn [snd] in Here. subst node. pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ View) as Live.
    assert (Clock : next (client h) = c).
    { rewrite <- (NativeUnrBufferHost.view_next own h).
      change (next (src own h) = c). now rewrite Live. }
    destruct (NativeUnrTableLastCache.routed_order _ _ _ _ _ Start Beg)
      as [Same|[(e & u & rest & _ & _ & Order)|(e & u & rest & Step & More & Order)]].
    - rewrite Same in Time. change (next (client h) + 0 <= a) in Time. lia.
    - rewrite Order,length_app;lia.
    - pose proof (NativeUnrTableLastCache.routed_clocks _ _ _ Ready Ow Fit Earlier _ (e::rest) x
        ltac:(econstructor;[exact Step|exact More]) _ Beg
        ltac:(now rewrite <- length_app,<- Order)) as Before.
      change (next (client h) + 0 <= NativeUnrTableRouting.clock x) in Before. lia. }
  split;[exact Late|]. split;[exists site;now rewrite Here|exact (conj View Only)].
Qed.

Lemma finished_on_stack : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest, calling (snd z) = Some dest ->
  forall own ret K N size cl tau c result, invocation_before i init es a size -> a < c ->
  rejected_system result ->
  past_result i init es z tau own (fun v => Leave (ret (CReturn v)))
    (Automatic a::K) (State ((a,cl)::N) c) result ->
  builder_finish i init es z a own ret K N size.
Proof.
  intros * Ready Ow Fit Earlier. intros * End. intros * Enter Late Result Here.
  exact (returned_on_stack i init es z a Ready Ow Fit Earlier dest End own ret K N size cl tau c result
    Enter Late (proj1 Result) Here).
Qed.

Lemma wrap_refused_on_stack : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest, calling (snd z) = Some dest ->
  forall own ret K N size, invocation_before i init es a size ->
  ~ builder_finish i init es z a own ret K N size ->
  wrap_failure (slot_from (tracked_read i init a (system_refusal i a ret K N)) a)
    (fun _ => False) i init es z a own.
Proof.
  intros * Ready Ow Fit Earlier. intros * End own ret K N size Before Stay.
  intros U n F V rho d msg (prefix & base & u & Frame & EarlierMove & _ & cl & Close & _)
    Move Paid Past P _.
  assert (Changed : NativeKernelLinearMembers.moved a base V).
  { destruct EarlierMove as [old ->], Move as [fresh ->].
    exists fresh. apply NativeCxxHeapLogic.update_update. }
  destruct (Close n V Frame Changed Paid) as (fresh & Reject).
  assert (Bad : early_value (Normal (NativeUnrTableSubtractResult.diagnostic_value msg))).
  { exists (NativeKernelSubtractDiagnostic.malformed msg). split;[reflexivity|].
    exists 6%Z,msg. split;[lia|reflexivity]. }
  assert (Late : a < d).
  { destruct Past as (pre & entry & tail & out & h & _ & _ & _ & _ & View).
    exact (NativeCxxLogic.fetch_root _ _ _ _ Paid (running_below _ _ _ _ _ _ _ _ View)). }
  destruct (Reject d _ Bad) as (price & clock & answer & Time & Result & Leave).
  rewrite NativeCxxHeapLogic.update_cons_eq in Leave.
  apply Stay. refine (finished_on_stack _ _ _ _ _ Ready Ow Fit Earlier _ End
    own ret K N size fresh rho clock answer Before ltac:(lia) Result _).
  exact (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ price _ End Past Leave).
Qed.

Lemma index_refused_on_stack : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest, calling (snd z) = Some dest ->
  forall own held ret K N size H k J ty w sign parts n,
  invocation_before i init es a size ->
  factor_source (tracked_read i init a (system_refusal i a ret K N)) a own held H k J ty w sign parts ->
  index_refusal i init es z a held H k J ty w sign parts n
    (builder_finish i init es z a own ret K N size).
Proof.
  intros * Ready Ow Fit Earlier. intros * End. intros * Before
    (-> & prefix & F & M & term & count & f & key & d & cf & ms & v & t & -> & -> & Early & Frame &
      (old & Under) & _ & cl & Close & _) tau r base c result Debit Equal Kind
    (R & U & pre & (cell0 & ->) & Level & Put & _ & Returned & _).
  destruct Kind as [(err & -> & Core)|(ex & -> & Alloc)].
  2: { exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End Alloc (ex_intro _ pre Returned)). }
  set (poly := ((parts,cf)::ms,v)) in *.
  set (route := first_route poly d) in *.
  rewrite NativeUnrTablePathStep.fuel_restored in Put by (rewrite <- Debit;unfold fuel_bound;lia).
  destruct (NativeKernelLinearMembers.level_assigned _ _ _ _ Put) as [[cell Same] Restored].
  set (V := update a cell M).
  assert (Heap : U = expression_cells V d w sign poly 0 [] 0).
  { rewrite Same,NativeCxxHeapLogic.update_update,Equal,Under,NativeCxxHeapLogic.update_update.
    unfold V,expression_cells. now rewrite !NativeCxxHeapLogic.update_cons_ne by lia. }
  rewrite Heap in Returned,Restored.
  assert (Later : S d < c).
  { destruct Returned as (entry & tail & out & h & _ & _ & _ & _ & At).
    exact (running_below _ _ _ _ _ _ _ _ At _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
  assert (Fuel : NativeKernelLinear.level_at V a (Nat.pred fuel_bound)).
  { rewrite Debit. unfold expression_cells in Restored.
    now rewrite !NativeKernelLinearConstraints.level_there in Restored by lia. }
  destruct (Close count V Frame (ex_intro _ cell eq_refl) Fuel) as (fresh & Reject).
  set (answer := rejected_answer (actual i) c err).
  assert (Bad : early_value answer).
  { unfold answer,rejected_answer. destruct (refusal (actual i) err (S c)) as [ex|] eqn:Cost.
    - exact (refusal_allocation _ _ _ _ Cost).
    - now exists err. }
  destruct (Reject (after err (S c)) answer Bad) as (price & clock & reply & Time & Result & Leave).
  rewrite NativeCxxHeapLogic.update_cons_eq in Leave.
  refine (finished_on_stack _ _ _ _ _ Ready Ow Fit Earlier _ End own ret K N size fresh tau clock reply
    Before ltac:(unfold after in Time;destruct (owns_storage err);lia) Result _).
  refine (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ((copy_request err (S c) ++ []) ++ price) _ End (ex_intro _ pre Returned) _).
  refine (passage_join _ _ _ _ _ _ _ Leave).
  refine (passage_join _ _ _ _ [] _ (factor_rejected (actual i)
    (expression_cells V d w sign poly 0 [] 0) count a term ty f key d (expression_stack d F)
    w 0 route c err (prepared_exit count) Core) _).
  unfold answer,rejected_answer. destruct (refusal (actual i) err (S c)).
  - apply pass_drop. apply pass_drop. apply resting.
  - destruct route;apply pass_leave;apply pass_leave;apply resting.
Qed.

Lemma dispatch_with_step : forall (keep : slot_history) (complete : direct_continuation) (stop : Prop -> Prop) (wrapped : wrap_continuation) prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a -> first_builder_call i init es z a ->
  forall tau own, direct_step keep complete stop wrapped prefix_rows i init es z a
    (row_origin i init (List.length es) (fst (fst z)) op (src held mem)) own ->
  forall k K ty q n f idx b sf test ok bad result yes no w s parts M T ds limits G budget,
  let cv := conversion_branch test ok bad in
  (forall pre, clear_fields i init a pre ->
    variable_guard i init es z a (Linear.svarmap (NativeKernelLinearVariable.variable_registered
      (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (Normalize.rfactors w s parts))) pre) ->
  f < idx -> idx < b -> b < sf ->
  framed_site_for keep prefix_rows i init es a n k K ty w s parts ->
  factor_frame a M n f w s parts budget ty k K ->
  NativeCxxValue.path q <> [] -> Nat.pred fuel_bound = S budget ->
  NativeKernelLinearValues.key_fits (w,s,Normalize.rfactors w s parts) -> Syntax.int_ty_ok w s = true ->
  kernel_function 443 = Some (variable_method (SSeq find_stmt
    (index_code (SSeq (division_selection cv result yes no) final_index)))) ->
  after_selection_at (fun H P => NativeKernelLinear.builder_at H a ds limits G budget
    (NativeKernelLinearVariable.variable_registered (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (Normalize.rfactors w s parts)) /\ P)
    i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T ->
  forall failure : Prop, index_refusal i init es z a own M k K ty w s parts n failure ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  selection_for keep complete stop wrapped failure prefix_rows i init es z (src held mem) a own k K ty w s parts.
Proof.
  intros keep complete stop wrapped prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Path First tau own [Stop [Bounded Advance]]. intros * Variables Last KeyAt KeptAt Site Frame Proper Paid Valid Width Decl
    [_ (fuel & base & L & Layout & Low & Fresh & Debit & Cost & [(c & res & Kind & Returned) |
     (Nested & R & x & y & t & cell & d & Moved & Level & Term & Facts & Index & TypeAt & Model & anchor & Clear & Past)])] failure Finish.
  - destruct Kind as [[-> DirectCase]|Failure].
    2: { right. left. left. exact (Finish tau fuel base c res Cost
           (original_cell _ _ _ _ _ _ _ _ _ _ Layout Debit) Failure Returned). }
    destruct (index_registered_for keep stop False prefix_rows _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
      tau own k K ty n w s parts Stop Site (or_introl (conj DirectCase Variables)) fuel base c (Normal (as_index 0)) Returned)
      as [Done|Later];[now left|].
    destruct Later as (term & count & addr & key & d & M0 & cf & ms & v & F & U & b0 &
      Stack & Callback & Early & Away & Typed & ValidType & Poly & Move & Payment).
    enough (Later : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
      let poly := ((parts,cf)::ms,v) in let route := first_route poly d in
      factor_completion keep complete stop wrapped prefix_rows i init es z (src held mem) a own U count term ty addr key d F
        w s poly route (operand_amount route w cf) parts).
    { destruct Later as [Done|Next];[now left|right;left;right;split;[exact DirectCase|]].
      exists tau,term,count,addr,key,d,M0,cf,ms,v,F,U,b0.
      split;[exact Stack|]. split;[exact Callback|]. split;[exact Early|]. split;[exact Away|].
      split;[exact Typed|]. split;[exact ValidType|]. split;[exact Poly|]. split;[exact Move|].
      exact (conj Payment Next). }
    cbv zeta. unfold factor_completion.
    destruct Payment as [[_ [_ [Bad|[Pending|Charged]]]]|[(err & Bad & _)|(err & Bad & _)]];
      try contradiction;try discriminate.
    { right. now left. }
    destruct Charged as (picks & clock & prefix & last & suffix & out & saved &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ((Receipt & More) & Slot & Delivered) & Wrapped).
    pose proof (proj1 Receipt) as Served.
    specialize (Delivered parts cf ms eq_refl DirectCase).
    pose proof (fun single => conj Slot (Delivered single)) as Saved.
    destruct (first_route ((parts,cf)::ms,v) d) as [[|p ps]|] eqn:Route.
    + destruct w as [|w].
      * destruct (Advance _ _ _ _ _ _ _ _ _ Variables (Saved (or_intror (conj eq_refl eq_refl))))
          as [Done|Next];[now left|right;now right].
      * destruct (Wrapped eq_refl (Nat.neq_succ_0 _) Served) as [Bad|Back];[contradiction|].
        pose proof Back as (_ & _ & _ & _ & _ & [Pending|(Y & Changed &
          [(who & tick & msg & _ & Bad & _)|(gen & j & Pos & Limit & Save & Ended)])]).
        -- right;right. exact (conj Back (or_introl Pending)).
        -- right;right. split;[exact Back|right;left].
           exists Y,who,tick. eexists. exact (conj Changed Bad).
        -- destruct Ended as [[_ Bad]|[_ [Bad|[History Continue]]]];try contradiction.
           assert (Many : Linear.single (fst ((parts,cf)::ms,v)) (snd ((parts,cf)::ms,v)) = None).
           { enough (E : forall p d, first_route p d = Some [] -> Linear.single (fst p) (snd p) = None)
               by exact (E _ _ Route).
             intros p d' Eq. unfold first_route in Eq.
             destruct (Linear.single (fst p) (snd p));[discriminate|reflexivity]. }
           destruct (Bounded true U count F Y _ _ History Changed (Continue Many)) as [Done|Result];[now left|].
           right;right. split;[exact Back|right;right]. exists Y,j. exact (conj Changed (conj Pos (conj Limit Result))).
    + destruct (More p ps eq_refl Served) as
        (t & pos & j & k' & d' & sign & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DeliveredLoop).
      destruct (loop_on_stack keep stop wrapped _ i init es z a Ready Ow Fit Earlier _ End
        prefix_rows (src held mem) own U count F w s ((parts,cf)::ms,v) term ty addr key d Stop Slot
        (fun first Y rows x => Bounded first U count F Y rows x Slot) DeliveredLoop)
        as [Done|Next];[now left|right;now right].
    + destruct (Advance _ _ _ _ _ _ _ _ _ Variables (Saved (or_introl eq_refl)))
        as [Done|Next];[now left|right;now right].
  - destruct budget as [|r];[discriminate|].
    apply site_frame in Site.
    assert (EqFuel : fuel = S r) by congruence. subst fuel.
    destruct (selection_caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Layout Debit Moved)
      as (original & Caller & Kept).
    destruct (variable_branches _ _ _ _ _ _ Decl) as (-> & -> & -> & -> & -> & ->).
    set (H := (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: memory (frame_at a R n true)) in *.
    set (F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K).
    set (St := NativeKernelLinearVariable.variable_registered (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (Normalize.rfactors w s parts)) in *.
    set (cont := after_selected a (borrowed ty q) n f final_index idx).
    destruct (nested_in_run anchor i init es z tau own F H d a 0 (at_cell idx) (at_cell f) (at_cell (S n))
      (RClass 9%positive) ty q b (at_cell sf) variable_kind None definition_test definition_error SSkip
      definition_test definition_error SSkip (fun env => run_statement variable_kind None env SSkip cont)
      (fun v => Leave (Leave (index_exit Return n v))) w s parts ds limits G r St _
      End Proper Model Term Facts Index ltac:(unfold fits_index;cbn;lia) TypeAt Nested Past)
      as (cl & Look & Apart & New & Entered).
    set (p := prim_at (at_cell b) (generation cl)) in *.
    set (P := (d,Cell 0 (VPtr (Some p))) :: H) in *.
    set (J' := Automatic d :: F).
    set (resume := fun nested => definition_resume nested a ty q Return n f idx b sf d).
    assert (Below : NativeCxxLogic.below d H).
    { destruct Past as (z0 & post & out & h0 & _ & _ & _ & _ & Seen).
      exact (running_below _ _ _ _ _ _ _ _ Seen). }
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Term Below) as Before.
    change (b < d) in Before.
    assert (Early : a < d) by lia.
    enough (Later : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
      failure \/
      applied_with failure i init es z own a k K ty original n p resume J' P d w s parts ds limits G r St).
    { destruct Later as [Done|[Refused|Active]];[now left|right;left;now left|right;right].
      exists q,n,f,idx,b,sf,ds,limits,G,r,original,R,x,y,t,cell,d,cl.
      split;[exact Site|]. split;[exact Caller|]. split;[exact Valid|]. split;[exact Width|].
      split;[exact Paid|]. split;[exact Low|]. split;[exact Kept|]. split;[exact Level|].
      split;[exact Index|]. split;[exact Look|]. split;[exact Apart|]. split;[exact New|exact Active]. }
    assert (After : forall which V, NativeKernelLinearMembers.moved a P V -> NativeKernelLinear.level_at V a (S r) ->
      failed_definition i init es z own (resume which) J' V ->
      failure).
    { intros which V MovedP Restored Failed.
      destruct (failed_after_insert i init es z a own k K (S r) original ty w s parts q n f idx b sf x y t cell R d
        (Cell 0 (VPtr (Some p))) which V _ Ow Fit End Low ltac:(lia) Last KeyAt KeptAt Early
        Caller Kept MovedP Restored Failed) as (picks & c & answer & Kind & Returned).
      refine (Finish picks (S r) original c answer Paid _ Kind Returned).
      intro cl0. rewrite <- (original_cell _ _ _ _ _ _ _ _ _ _ Layout Debit cl0).
      destruct Moved as [old Found]. destruct Kept as [new Eq].
      rewrite <- (NativeCxxHeapLogic.update_update a cl0 new original),<- Eq,Found.
      apply NativeCxxHeapLogic.update_update. }
    pose proof (fun which => After which P (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ New)
      (proj1 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ New)))) as Failure.
    pose proof (selected_operands w s parts) as Inputs.
    unfold applied_with.
    destruct (branch w s parts) as [|u|o u v];[contradiction| |].
    + assert (Good : NativeKernelTrees.term_fits u).
      { destruct Frame as (_ & _ & Terms & _). rewrite Inputs in Terms.
        cbn [every NativeKernelTrees.term_fits] in Terms. exact (proj1 (proj2 (proj2 (proj1 Terms)))). }
      destruct (operand_in_run anchor i init es z tau own a 0 p (resume false) J' P (S (conversion_clock d)) w s u
        ds limits G r St _ Ow Fit End New ltac:(unfold conversion_clock;lia) Apart Good Clear Entered)
        as [Failed|Read].
      * right. left. exact (Failure false Failed).
      * assert (Enough : exists fuel, Nat.pred r = S fuel).
        { revert Paid. generalize r. intros [|[|remaining]] Paid;[discriminate|discriminate|now exists remaining]. }
        assert (Resume : forall choicesRet URet eRet,
          equality_returned i init es z choicesRet own a P (resume false) J' ds limits G r URet 0 eRet ->
          row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
          conversion_paid_for failure i init es z a own k K ty w s parts ds limits G r original n P (resume false) J'
            choicesRet URet eRet).
        { intros choicesRet URet eRet DoneRet. pose proof DoneRet as ReturnedEq.
          destruct DoneRet as (preRet & QRet & cRet & replyRet & VRet & BackRet & MovedRet & BuiltRet & [[-> ->]|[-> _]]).
          - assert (Resumed : resumed_index i init es z a choicesRet own k K (S r) original ty w s parts
              ds limits G n (Linear.equal URet (Linear.evar 0) eRet) preRet (S cRet)).
            { refine (defined_after_insert i init es z a own k K (S r) original ty w s parts q n f idx b sf x y t cell R d
                (Cell 0 (VPtr (Some p))) false QRet _ ds limits G _ choicesRet preRet cRet Ow Fit End Low ltac:(lia)
                Last KeyAt KeptAt Early _ Caller Kept Index MovedRet BuiltRet BackRet).
              rewrite <- Paid. apply Nat.le_pred_l. }
            destruct (resume_coefficient i init es z Ready Ow Fit Earlier Prior rho held mem op J End
              a choicesRet own k K (S r) original ty w s parts ds limits G n _ preRet (S cRet)
              (proj1 Site) Resumed) as [Now|Continues];[now left|right].
            split;[exact ReturnedEq|]. right. exists preRet,QRet,cRet.
            exact (conj BackRet (conj MovedRet (conj BuiltRet (conj Resumed Continues)))).
          - right. split;[exact ReturnedEq|]. left. refine (After false QRet MovedRet (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ BuiltRet) _).
            exists choicesRet,cRet,(Normal comparison_error).
            split;[left|exact (ex_intro _ preRet BackRet)].
            exists (NativeKernelSubtractDiagnostic.malformed NativeUnrTableSubtractText.constant_message).
            split;[reflexivity|]. exists 6%Z,NativeUnrTableSubtractText.constant_message.
            split;[lia|reflexivity]. }
        destruct (recursive_operand_with _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
          own 0 p (resume false) J' P (S (conversion_clock d)) w s u ds limits G r St
          New ltac:(unfold conversion_clock;lia) ltac:(destruct w;reflexivity) Read Enough
          (fun pre Preserved => initial_guard i init es z a Ready Ow Fit Earlier Prior pre (Linear.svarmap St)
            Preserved (Variables pre Preserved) (Linear.sdivs St) ltac:(unfold St;destruct w;reflexivity))
          _ Resume
          (fun P => P) (fun _ WithBounds => WithBounds ltac:(unfold fits_index;cbn;lia) Width ltac:(destruct w;reflexivity)))
          as [Done|[Failed|Next]];[now left| |do 2 right;split;[unfold fits_index;cbn;lia|];split;[destruct w;change (fits_index 1);unfold fits_index;cbn;lia|exact Next]].
        right. left. exact (Failure false Failed).
    + destruct Inputs as [Shape Ops].
      assert (Both : NativeKernelTrees.term_fits u /\ NativeKernelTrees.term_fits v).
      { destruct Frame as (_ & _ & Terms & _). rewrite Shape in Terms.
        cbn [every NativeKernelTrees.term_fits] in Terms.
        destruct Terms as [[_ [_ [X [Y _]]]] _]. exact (conj X Y). }
      assert (AtTime : a < selector_clock d o) by (destruct Ops as [->| ->]; unfold selector_clock;cbn;lia).
      destruct (quotient_in_run anchor i init es z tau own a p (resume true) J' P (selector_clock d o) o w s u v
        ds limits G r St _ First End New AtTime ltac:(destruct w;reflexivity) Width (proj1 Both) (proj2 Both) Entered) as [(who & clk & err & Kind & Failed)|Requested].
      { exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End Kind Failed). }
      destruct (division_operand_in_run _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
        anchor tau own p (resume true) J' P (selector_clock d o) w s u v ds limits G r St New AtTime Clear Variables Requested)
        as [Done|[Next Header]];[now left|].
      destruct r as [|r];[discriminate|].
      assert (Point : fetch P p = Some (NativeKernelLinear.enc_prim o w s [u;v])).
      { rewrite Shape in Term.
        exact (proj2 (proj2 (NativeUnrTablePathOutcome.pointed_builder H d a b cl ds limits G
          (S (S r)) St o w s [u;v] Below Model Term Look))). }
      assert (Time : root p < selector_clock d o).
      { change (b < selector_clock d o). destruct Ops as [->| ->];unfold selector_clock;cbn;lia. }
      pose proof (quotient_render_in_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End AtTime Apart Time New Point ltac:(destruct w;reflexivity) Next) as Render.
      destruct (quotient_in_context _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
        own p (resume true) J' P (selector_clock d o) w s u v ds limits G r St AtTime
        (quotient_fits _ _ _ _ Width (proj1 Both) (proj2 Both)) New Render)
        as [Done|Progress].
      * now left.
      * assert (Room : fits_index (List.length (Linear.svars St))).
        { change (List.length (Linear.svars St)) with (List.length (Linear.svars
            (NativeKernelLinearVariable.variable_registered (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (Normalize.rfactors w s parts)))).
          replace (List.length (Linear.svars (NativeKernelLinearVariable.variable_registered
            (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (Normalize.rfactors w s parts)))) with 1 by (destruct w;reflexivity).
          unfold fits_index;cbn;lia. }
        destruct (indexed_quotient_in_run _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
          own p (resume true) J' P (selector_clock d o) w s u v ds limits G r St AtTime
          (quotient_fits _ _ _ _ Width (proj1 Both) (proj2 Both)) New Width Room Progress)
          as [Done|Advanced].
        -- now left.
        -- destruct (initial_terms_frame prefix_rows i init es a n k K ty w s parts original R f t idx y b x sf cell d
             (Cell 0 (VPtr (Some p))) Site Caller Kept Fresh Last KeyAt KeptAt Before)
             as (h & stack & Birth & EarlyH & Old & Read).
           assert (Young : S h < selector_clock d o) by
             (destruct Ops as [->| ->];unfold selector_clock;cbn;lia).
           destruct (limited_quotient_in_run i init es z a Ready Ow Fit Earlier Prior rho held mem op J End
             own p (resume true) J' P (selector_clock d o) w s u v ds limits G r St h stack
             Birth EarlyH Young Apart Time Read New Width Room Advanced)
             as [Done|[(V & Changed & Restored & Failed)|Bounds]].
           ++ now left.
           ++ right. left. exact (After true _ Changed Restored Failed).
           ++ destruct r as [|r];[discriminate|].
              destruct (complete_quotient_in_run i init es z a Ready Ow Fit Earlier Prior rho held mem op J
                End Path own p (resume true) J' P (selector_clock d o) w s u v ds limits G r St h AtTime New
                ltac:(destruct w;reflexivity) Header Width (proj1 Both) (proj2 Both) Bounds)
                as [Done|Back].
              ** now left.
              ** enough (Rest : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/

                   (exists V, NativeKernelLinearMembers.moved a P V /\
                     NativeKernelLinear.level_at V a (S (S (S r))) /\
                     failed_definition i init es z own (resume true) J' V) \/
                   (prior_tree i init es h /\ previous_write i init es) \/ pending_expression i init es z \/
                   completed_quotient i init es z own a p (resume true) J' P
                     (selector_clock d o) w s u v ds limits G r St /\
                   remainder_start i init es z own a p (resume true) J' P
                     (selector_clock d o) w s u v ds limits G r St /\
                   dividend_read i init es z own a p (resume true) J' P
                     (selector_clock d o) w s u v ds limits G r St).
                 { destruct Rest as [Done|[(V & Changed & Restored & Failed)|Rest]].
                   - now left.
        - right. left. exact (After true _ Changed Restored Failed).
                   - right. right. split;[exact Render|]. split;[exact Progress|]. split;[exact Advanced|].
                     exists h,stack. exact (conj Birth (conj EarlyH (conj Old (conj Read (conj Bounds Rest))))). }
                 destruct Back as [Lost|[Pending|Completed]];[do 2 right;now left|do 3 right;now left|].
                 destruct (remainder_in_run i init es z own a p (resume true) J' P (selector_clock d o)
                   w s u v ds limits G r St o _ End AtTime Apart Time New Point Width
                   (proj1 Both) (proj2 Both) Completed) as [Failed|Call];[do 1 right;now left|].
                 assert (Space : fits_index (List.length (Linear.svars (fst (quotient_choice St w s u v))))).
                 { unfold quotient_choice,variable_choice. cbv zeta.
                   destruct (Linear.find_var _ _ _ _);[exact Room|].
                   destruct w;change (fits_index 2);unfold fits_index;cbn;lia. }
                 destruct (dividend_in_run i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
                   own p (resume true) J' P (selector_clock d o) o w s u v ds limits G r St h stack
                   Birth EarlyH Young Apart Time Read New Point ltac:(destruct w;reflexivity)
                   Header Space Width (proj1 Both) (proj2 Both) Call)
                   as [Done|[Lost|[Pending|[Failed|Dividend]]]].
                 1: now left.
                 1: do 2 right;now left.
                 1: do 3 right;now left.
                 1: do 1 right;now left.
                 destruct (recursive_dividend_in_run _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
                   own p (resume true) J' P (selector_clock d o) w s u v ds limits G r St
                   New AtTime Apart ltac:(destruct w;reflexivity) (proj1 Valid) (proj1 Both) Dividend)
                   as [Done|[Failed|ReadNext]];[now left|do 1 right;now left|].
                 do 4 right. exact (conj Completed (conj Call ReadNext)).
Qed.

Lemma dispatch_using : forall prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a -> first_builder_call i init es z a ->
  forall tau own k K ty q n f idx b sf test ok bad result yes no w s parts M T ds limits G budget,
  let cv := conversion_branch test ok bad in
  (forall pre, clear_fields i init a pre ->
    variable_guard i init es z a (Linear.svarmap (NativeKernelLinearVariable.variable_registered
      (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (Normalize.rfactors w s parts))) pre) ->
  f < idx -> idx < b -> b < sf ->
  framed_site prefix_rows i init es a n k K ty w s parts ->
  factor_frame a M n f w s parts budget ty k K ->
  NativeCxxValue.path q <> [] -> Nat.pred fuel_bound = S budget ->
  NativeKernelLinearValues.key_fits (w,s,Normalize.rfactors w s parts) -> Syntax.int_ty_ok w s = true ->
  kernel_function 443 = Some (variable_method (SSeq find_stmt
    (index_code (SSeq (division_selection cv result yes no) final_index)))) ->
  after_selection_at (fun H P => NativeKernelLinear.builder_at H a ds limits G budget
    (NativeKernelLinearVariable.variable_registered (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (Normalize.rfactors w s parts)) /\ P)
    i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T ->
  forall failure : Prop, index_refusal i init es z a own M k K ty w s parts n failure ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  selection_with failure prefix_rows i init es z (src held mem) a own k K ty w s parts.
Proof.
  intros cs i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path First.
  intros tau own. refine (dispatch_with_step (fun _ _ _ => True) (direct_saved cs i init es z a) (fun P => P) (saved_factor_caller i init es z a)
    cs i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path First tau own _).
  split;[unfold wrap_failure;intros;assumption|]. split;[intros;now right|].
  intros s U count F w poly route amount parts _ [_ Saved]. now right.
Qed.

Lemma dispatch_in_run : forall prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a -> first_builder_call i init es z a ->
  forall tau own k K ty q n f idx b sf test ok bad result yes no w s parts M T ds limits G budget,
  let cv := conversion_branch test ok bad in
  (forall pre, clear_fields i init a pre ->
    variable_guard i init es z a (Linear.svarmap (NativeKernelLinearVariable.variable_registered
      (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (Normalize.rfactors w s parts))) pre) ->
  f < idx -> idx < b -> b < sf ->
  framed_site prefix_rows i init es a n k K ty w s parts ->
  factor_frame a M n f w s parts budget ty k K ->
  NativeCxxValue.path q <> [] -> Nat.pred fuel_bound = S budget ->
  NativeKernelLinearValues.key_fits (w,s,Normalize.rfactors w s parts) -> Syntax.int_ty_ok w s = true ->
  kernel_function 443 = Some (variable_method (SSeq find_stmt
    (index_code (SSeq (division_selection cv result yes no) final_index)))) ->
  after_selection_at (fun H P => NativeKernelLinear.builder_at H a ds limits G budget
    (NativeKernelLinearVariable.variable_registered (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (Normalize.rfactors w s parts)) /\ P)
    i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  dispatched_selection prefix_rows i init es z (src held mem) a own k K ty w s parts.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Path First. intros * Variables
    Last KeyAt KeptAt Site Frame Proper Paid Valid Width Decl Selected.
  refine (dispatch_using prefix_rows i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path First
    tau own k K ty q n f idx b sf test ok bad result yes no w s parts M T ds limits G budget
    Variables Last KeyAt KeptAt Site Frame Proper Paid Valid Width Decl Selected _ _).
  intros picks cost original c answer _ _ Failure Returned.
  exact (index_failure_in_run _ _ _ _ _ Ready Ow Fit Earlier _ End
    _ _ _ _ _ _ _ _ _ _ _ _ _ Failure Returned).
Qed.

Definition expression_dispatch i init es z s a cs :=
  (after_literal cs i init es z a /\ literal_caller cs i init es z a) \/ after_dispatch cs i init es z s a.

Definition dispatch_for (keep : slot_history) (complete : direct_continuation) (stop : Prop -> Prop) (wrapped : wrap_continuation) (finish : Prop) (failure : (nat -> bool) -> (rv -> command) -> list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop) i init es z s a cs :=
  finish \/
  registration_result (fun _ own k K ty w sign parts => factor_birth i init es a K /\
    selection_for keep complete stop wrapped (failure own k K ty w sign parts) cs i init es z s a own k K ty w sign parts) i init es z a.

Definition dispatch_to (finish : Prop) (failure : (nat -> bool) -> (rv -> command) -> list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop) i init es z s a cs :=
  dispatch_for (fun _ _ _ => True) (direct_saved cs i init es z a) (fun P => P) (saved_factor_caller i init es z a) finish failure i init es z s a cs.

Definition dispatched_with (failure : (nat -> bool) -> (rv -> command) -> list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop) i init es z s a cs :=
  dispatch_to (after_literal cs i init es z a /\ literal_caller cs i init es z a) failure i init es z s a cs.

Lemma dispatch_to_caller_with : forall (keep : slot_history) (complete : direct_continuation) (stop : Prop -> Prop) (wrapped : wrap_continuation) i init es r b site u tau cmd K own h a,
  let p := at_host i tau own h cmd K in let s := src own h in
  let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> calling (snd z) = Some p ->
  declaration_path i init es z s a -> first_builder_call i init es z a ->
  forall cs (carry : (nat -> bool) -> NativeCxxLogic.heap -> nat -> (rv -> command) -> list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop)
    (failure : (nat -> bool) -> (rv -> command) -> list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop),
  (forall held M n k J ty w sign parts, carry held M n k J ty w sign parts ->
    direct_step keep complete stop wrapped cs i init es z a (row_origin i init (List.length es) (fst r) cmd s) held) ->
  (forall held M n k J ty w sign parts, carry held M n k J ty w sign parts ->
    framed_site_for keep cs i init es a n k J ty w sign parts /\
    index_refusal i init es z a held M k J ty w sign parts n (failure held k J ty w sign parts)) ->
  forall start finish : Prop,
  (start -> row_origin i init (List.length es) (fst r) cmd s \/ finish) ->
  start \/ (exists suffix, factor_at_using cs carry i init es z a suffix) ->
  row_origin i init (List.length es) (fst r) cmd s \/ dispatch_for keep complete stop wrapped finish failure i init es z s a cs.
Proof.
  intros keep complete stop wrapped. intros * Ready Ow Fit Earlier Prior Current Path Call cs carry failure Advance Keep start finish LiteralAt Next.
  destruct Next as [Literal|([|j tail] & Find)].
  - destruct (LiteralAt Literal) as [Done|Later];[now left|right;now left].
  - left. refine (first_variable_origin cs i init es z a Ready Ow Fit Earlier Prior
      r b site u tau cmd K own h eq_refl Path (framed_site cs i init es a) _).
    exact (factor_weaken _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ _ site => site_frame _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (Keep _ _ _ _ _ _ _ _ _ site))) Find).
  - destruct (variable_find_using cs i init es z a Ready Ow Fit Earlier Prior
      r b site u tau cmd K own h j tail eq_refl Current Path carry Find) as [Done|Miss];[now left|].
    pose proof (registration_birth _ _ _ _ _ _ Ready Ow Fit Earlier Prior carry
      (fun _ _ _ _ _ _ _ _ _ site => site_frame _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (Keep _ _ _ _ _ _ _ _ _ site))) Miss) as Framed.
    refine (or_ind (fun Done => or_introl Done) (fun Later => or_intror (or_intror Later))
      (registration_using cs i init es z a Ready Ow Fit Earlier Prior
      r b site u tau cmd K own h eq_refl Current Path Call
      (fun held M n k J ty w sign parts => carry held M n k J ty w sign parts /\ factor_birth i init es a J)
      (fun _ held k J ty w sign parts => factor_birth i init es a J /\
        selection_for keep complete stop wrapped (failure held k J ty w sign parts) cs i init es z s a held k J ty w sign parts)
      _ Framed)).
    intros rho held k J ty q n f idx b' d test ok bad result yes no w sign parts M T ds limits G budget
      cv Variables Last KeyAt KeptAt [Seen Birth] Frame Proper Paid Valid Width Decl Selected.
    destruct (Keep _ _ _ _ _ _ _ _ _ Seen) as [Site Fail].
    destruct (dispatch_with_step keep complete stop wrapped cs i init es z a Ready Ow Fit Earlier Prior tau own h cmd K Current Path Call
      rho held (Advance _ _ _ _ _ _ _ _ _ Seen) k J ty q n f idx b' d test ok bad result yes no w sign parts M T ds limits G budget
      Variables Last KeyAt KeptAt Site Frame Proper Paid Valid Width Decl Selected _ Fail)
      as [Done|Advanced];[now left|right;exact (conj Birth Advanced)].
Qed.

Lemma dispatch_to_caller : forall i init es r b site u tau cmd K own h a,
  let p := at_host i tau own h cmd K in let s := src own h in
  let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> calling (snd z) = Some p ->
  declaration_path i init es z s a -> first_builder_call i init es z a ->
  forall cs (carry : (nat -> bool) -> NativeCxxLogic.heap -> nat -> (rv -> command) -> list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop)
    (failure : (nat -> bool) -> (rv -> command) -> list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop),
  (forall held M n k J ty w sign parts, carry held M n k J ty w sign parts ->
    framed_site cs i init es a n k J ty w sign parts /\
    index_refusal i init es z a held M k J ty w sign parts n (failure held k J ty w sign parts)) ->
  forall start finish : Prop,
  (start -> row_origin i init (List.length es) (fst r) cmd s \/ finish) ->
  start \/ (exists suffix, factor_at_using cs carry i init es z a suffix) ->
  row_origin i init (List.length es) (fst r) cmd s \/ dispatch_to finish failure i init es z s a cs.
Proof.
  intros i init es r b site u tau cmd K own h a p s z Ready Ow Fit Earlier Prior Current Path Call cs carry failure.
  refine (dispatch_to_caller_with (fun _ _ _ => True) (direct_saved cs i init es z a) (fun P => P) (saved_factor_caller i init es z a)
    i init es r b site u tau cmd K own h a Ready Ow Fit Earlier Prior Current Path Call cs carry failure _).
  intros who M n k J ty w0 s0 ts Seen.
  split;[unfold wrap_failure;intros;assumption|]. split;[intros;now right|].
  intros sign U count F w poly route amount parts _ [_ Saved]. now right.
Qed.

Lemma dispatch_polynomial : forall i init es r b site u tau cmd K own h a,
  let p := at_host i tau own h cmd K in let s := src own h in
  let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> calling (snd z) = Some p ->
  declaration_path i init es z s a -> first_builder_call i init es z a ->
  forall cs (carry : (nat -> bool) -> NativeCxxLogic.heap -> nat -> (rv -> command) -> list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop)
    (failure : (nat -> bool) -> (rv -> command) -> list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop),
  (forall held M n k J ty w sign parts, carry held M n k J ty w sign parts ->
    framed_site cs i init es a n k J ty w sign parts /\
    index_refusal i init es z a held M k J ty w sign parts n (failure held k J ty w sign parts)) ->
  literal_request cs i init es z a \/ (exists suffix, factor_at_using cs carry i init es z a suffix) ->
  row_origin i init (List.length es) (fst r) cmd s \/ dispatched_with failure i init es z s a cs.
Proof.
  intros * Ready Ow Fit Earlier Prior Current Path Call cs carry failure Keep.
  refine (dispatch_to_caller i init es r b site u tau cmd K own h a Ready Ow Fit Earlier Prior
    Current Path Call cs carry failure Keep _ _ _).
  intro Literal. destruct (literal_in_run cs _ _ _ _ _ Ready Ow Fit Earlier Prior tau own h cmd K Current Literal)
    as [Done|Later];[now left|].
  right. split;[exact Later|]. exact (literal_to_caller cs _ _ _ _ _ Ready Ow Fit Earlier Prior p Current Later).
Qed.

Lemma polynomial_dispatch : forall i init es r b site u tau cmd K own h a,
  let p := at_host i tau own h cmd K in let s := src own h in
  let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> calling (snd z) = Some p ->
  declaration_path i init es z s a -> first_builder_call i init es z a ->
  forall cs, polynomial_request i init es z a cs ->
  row_origin i init (List.length es) (fst r) cmd s \/ expression_dispatch i init es z s a cs.
Proof.
  intros * Ready Ow Fit Earlier Prior Current Path Call cs.
  refine (dispatch_polynomial i init es r b site u tau cmd K own h a Ready Ow Fit Earlier Prior
    Current Path Call cs (fun _ _ => framed_site cs i init es a) (rejected_factor i init es z a) _).
  intros held M n k J ty w sign parts Site. split;[exact Site|].
  intros picks cost original c answer _ _ Failure Returned.
  exact (index_failure_in_run _ _ _ _ _ Ready Ow Fit Earlier _ Current
    _ _ _ _ _ _ _ _ _ _ _ _ _ Failure Returned).
Qed.

Definition open_expression i init es z s a :=
  dispatched_with (fun _ _ _ _ _ _ _ => False) i init es z s a.

(* The command at the head of the outstanding suffix decides this
   case. Once insert has run, the physical reply, the restored frame
   and the cache receipt must all belong to that insert. *)
From CppL Require NativeUnrTableBuildFactCompare.

Lemma expected_installed : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest pre choices own a p n d K R c rows x,
  calling (snd z) = Some dest ->
  result_at pre i init es z choices own (boolean_reply a p n d) K (State R c)
    (Normal (NativeUnrTableSubtractText.successful rows x)) ->
  installed_operand i init es 0 (S c) (enc_expression [] 0).
Proof.
  intros * Ready Ow Fit Earlier. intros * End At.
  destruct (opened_terms i init es z Ready Ow Fit Earlier dest pre choices own
    (boolean_reply a p n d) K R c rows x c End At) as [Declared Fresh].
  { eexists. eexists. eexists. eexists. split;[reflexivity|].
    apply seen_pass_begin. cbn [born memory next].
    expose_operand. eapply seen_pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
    expose_operand. apply seen_resting. }
  destruct (Declared c [] eq_refl) as
    (start & data & site & tau & who & h & F & k & y & post & Cut & Beg & Step & Clock & _).
  exists start,data,site,tau,who,h,k,F,(BeginCell (enc_expression [] 0) :: post).
  split;[exact Cut|]. split;[exact Beg|]. split;[exact Clock|].
  assert (Empty : detached (fst data) = Leaf).
  { destruct (detached (fst data)) eqn:Shape;[reflexivity|].
    exfalso. apply Fresh. exists start,post,data,site,tau,who,h,F,k.
    split;[exact Cut|]. split;[exact Beg|]. split;[exact Clock|]. rewrite Shape. discriminate. }
  unfold installed_count. cbn [expression enc_expression]. split;[reflexivity|].
  unfold detached in Empty. destruct (outgoing (fst data));[subst;reflexivity|now split].
Qed.

(* The only write between taking the returned value and starting the
   scalar copy sets the comparison constant. The returned operand
   consumes its tree before this copy can claim a header. *)
Lemma boolean_copy_ready : forall i init es z dest choices own a arg n d K R c x bit call pre g H cs,
  let p := copy_place true c in let q := at_cell (S c) in
  let M := expected_heap (NativeUnrTableBuildText.held_sub c [] x R) (S c) bit in
  let clock := S (S (S c)) in let J := Automatic (S c)::Automatic c::K in
  let v := NativeUnrTablePathConverted.operand_box true (enc_expression [] x) in
  let start := boolean_reply a arg n d (RVal v) in
  calling (snd z) = Some dest -> a < c ->
  lookup a R = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) ->
  result_at pre i init es z choices own (boolean_reply a arg n d) K (State R c) (Normal (RVal v)) ->
  opening_trace (actual i) [ChangeCell false (NativeUnrTableSubtractText.constant_field q)
      (V_wide (expected_bit bit))] (Running start K (State R c))
    (Running (NativeUnrTableBuildFactCompare.compare_operands false a p q call) J (State M clock)) ->
  installed_operand i init es 0 (S clock) (enc_expression [] x).
Proof.
  intros * End Early Get ([data point] & post & site & h & Cut & Beg & Rest & Here & At) SetBit.
  assert (Builder : lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs))).
  { unfold M,expected_heap,NativeUnrTableBuildText.held_sub.
    now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  assert (Left : fetch M p = Some (enc_expression [] x)).
  { unfold M,expected_heap. rewrite NativeCxxLogic.fetch_there by (change (c <> S c);lia).
    exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
  assert (Right : fetch M q = Some (enc_expression [] (expected_bit bit)))
    by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  set (first := first_comparison a p q).
  set (ret := comparison_return a p q clock).
  set (F := NativeUnrTableSubtractText.result_stack clock first (Caller call :: J)).
  set (L := NativeUnrTableScaleText.factor_memory clock 0 M).
  assert (Compare : opening_trace (actual i) []
    (Running (NativeUnrTableBuildFactCompare.compare_operands false a p q call) J (State M clock))
    (Running (Invoke 462 [RLoc p; RLoc q] ret) F (State L (S clock)))).
  { refine (seen_passage_join NativeUnrTableSubtractReference.ask_event NativeUnrTableSubtractReference.write_event
      (actual i) [] _ _ [] _ _
      (NativeUnrTablePathBeforeText.before_open (actual i) M clock a p q [] [] x (expected_bit bit)
        (RVal (VInt (KI 32) 0)) (KI 32) 0 first (Caller call :: J) Left Right eq_refl
        ltac:(unfold fits_wide;lia))).
    nested_call. expose_source.
    eapply (seen_pass_peek NativeUnrTableSubtractReference.ask_event NativeUnrTableSubtractReference.write_event);
      [exact Left|reflexivity|expose_source].
    eapply (seen_pass_peek NativeUnrTableSubtractReference.ask_event NativeUnrTableSubtractReference.write_event);
      [exact Right|reflexivity|expose_source].
    eapply (seen_pass_peek NativeUnrTableSubtractReference.ask_event NativeUnrTableSubtractReference.write_event);
      [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Builder)|reflexivity|].
    apply (seen_resting NativeUnrTableSubtractReference.ask_event NativeUnrTableSubtractReference.write_event). }
  assert (ReadP : fetch L p = Some (enc_expression [] x)).
  { unfold L,NativeUnrTableScaleText.factor_memory. now rewrite NativeCxxLogic.fetch_there by (change (c <> clock);lia). }
  assert (ReadQ : fetch L q = Some (enc_expression [] (expected_bit bit))).
  { unfold L,NativeUnrTableScaleText.factor_memory. now rewrite NativeCxxLogic.fetch_there by (change (S c <> clock);lia). }
  destruct (NativeUnrTableSubtractText.subtract_read (actual i) L (S clock) p q [] [] x (expected_bit bit)
    ret F ReadP ReadQ) as (k & take & Enter & Loaded & _).
  set (mid := Begin (enc_expression [] x) take).
  assert (LoadCopy : opening_trace (actual i) []
      (Running (Load p k) (Caller ret :: F) (State L (S clock)))
      (Running mid (Caller ret :: F) (State L (S clock)))).
  { eapply (seen_pass_load NativeUnrTableSubtractReference.ask_event NativeUnrTableSubtractReference.write_event);
      [exact ReadP|reflexivity|reflexivity|]. rewrite Loaded.
    apply (seen_resting NativeUnrTableSubtractReference.ask_event NativeUnrTableSubtractReference.write_event). }
  pose proof (seen_passage_join _ _ _ _ _ _ _ _ SetBit
    (seen_passage_join _ _ _ _ _ _ _ _ Compare
      (seen_passage_join _ _ _ _ _ _ _ _ Enter LoadCopy))) as Trace.
  destruct (Trace (turn (actual i))) as (front & Steps & Cost).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Steps
    by (generalize (actual i);intros [];reflexivity).
  change (point = (A.outside false site (at_host i choices own h start K),0)) in Here. subst point.
  change (client_at i (at_host i choices own h start K) (choices,Running start K (State R c))) in At.
  destruct (NativeUnrTableScaleReturn.traced_client i choices own h start K R c front mid (Caller ret :: F)
    L (S clock) At (before_give_client _ _ _ _ Steps)) as (live & Walk & Seen).
  destruct (client_prefix _ _ _ Walk data site post z dest Rest End) as (r & tail & Split & Prefix & _).
  assert (Clock : next (client live) = S clock).
  { rewrite <- (NativeUnrBufferHost.view_next own live). change (next (src own live) = S clock).
    rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen). reflexivity. }
  exists (pre ++ front),r,site,choices,own,live,take,(Caller ret :: F),tail.
  split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Prefix)|]. split;[exact Clock|].
  assert (NoTree : outgoing (fst r) = None).
  { destruct At as ((_ & Visible) & (_ & _ & _ & Tags) & _).
    destruct (replayed _ _ _ _ Steps I choices own h Visible Tags) as (raw & Flow & _).
    unfold start in Prefix,Flow.
    refine (opened_after_scalars i choices own h K _ data site front _ _ v
      (NativeCxxValue.member (extend 0 (at_cell (next (client h))) PSome) F_terms)
      true Prefix Flow _ _ eq_refl).
    - unfold NativeUnrTableSubtractReference.effects. rewrite Cost. constructor;[exact I|constructor].
    - intros ->. discriminate Cost. }
  unfold installed_count. cbn [expression enc_expression]. split;[reflexivity|].
  rewrite NoTree. now split.
Qed.

Definition boolean_scan i init es z choices own a K M clock call pre c rows x :=
  let p := copy_place true c in let q := at_cell (S c) in
  let first := first_comparison a p q in
  match rows with
  | [] =>
      let ret := comparison_return a p q clock in
      let F := NativeUnrTableSubtractText.result_stack clock first (Caller call :: K) in
      let L := NativeUnrTableScaleText.factor_memory clock 0 M in
      let d := S clock in
      let cmd := NativeUnrTableSubtractText.terms_range d p q (subtraction_return d p q) in
      read_result pre i init es z choices own (fun _ => cmd)
        (Automatic d :: Caller ret :: F) (State (subtotal d L 0 [] x) (S d)) (Normal (RVal VUnit))
  | _ :: _ => ordered_scan_at true first i init es z choices own a K M clock call pre c 0 rows x q []
  end.

Lemma boolean_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest choices own a K R c rows x bit call pre ds limits G U,
  let p := copy_place true c in let q := at_cell (S c) in
  let M := expected_heap (NativeUnrTableBuildText.held_sub c rows x R) (S c) bit in
  let clock := S (S (S c)) in
  calling (snd z) = Some dest -> a < c ->
  NativeKernelLinear.builder_at R a ds limits G fuel_bound U ->
  result_at pre i init es z choices own (fun _ => NativeUnrTableBuildFactCompare.compare_operands false a p q call)
    K (State M clock) (Normal (RVal VUnit)) ->
  boolean_scan i init es z choices own a K M clock call pre c rows x.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Early Model At.
  destruct (NativeUnrTablePathEqualityCall.builder_arranged _ _ _ _ _ _ _ Model) as (g & H & cs & Get).
  assert (Builder : lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs))).
  { unfold M,expected_heap,NativeUnrTableBuildText.held_sub.
    now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  assert (CellAt : lookup c M = Some (Cell 0 (copy_object true rows x))).
  { unfold M,expected_heap. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _). }
  assert (Left : fetch M p = Some (enc_expression rows x)).
  { unfold M,expected_heap. rewrite NativeCxxLogic.fetch_there by (change (c <> S c);lia).
    exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
  assert (Right : fetch M q = Some (enc_expression [] (expected_bit bit)))
    by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  pose proof (NativeUnrTablePathEqualityText.equality_enter (actual i) M clock a p q rows [] x
    (expected_bit bit) call K g H cs Builder Left Right) as Equal.
  destruct rows as [|row rest].
  2: { exact (enter_comparison_at true i init es z Ready Ow Fit Earlier Prior dest choices own a K M clock
         call pre c 0 (row::rest) x q [] (expected_bit bit) (first_comparison a p q) _ K
         End At Equal CellAt Left Right eq_refl). }
  set (first := first_comparison a p q).
  set (ret := comparison_return a p q clock).
  set (F := NativeUnrTableSubtractText.result_stack clock first (Caller call :: K)).
  set (L := NativeUnrTableScaleText.factor_memory clock 0 M).
  pose proof (NativeUnrTablePathBeforeText.before_start (actual i) M clock a p q [] [] x (expected_bit bit)
    (RVal (VInt (KI 32) 0)) (KI 32) 0 first (Caller call :: K) Left Right eq_refl
    ltac:(unfold fits_wide;lia)) as Start.
  assert (ReadP : fetch L p = Some (enc_expression [] x)).
  { unfold L,NativeUnrTableScaleText.factor_memory. now rewrite NativeCxxLogic.fetch_there by (change (c <> clock);lia). }
  assert (ReadQ : fetch L q = Some (enc_expression [] (expected_bit bit))).
  { unfold L,NativeUnrTableScaleText.factor_memory. now rewrite NativeCxxLogic.fetch_there by (change (S c <> clock);lia). }
  pose proof (NativeUnrTableSubtractText.begin_subtract (actual i) L (S clock) p q [] [] x
    (expected_bit bit) ret F ReadP ReadQ) as StartCopy.
  exact (advance_result_at pre i init es z choices own _ K M clock _
    (fun _ => NativeUnrTableSubtractText.terms_range (S clock) p q (subtraction_return (S clock) p q))
    (Automatic (S clock) :: Caller ret :: F) (State (subtotal (S clock) L 0 [] x) (S (S clock)))
    (Normal (RVal VUnit)) [] dest End At
    (passage_join _ _ _ _ _ _ (passage_join _ _ _ _ _ _ Equal Start) StartCopy)).
Qed.

Definition boolean_after_range i init es z choices own a K M clock call pre c rows x :=
  let p := copy_place true c in let q := at_cell (S c) in
  let first := first_comparison a p q in let ret := comparison_return a p q clock in
  let F := NativeUnrTableSubtractText.result_stack clock first (Caller call :: K) in
  let d := copy_clock (S clock) rows x in let L := NativeUnrTableScaleText.factor_memory clock 0 M in
  let J := Automatic d :: Caller ret :: F in
  exists later, only_reads i init pre later /\
    result_at later i init es z choices own (fun _ => subtraction_return d p q CNext)
      J (State (subtotal d L 0 rows x) (S d)) (Normal (RVal VUnit)) /\
    (exists entry, runs (initial i init) later entry /\ stored_terms (fst (fst entry)) d rows).

Lemma boolean_range : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall choices own a K R c rows x bit call pre,
  let M := expected_heap (NativeUnrTableBuildText.held_sub c rows x R) (S c) bit in
  let clock := S (S (S c)) in
  installed_operand i init es 0 (S c) (enc_expression [] 0) ->
  (rows = [] -> installed_operand i init es 0 (S clock) (enc_expression [] x)) ->
  boolean_scan i init es z choices own a K M clock call pre c rows x ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  boolean_after_range i init es z choices own a K M clock call pre c rows x.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros choices own a K R c rows x bit call pre M clock Installed Copy Scan.
  set (p := copy_place true c). set (q := at_cell (S c)).
  set (d := copy_clock (S clock) rows x).
  set (L := NativeUnrTableScaleText.factor_memory clock 0 M).
  set (N := subtotal d L 0 rows x).
  set (F := NativeUnrTableSubtractText.result_stack clock (first_comparison a p q) (Caller call :: K)).
  set (B := Automatic d :: Caller (comparison_return a p q clock) :: F).
  set (body := NativeUnrTableSubtractText.sub_body d p q).
  set (ret := subtraction_return d p q).
  set (slot := NativeUnrTableSubtractText.terms_member q).
  set (v := enc_expression [] (expected_bit bit)).
  assert (Read : lookup (S c) N = Some (Cell 0 v)).
  { assert (Late : S c < d).
    { unfold d,NativeUnrTableSubtractText.copied_clock. destruct (owns_storage _);lia. }
    unfold N,NativeUnrTableSubtractResult.working,L,NativeUnrTableScaleText.factor_memory,M,expected_heap.
    rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Map : map_at T_terms [] 0 (State N (S d)) slot).
  { exists v. split;[exact Read|]. split;[now left|reflexivity]. }
  assert (Query : exists prefix, only_reads i init pre prefix /\
      result_at prefix i init es z choices own (fun _ => scan_begin slot 0 body ret)
        B (State N (S d)) (Normal (RVal VUnit)) /\
      (exists entry, runs (initial i init) prefix entry /\
        stored_terms (fst (fst entry)) d rows)).
  { destruct rows as [|row rest].
    - destruct Scan as (start & Flow & At).
      assert (Path : passage (actual i) []
        (Running (NativeUnrTableSubtractText.terms_range d p q ret) B (State N (S d)))
        (Running (scan_begin slot 0 body ret) B (State N (S d)))).
      { destruct NativeUnrTableRegistrationConstrain.range_marks as (_ & _ & Begin & Past & Star & Increment).
        assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
          NativeUnrTableSubtractText.terms_expr = true) by (vm_compute;reflexivity).
        unfold NativeUnrTableSubtractText.terms_range,NativeUnrSource.range_from.
        rewrite Mark,Begin,Past,Star,Increment. cbn [sequel load].
        eapply pass_load;[exact (map_fetch _ _ _ _ _ Map)|reflexivity|reflexivity|apply resting]. }
      destruct (advance_result_at start i init es z choices own
        (fun _ => NativeUnrTableSubtractText.terms_range d p q ret) B N (S d) (Normal (RVal VUnit))
        (fun _ => scan_begin slot 0 body ret) B (State N (S d)) (Normal (RVal VUnit)) [] _
        End At Path) as (prefix & Reads & Here).
      exists prefix. split;[exact (through_join _ _ _ _ _ _ Flow Reads)|].
      split;[exact Here|].
      destruct Here as ([data pt] & post & out & live & Split & Before & _ & Place & Seen).
      cbn [snd] in Place. subst pt. eexists. split;[exact Before|].
      destruct (installed_in_prefix i init es Ready Ow Fit Earlier Prior 0 d (enc_expression [] x)
        prefix data out choices own live (scan_begin slot 0 body ret) B N (S d) (Copy eq_refl)
        ltac:(rewrite Split,length_app;lia) Before Seen (NativeCxxHeapLogic.lookup_cons_eq _ _ _) eq_refl)
        as (pos & stamp & Address & Stored).
      exists pos,stamp,Leaf. exact (conj Address (conj Stored eq_refl)).
    - destruct Scan as (_ & source & Flow & _ & prefix & entry & Reads & Here & Beg & Stored).
      exists prefix. split;[exact (through_join _ _ _ _ _ _ Flow Reads)|].
      split;[exact Here|]. exists entry. now split. }
  destruct Query as (prefix & Flow & At & Kept).
  destruct (installed_range i init es z Ready Ow Fit Earlier Prior rho held mem op J End
    choices own 0 (S c) (enc_expression [] 0) v body ret B N (S d) prefix Installed Read eq_refl Map At)
    as [Done|(later & y & Reads & Next & Beg & Keep)];[now left|right].
  exists later. split;[exact (through_join _ _ _ _ _ _ Flow Reads)|]. split;[exact Next|].
  destruct Kept as (entry & Reach & Stored).
  exists y. exact (conj Beg (Keep entry d rows Reach Stored)).
Qed.

Definition delivered_right i init es z a c K own M pre picks d ys y :=
  exists cmd F tick later,
    NativeUnrTableBuildBoundary.right_dispatch a c d K cmd F tick /\
    only_reads i init pre later /\
    result_at later i init es z picks own (fun _ => cmd) F
      (State (NativeUnrTableBuildText.held_sub d ys y M) tick) (Normal (RVal VUnit)).

Lemma advance_right : forall i init es z dest,
  calling (snd z) = Some dest ->
  forall a c K R ret rows x, let L := NativeUnrTableBuildText.held_sub c rows x R in
  a < c -> NativeCxxLogic.below c R -> NativeUnrTableBuildBoundary.right_callback a c ret K R ->
  forall own M pre picks d ys y ds limits G fuel St,
  (M = L \/ NativeKernelLinearMembers.moved a L M) ->
  NativeKernelLinear.builder_at M a ds limits G fuel St ->
  result_at pre i init es z picks own ret (Automatic c::K) (State M d)
    (Normal (NativeUnrTableSubtractText.successful ys y)) ->
  delivered_right i init es z a c K own M pre picks d ys y.
Proof.
  intros * End. intros * Early Below Back. intros * Moved Model Result.
  assert (Origin : exists Q, M = NativeUnrTableBuildText.held_sub c rows x Q /\
      forall p, root p <> a -> fetch Q p = fetch R p).
  { destruct Moved as [->|[cl ->]].
    - exists R. split;[reflexivity|intros;reflexivity].
    - exists (update a cl R). split.
      + unfold L,NativeUnrTableBuildText.held_sub. now rewrite NativeCxxHeapLogic.update_cons_ne by lia.
      + intros p Apart. unfold fetch. now rewrite NativeCxxHeapLogic.lookup_update_other by exact Apart. }
  destruct Origin as (Q & -> & Same).
  assert (Late : c < d).
  { destruct Result as (entry & tail & out & h & _ & _ & _ & _ & View).
    exact (running_below _ _ _ _ _ _ _ _ View _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
  unfold NativeUnrTableBuildText.held_sub in Obj.
  rewrite NativeCxxLogic.fetch_there in Obj by (change (a <> c);lia).
  destruct (NativeUnrTableBuildBoundary.use_right (actual i) a c ret K R Back Below Early
    rows x ys y d Q fields Late Obj Same) as (cmd & F & tick & Dispatch & Text).
  exists cmd,F,tick.
  destruct (advance_result_at pre i init es z picks own ret (Automatic c::K) _ d _
    (fun _ => cmd) F (State (NativeUnrTableBuildText.held_sub d ys y
      (NativeUnrTableBuildText.held_sub c rows x Q)) tick) (Normal (RVal VUnit))
    [] dest End Result Text) as (later & Reads & Now).
  exists later. exact (conj Dispatch (conj Reads Now)).
Qed.

Definition running_second i init es z a c K R ret rows x own term ty ds limits G U arg w sign later base :=
  let L := NativeUnrTableBuildText.held_sub c rows x R in
  second_factor_with (fun M pre picks d ys y H =>
    H /\ delivered_right i init es z a c K own M pre picks d ys y)
    i init es z a own ret (Automatic c::K) L term ty ds limits G
      (Nat.pred (Nat.pred fuel_bound)) U arg w sign later base.

Lemma continue_second : forall i init es z dest,
  calling (snd z) = Some dest ->
  forall a c K R ret rows x own term ty ds limits G U arg w sign later base,
  let L := NativeUnrTableBuildText.held_sub c rows x R in
  a < c -> NativeCxxLogic.below c R -> NativeUnrTableBuildBoundary.right_callback a c ret K R ->
  NativeKernelLinear.builder_at L a ds limits G fuel_bound U ->
  ~ value_declined i init es z own ret (Automatic c::K) L ->
  second_factor_read i init es z a own ret (Automatic c::K) L term ty ds limits G
    (Nat.pred (Nat.pred fuel_bound)) U arg w sign later base ->
  running_second i init es z a c K R ret rows x own term ty ds limits G U arg w sign later base.
Proof.
  intros * End. intros * Early Below Back Built Fail [Bad|Cases];[contradiction|].
  destruct Cases as [(prefix & picks & d & ys & y & Reads & Cache & Value & At)|
    (F & M & key & n & f & t & d & Low & High & Small & Valid & Key & Norm &
      Ty & Restore & Frame & Caller & Missing & Width & Poly & Declared & Next)].
  - left. exists prefix,picks,d,ys,y. split;[exact Reads|]. split;[exact Cache|]. split;[exact Value|].
    split;[exact At|]. exact (advance_right i init es z dest End a c K R ret rows x Early Below Back
      own L prefix picks d ys y ds limits G fuel_bound U (or_introl eq_refl) Built At).
  - right. exists F,M,key,n,f,t,d.
    do 14 (split;[assumption|]).
    destruct (fst (Normalize.read w sign t)) as [|[fs cf] ms];[|exact Next].
    destruct Next as [Lost|(start & Reads & Exit & f' & w' & s' & t' & k & J & M0 & picks & N & clock & V &
      Low0 & High0 & Stack & Heap & Move & Level & Retain & Stored & pre & At & Carry &
      -> & -> & Changed & Put & Cache & Value & Model)].
    + now left.
    + right. exists start. split;[exact Reads|]. split;[exact Exit|].
      exists f',w',s',t',ret,(Automatic c::K),M0,picks,N,clock,V.
      do 8 (split;[assumption|]). exists pre. split;[exact At|]. split;[exact Carry|].
      split;[reflexivity|]. split;[reflexivity|]. split;[exact Changed|].
      split;[exact Put|]. split;[exact Cache|]. split;[exact Value|]. split;[exact Model|].
      exact (advance_right i init es z dest End a c K R ret rows x Early Below Back own V pre picks clock
        [] _ _ _ _ _ _ (or_intror Changed) Model At).
Qed.

Definition range_difference i init es z choices own a M clock p q first K pre stop rows x y :=
  let ret := comparison_return a p q clock in
  let F := NativeUnrTableSubtractText.result_stack clock first K in
  let L := NativeUnrTableScaleText.factor_memory clock 0 M in
  let d := NativeUnrTableSubtractText.final_clock (actual i) stop x y in
  read_result pre i init es z choices own ret F (State L d)
    (NativeUnrTableSubtractText.final_result (actual i) stop rows x y) /\
  if NativeCxxInteger.in_kind (KI 128) (x-y) then
    (exists origin R, only_reads i init pre origin /\
      constraint_response True origin i init es z a (S (S d)) (difference_state d rows (x-y) L)
        rows (x-y+0) choices own comparison_end (difference_stack d clock first K) L R)
  else read_result pre i init es z choices own first K
    (State M (S (S d))) (Normal comparison_error).

Definition read_difference i init es z choices own a M clock p q first K pre rows x y :=
  range_difference i init es z choices own a M clock p q first K pre (S (copy_clock (S clock) rows x)) rows x y.

Definition boolean_difference i init es z choices own a K M clock call pre c rows x bit :=
  let p := copy_place true c in let q := at_cell (S c) in
  read_difference i init es z choices own a M clock p q (first_comparison a p q) (Caller call :: K)
    pre rows x (expected_bit bit).

Lemma range_difference_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall choices own a M clock p q first K pre copy gen stop rows donor x y g H cs,
  let ret := comparison_return a p q clock in
  let F := NativeUnrTableSubtractText.result_stack clock first K in
  let L := NativeUnrTableScaleText.factor_memory clock 0 M in
  a < clock -> clock < copy -> copy < stop -> rows_fit rows -> fits_wide y -> root q < clock ->
  lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) ->
  fetch M q = Some (enc_expression donor y) ->
  scan_with_terms pre i init es z choices own (subtraction_return copy p q CNext)
    (Automatic copy :: Caller ret :: F) (State (subtotal copy L gen rows x) stop) copy rows ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  range_difference i init es z choices own a M clock p q first K pre stop rows x y.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros choices own a M clock p q first K pre copy gen stop rows donor x y g H cs ret F L Early Age Time Fits Wide Older Builder Right
    (later & entry & Reads & At & Beg & Stored).
  set (T := subtotal copy L gen rows x).
  set (d := NativeUnrTableSubtractText.final_clock (actual i) stop x y).
  assert (Low : NativeCxxLogic.below stop T).
  { destruct At as (point & suffix & site & h & _ & _ & _ & _ & View).
    exact (running_below _ _ _ _ _ _ _ _ View). }
  assert (Const : fetch T (NativeUnrTableSubtractText.constant_field q) = Some (V_wide y)).
  { unfold T,NativeUnrTableSubtractResult.working,L,NativeUnrTableScaleText.factor_memory.
    rewrite NativeCxxLogic.fetch_there by (change (root q <> copy);lia).
    rewrite NativeCxxLogic.fetch_there by (change (root q <> clock);lia).
    exact (NativeCxxLogic.fetch_member _ _ F_constant _ _ Right eq_refl). }
  assert (Reply : read_result pre i init es z choices own ret F (State L d)
      (NativeUnrTableSubtractText.final_result (actual i) stop rows x y)).
  { refine (read_join _ _ _ _ _ _ _ _ _ _ _ _ Reads _).
    refine (advance_result_at later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (NativeUnrTableSubtractText.final_cost stop x y) _ End At _).
    exact (NativeUnrTableSubtractText.end_subtract (actual i) L stop copy p q gen rows x y ret F Low Const Wide). }
  unfold range_difference. cbv zeta. fold ret F L d.
  destruct (NativeCxxInteger.in_kind (KI 128) (x-y)) eqn:Ok.
  2: { right. split;[exact Reply|]. unfold NativeUnrTableSubtractText.final_result in Reply.
       rewrite Ok in Reply. exact (constant_rejected i init es z Ready Ow Fit Earlier _ pre choices own
         M clock a p q d first K _ End Reply). }
  destruct (subtraction_moved i init es z Ready Ow Fit Earlier Prior _ choices own L stop
    copy p q gen rows x y ret F pre End Ok Const Wide
    (ex_intro _ later (ex_intro _ entry (conj Reads (conj At (conj Beg Stored))))))
    as (origin & Flow & Returned & Carry).
  destruct (constrain_all_differences i init es z Ready Ow Fit Earlier Prior rho held mem op J End origin choices
    own M clock a p q 0 (S (S (S stop))) rows (x-y) first K g H cs
    Early ltac:(lia) ltac:(unfold fits_wide;lia) Builder Fits
    (proj1 (NativeKernelLinear.wide_in_kind _) Ok) Returned Carry) as [Done|(D & Paid)];[now left|right].
  split;[exact Reply|]. exists origin,D. split;[exact Flow|].
  unfold d,NativeUnrTableSubtractText.final_clock. now rewrite Ok.
Qed.

Lemma read_difference_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall choices own a M clock p q first K pre rows x y g H cs,
  let ret := comparison_return a p q clock in
  let F := NativeUnrTableSubtractText.result_stack clock first K in
  let copy := copy_clock (S clock) rows x in let L := NativeUnrTableScaleText.factor_memory clock 0 M in
  a < clock -> rows_fit rows -> fits_wide y -> root q < clock ->
  lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) ->
  fetch M q = Some (enc_expression [] y) ->
  scan_with_terms pre i init es z choices own (subtraction_return copy p q CNext)
    (Automatic copy :: Caller ret :: F) (State (subtotal copy L 0 rows x) (S copy)) copy rows ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  read_difference i init es z choices own a M clock p q first K pre rows x y.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros choices own a M clock p q first K pre rows x y g H cs ret F copy L Early Fits Wide Older Builder Right At.
  refine (range_difference_in_run i init es z Ready Ow Fit Earlier Prior rho held mem op J End
    choices own a M clock p q first K pre copy 0 (S copy) rows [] x y g H cs
    Early _ (Nat.lt_succ_diag_r _) Fits Wide Older Builder Right At).
  unfold copy,NativeUnrTableSubtractText.copied_clock. destruct (owns_storage _);lia.
Qed.

Lemma boolean_subtraction : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall choices own a K R c rows x bit call pre ds limits G U,
  let M := expected_heap (NativeUnrTableBuildText.held_sub c rows x R) (S c) bit in
  let clock := S (S (S c)) in
  a < c -> rows_fit rows -> NativeKernelLinear.builder_at R a ds limits G fuel_bound U ->
  boolean_after_range i init es z choices own a K M clock call pre c rows x ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  boolean_difference i init es z choices own a K M clock call pre c rows x bit.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Early Fits Model
    (later & Reads & At & Kept).
  destruct (NativeUnrTablePathEqualityCall.builder_arranged _ _ _ _ _ _ _ Model) as (g & H & cs & Get).
  assert (Builder : lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs))).
  { unfold M,expected_heap,NativeUnrTableBuildText.held_sub.
    now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  refine (read_difference_in_run i init es z Ready Ow Fit Earlier Prior rho held mem op J End
    choices own a M clock (copy_place true c) (at_cell (S c))
    (first_comparison a (copy_place true c) (at_cell (S c))) (Caller call :: K) pre rows x (expected_bit bit) g H cs
    ltac:(unfold clock;lia) Fits ltac:(unfold expected_bit,fits_wide;destruct bit;lia)
    ltac:(change (S c < S (S (S c)));lia) Builder (NativeCxxLogic.fetch_here _ _ _ [] _) _).
  destruct Kept as (entry & Beg & Stored).
  exists later,entry. exact (conj Reads (conj At (conj Beg Stored))).
Qed.

Lemma returned_boolean_box : forall i init es z choices own a arg n d K R c x pre,
  result_at pre i init es z choices own (boolean_reply a arg n d) K (State R c)
    (Normal (NativeUnrTableSubtractText.successful [] x)) ->
  carried_at i init pre [] ->
  installed_operand i init es 1 c (copy_object true [] x).
Proof.
  intros * ([data point] & post & site & h & Cut & Beg & Rest & Here & At)
    (y & tree & Run & Off & Rows).
  assert (Same : y = (data,point)).
  { rewrite <- (List.app_nil_r pre) in Beg.
    pose proof (drop_walk _ _ _ _ _ Run _ _ Beg) as Empty. now inversion Empty. }
  subst y. cbn [snd] in Here. subst point.
  do 6 eexists. eexists. exists K,post.
  split;[exact Cut|]. split;[exact Beg|]. split.
  - rewrite <- (NativeUnrBufferHost.view_next own h). change (next (src own h) = c).
    now rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At).
  - unfold installed_count. change (NativeUnrTableExpressionFrame.terms_at 1 c =
      NativeUnrTableExpressionFrame.terms_at 1 c /\
      match outgoing (fst data) with Some t => 0 = List.length (cells t) | None => true = true /\ 0 = 0 end).
    split;[reflexivity|]. change (outgoing (fst data) = Some tree) in Off.
    now rewrite Off,<- NativeUnrTableInsert.rows_cells,Rows.
Qed.

Definition boxed_scan := scan_with_copy true.

Lemma boolean_payload : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall choices own a K M clock call pre c ps x cmd J N d,
  (ps = [] -> installed_operand i init es 1 c (copy_object true [] x)) ->
  boolean_scan i init es z choices own a K M clock call pre c ps x ->
  S clock < d -> lookup c N = Some (Cell 0 (copy_object true ps x)) ->
  read_result pre i init es z choices own (fun _ => cmd) J (State N d) (Normal (RVal VUnit)) ->
  boxed_scan pre i init es z choices own cmd J (State N d) c ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Empty Scan Time New (post & Flow & Seen).
  destruct Seen as ([r pt] & tail & out & live & Cut & Beg & Rest & Here & AtPost).
  cbn [snd] in Here. subst pt.
  set (q := at_host i choices own live cmd J).
  set (entry := (r,(A.outside false out q,0))).
  exists post,entry. split;[exact Flow|]. split.
  - exists entry,tail,out,live. exact (conj Cut (conj Beg (conj Rest (conj eq_refl AtPost)))).
  - split;[exact Beg|].
    assert (End : List.length post <= List.length es) by (rewrite Cut,length_app;lia).
    destruct ps as [|row rows].
    + destruct (installed_in_prefix i init es Ready Ow Fit Earlier Prior 1 c (copy_object true [] x)
        post r out choices own live cmd J N d (Empty eq_refl) End Beg AtPost New eq_refl)
        as (pos & stamp & Address & Stored).
      exists pos,stamp,Leaf. exact (conj Address (conj Stored eq_refl)).
    + destruct Scan as (_ & source & _ &
        (data & site & tau & who & h & first & F & L & Len & Start & One & Old & Held) & _).
      refine (slot_in_order true i init (List.length es) Ready Ow Fit Earlier Prior
        source data site tau who h first F L (S clock) post r out choices own live cmd J N d c 0
        (row::rows) x Start Beg One AtPost (Nat.lt_le_incl _ _ Len) End (or_introl Time) I Old New Held).
Qed.

Local Abbreviation coefficient_message := NativeUnrTableSubtractLoop.overflow_text.
Local Abbreviation coefficient_error :=
  (NativeUnrTableRegistrationBound.rejected (NativeKernelSubtractDiagnostic.malformed coefficient_message)).

Lemma coefficient_rejected : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest choices own M clock a p q copy gen ps x n call K prefix loc index total count body,
  let N := subtotal copy (NativeUnrTableScaleText.factor_memory clock 0 M) gen ps x in
  let ret := comparison_return a p q clock in
  let F := NativeUnrTableSubtractText.result_stack clock reverse_reply (Caller call::K) in
  let J := Automatic copy :: Caller ret :: F in
  let msg := coefficient_message in
  let next := turn_cont loc index total count body (subtraction_return copy p q) in
  let kind := NativeUnrTableSubtractResult.subtract_kind in
  let cmd := Acquire [Text (String.length msg)] (NativeUnrTableSubtractLoop.coefficient_failure kind next) in
  calling (snd z) = Some dest ->
  result_at prefix i init es z choices own (fun _ => cmd) J (State N n) (Normal (RVal VUnit)) ->
  read_result prefix i init es z choices own call K (State M (S (S (S (S n))))) (Normal coefficient_error).
Proof.
  intros * Ready Ow Fit Earlier. intros * End Asked.
  set (fail := fun r => NativeUnrSource.finish kernel_layout kind r next).
  destruct (advance_result_at prefix i init es z choices own (fun _ => cmd) J N n (Normal (RVal VUnit))
    fail J (State N (NativeUnrTablePathRepeat.diagnostic_clock (actual i) n msg))
    (NativeUnrTablePathRepeat.diagnostic_result (actual i) n msg) _ _ End Asked
    (NativeUnrTablePathRepeat.report_passage _ _ _ _ _ _)) as (pre & Steps & Report).
  unfold NativeUnrTablePathRepeat.diagnostic_clock,NativeUnrTablePathRepeat.diagnostic_result in Report.
  destruct (serve (actual i) n 0 [Text (String.length msg)]) as [ex|] eqn:Claim.
  { exfalso. refine (no_thrown_result i init es z Ready Ow Fit Earlier choices own fail J (State N (S n)) ex _
      End (serve_kind _ _ _ _ _ Claim) _). exists pre. exact Report. }
  set (L := NativeUnrTableScaleText.factor_memory clock 0 M).
  assert (Drop : passage (actual i) []
      (Running (fail (NativeUnrTablePathRepeat.malformed_reply msg)) J (State N (S (S n))))
      (Running (ret (NativeUnrTableSubtractResult.diagnostic_value msg)) F (State L (S (S n))))).
  { change (passage (actual i) [] (Running (subtraction_return copy p q
        (CReturn (NativeUnrTableSubtractResult.diagnostic_value msg))) J (State N (S (S n))))
      (Running (ret (NativeUnrTableSubtractResult.diagnostic_value msg)) F (State L (S (S n))))).
    unfold J,N. cbn [snd]. expose_source. apply pass_leave. expose_source. step_control. apply resting. }
  pose proof (advance_result_at pre i init es z choices own fail J N (S (S n))
    (Normal (NativeUnrTablePathRepeat.malformed_reply msg)) ret F (State L (S (S n)))
    (Normal (NativeUnrTableSubtractResult.diagnostic_value msg)) [] _ End Report Drop) as Sent.
  destruct (subtraction_rejected i init es z Ready Ow Fit Earlier dest pre choices own M clock a p q
    (S (S n)) reverse_reply (Caller call::K) n msg ltac:(discriminate) End ltac:(rewrite Claim;exact Sent))
    as (last & Local & Returned).
  refine (read_join _ _ _ _ _ _ _ _ _ _ _ _ (through_join _ _ _ _ _ _ Steps Local) _).
  exact (advance_result_at last i init es z choices own reverse_reply (Caller call::K) M _ (Normal coefficient_error)
    call K _ (Normal coefficient_error) [] _ End Returned
    (NativeUnrTablePathEqualityText.equality_exit (actual i) M _ call K false _)).
Qed.

Local Abbreviation reverse_loop loc index total count body ret :=
  (NativeUnrSource.turns_over 123 125 count (RVal (VIter loc index)) (RVal (VIter loc total)) body ret).

Definition boxed_step i init es z choices own a K call pre c ps y f N base_gen rs n index count ix v :=
  let p := copy_place true c in let q := at_cell (S c) in
  let d := S (S f) in let L := reverse_memory f N in
  let F := reverse_frames f a p q call K in let total := List.length (enc_terms ps) in
  let body := NativeUnrTableSubtractText.sub_body d q p in let ret := subtraction_return d q p in
  let loc := stamped 0 (NativeUnrTableSubtractText.terms_member p) in
  let donor := NativeUnrSource.row_at loc index in let next := turn_cont loc index total count body ret in
  let delta := (entry_coefficient ix rs - v)%Z in let val := NativeCxxInteger.convert (KI 128) delta in
  let kind := NativeUnrTableSubtractResult.subtract_kind in
  let step := NativeUnrTableSubtractLoop.next_term d donor next (NativeCxxInteger.in_kind (KI 128) delta)
    val (NativeUnrTableSubtractLoop.coefficient_failure kind next) in
  let stamp := stamp_after base_gen ix rs in let placed := setting ix val rs in
  let kept := kept_rows ix val rs in let gen := kept_stamp stamp val in
  let stop := S (S (S (access_clock n ix rs))) in
  let more := reverse_loop loc (S index) total count body ret in
  exists prefix entry, terms_only i init pre prefix /\
    through_calls i init pre prefix (writes_terms d) /\
    result_at prefix i init es z choices own (fun _ => step) F
      (State (subtotal d L stamp placed y) stop) (Normal (RVal VUnit)) /\
    runs (initial i init) prefix entry /\ stored_terms (fst (fst entry)) d placed /\
    ((NativeCxxInteger.in_kind (KI 128) delta = false /\
      read_result prefix i init es z choices own call K (State N (S (S (S (S stop))))) (Normal coefficient_error)) \/
     (NativeCxxInteger.in_kind (KI 128) delta = true /\ occupied kept /\ rows_fit kept /\
      exists after, through_calls i init prefix after (writes_terms d) /\
        scan_with_terms after i init es z choices own more F (State (subtotal d L gen kept y) stop) d kept)).

Lemma boxed_step_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall choices own a K call start pre c ps x y f N base_gen rs n index count ix v,
  let p := copy_place true c in let q := at_cell (S c) in
  let d := S (S f) in let L := reverse_memory f N in let F := reverse_frames f a p q call K in
  let M := subtotal d L base_gen rs y in let total := List.length (enc_terms ps) in
  let body := NativeUnrTableSubtractText.sub_body d q p in let ret := subtraction_return d q p in
  let loc := stamped 0 (NativeUnrTableSubtractText.terms_member p) in
  let donor := NativeUnrSource.row_at loc index in let cont := turn_cont loc index total count body ret in
  let k := NativeUnrTableSubtractLoop.after_subscript d (NativeUnrTableSubtractText.sub_env q p)
    donor NativeUnrTableSubtractResult.subtract_kind None cont in
  c < f -> S d <= n -> index < total ->
  lookup c N = Some (Cell 0 (copy_object true ps x)) ->
  boxed_scan start i init es z choices own (reverse_scan_rows f p q ps) F (State (reverse_store f N y) (S d)) c ps ->
  occupied rs -> rows_fit rs -> fits_index ix -> fits_wide v ->
  fetch M donor = Some (VPair (V_index ix) (V_wide v)) ->
  coefficient_paid_from base_gen rs pre i init es z choices own d L y n ix k F ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  boxed_step i init es z choices own a K call pre c ps y f N base_gen rs n index count ix v.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros choices own a K call start pre c ps x y f N base_gen rs n index count ix v p q d L F M total body ret
    loc donor cont k Early Time Bound CellAt Scan Order Fits Key Value Pair Got.
  unfold M,NativeUnrTableSubtractResult.working in Pair.
  rewrite NativeCxxLogic.fetch_there in Pair by (change (c <> S (S f));lia).
  destruct (converted_in_run base_gen rs Order i init es z Ready Ow Fit Earlier Prior
    _ pre choices own d L y n ix (NativeUnrTableSubtractText.sub_env q p) donor
    NativeUnrTableSubtractResult.subtract_kind None loc index total count body ret F v End
    ltac:(unfold NativeUnrTableSubtractResult.working;rewrite NativeCxxLogic.fetch_there by
      (change (c <> S (S f));lia);exact (NativeCxxLogic.fetch_member _ _ F_second _ _ Pair eq_refl))
    Value Got) as (failure & Diagnostic & Post).
  rewrite (Diagnostic _ eq_refl) in Post.
  destruct Post as (prefix & entry & Limit & Route & Asked & Reach & Working).
  set (delta := (entry_coefficient ix rs-v)%Z) in *.
  set (val := NativeCxxInteger.convert (KI 128) delta) in *.
  set (more := reverse_loop loc (S index) total count body ret).
  set (stamp := stamp_after base_gen ix rs) in *.
  set (placed := setting ix val rs) in *.
  set (result := subtotal d L stamp placed y).
  set (stop := S (S (S (access_clock n ix rs)))) in *.
  set (kept := kept_rows ix val rs). set (gen := kept_stamp stamp val).
  set (updated := subtotal d L gen kept y).
  enough (Next : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
    (NativeCxxInteger.in_kind (KI 128) delta = false /\
      read_result prefix i init es z choices own call K (State N (S (S (S (S stop))))) (Normal coefficient_error)) \/
    (NativeCxxInteger.in_kind (KI 128) delta = true /\ occupied kept /\ rows_fit kept /\
     exists after, through_calls i init prefix after (writes_terms d) /\
       scan_with_terms after i init es z choices own more F (State updated stop) d kept)).
  { destruct Next as [Done|Next];[now left|right].
    exists prefix,entry. exact (conj Limit (conj Route (conj Asked (conj Reach (conj Working Next))))). }
  unfold NativeUnrTableSubtractLoop.next_term in Asked.
  destruct (NativeCxxInteger.in_kind (KI 128) delta) eqn:Ok.
  2: { right. left. split;[reflexivity|].
       exact (coefficient_rejected i init es z Ready Ow Fit Earlier _ choices own N (S f) a q p d stamp
         placed y stop call K prefix loc index total count body End Asked). }
  destruct (coefficient_next i init es z Ready Ow Fit Earlier Prior rho held mem op J End
    choices own d L y stop ix (NativeUnrTableSubtractLoop.variable_field donor) (cont CNext) F
    prefix entry stamp rs val Order Fits Key (NativeUnrTableSubtractResult.converted_wide _ _)
    Asked Reach Working ltac:(unfold NativeUnrTableSubtractResult.working;
      rewrite NativeCxxLogic.fetch_there by (change (c <> S (S f));lia);
      exact (NativeCxxLogic.fetch_member _ _ F_first _ _ Pair eq_refl)))
    as [Done|(Sorted & Safe & after & target & Flow & Increment & Reached & Rows)];[now left|].
  destruct Scan as (source & before & _ & ([r pt] & tail & site & h & Cut & Beg & Rest & Here & At)
    & Run & Held).
  assert (EqEntry : before = (r,pt)).
  { rewrite <- (List.app_nil_r source) in Beg.
    pose proof (drop_walk _ _ _ _ _ Run _ _ Beg) as Empty. now inversion Empty. }
  subst before. cbn [snd] in Here. subst pt.
  assert (Read : lookup c (reverse_store f N y) = Some (Cell 0 (copy_object true ps x))).
  { unfold NativeUnrTableSubtractResult.working,NativeUnrTableScaleText.factor_memory.
    now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  assert (Stored : lookup c updated = Some (Cell 0 (copy_object true ps x))).
  { unfold updated,d,L,NativeUnrTableSubtractResult.working,NativeUnrTableScaleText.factor_memory.
    now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  destruct (increment_from_slot true i init es z Ready Ow Fit Earlier Prior rho held mem op J End
    source choices own updated stop d kept c 0 ps x (S d) index total count
    body ret F after target Bound eq_refl ltac:(unfold stop,access_clock;
      destruct (NativeKernelCertificate.row_found ix rs);lia)
    ltac:(exists r,site,choices,own,h,(reverse_scan_rows f p q ps),F,(reverse_store f N y);
      split;[rewrite Cut,length_app;lia|exact (conj Beg (conj At (conj Read Held)))])
    Stored I Increment Reached Rows) as [Done|Later];[now left|right;right].
  exact (conj eq_refl (conj Sorted (conj Safe (ex_intro _ after (conj Flow Later))))).
Qed.

Lemma boxed_next_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall choices own a K call start pre c ps x y f N gen rs n index count ix v,
  let p := copy_place true c in let q := at_cell (S c) in
  let d := S (S f) in let L := reverse_memory f N in let F := reverse_frames f a p q call K in
  let M := subtotal d L gen rs y in let total := List.length (enc_terms ps) in
  let body := NativeUnrTableSubtractText.sub_body d q p in let ret := subtraction_return d q p in
  let receiver := NativeUnrTableSubtractText.terms_member p in let loc := stamped 0 receiver in
  let cmd := reverse_loop loc index total (S count) body ret in
  c < f -> S d < n -> lookup c N = Some (Cell 0 (copy_object true ps x)) ->
  boxed_scan start i init es z choices own (reverse_scan_rows f p q ps) F (State (reverse_store f N y) (S d)) c ps ->
  occupied rs -> rows_fit rs -> fits_index ix -> fits_wide v -> nth_error ps index = Some (ix,v) ->
  scan_with_terms pre i init es z choices own cmd F (State M n) d rs ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  exists prefix, only_reads i init pre prefix /\
    boxed_step i init es z choices own a K call prefix c ps y f N gen rs n index count ix v.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros choices own a K call start pre c ps x y f N gen rs n index count ix v p q d L F M total body ret
    receiver loc cmd Early Time CellAt Scan Order Fits Key Value Here
    (prefix & entry & Reads & ([data pt] & tail & site & h & Cut & Beg & Rest & Point & At) & Run & Working).
  assert (EqEntry : entry = (data,pt)).
  { rewrite <- (List.app_nil_r prefix) in Beg.
    pose proof (drop_walk _ _ _ _ _ Run _ _ Beg) as Empty. now inversion Empty. }
  subst entry. cbn [fst] in Working. cbn [snd] in Point. subst pt.
  change (client_at i (at_host i choices own h cmd F) (choices,Running cmd F (State M n))) in At.
  assert (Read : lookup c (reverse_store f N y) = Some (Cell 0 (copy_object true ps x))).
  { unfold NativeUnrTableSubtractResult.working,NativeUnrTableScaleText.factor_memory.
    now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  assert (Live : lookup c M = Some (Cell 0 (copy_object true ps x))).
  { unfold M,d,L,NativeUnrTableSubtractResult.working,NativeUnrTableScaleText.factor_memory.
    now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  assert (Map : map_at T_terms (enc_terms ps) 0 (State M n) receiver).
  { exists (copy_object true ps x). split;[exact Live|]. split;[now right|reflexivity]. }
  assert (Recent : List.length prefix <= List.length es) by (rewrite Cut,length_app;lia).
  assert (Held : stored_copy true (fst data) c ps).
  { destruct Scan as (source & before & _ & ([r pt] & post & out & live & Split & Before & _ & Place & Seen)
      & Reach & Stored).
    assert (EqEntry : before = (r,pt)).
    { rewrite <- (List.app_nil_r source) in Before.
      pose proof (drop_walk _ _ _ _ _ Reach _ _ Before) as Empty. now inversion Empty. }
    subst before. cbn [snd] in Place. subst pt.
    exact (slot_in_order true i init (List.length es) Ready Ow Fit Earlier Prior
      source r out choices own live (reverse_scan_rows f p q ps) F (reverse_store f N y) (S d)
      prefix data site choices own h cmd F M n c 0 ps x Before Beg Seen At
      ltac:(rewrite Split,length_app;lia) Recent (or_introl Time) I Read Live Stored). }
  destruct Held as (pos & tag & tree0 & Addr & Stored & Rows).
  assert (Nth : nth_error (enc_terms ps) index = Some (V_index ix,V_wide v)).
  { unfold enc_terms. now rewrite nth_error_map,Here. }
  assert (Bound : index < total) by (apply nth_error_Some;rewrite Nth;discriminate).
  set (donor := NativeUnrSource.row_at loc index).
  set (cont := turn_cont loc index total count body ret).
  set (resume := fun r => (match r with RLoc l => body l | _ => fault Control end) cont).
  assert (Call : cmd = Invoke 123 [RVal (VIter loc index)] resume).
  { unfold cmd. cbn [NativeUnrSource.turns_over NativeUnrSource.same_spot].
    rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Bound)). reflexivity. }
  rewrite Call in Beg,Rest,At.
  destruct (NativeUnrTableScaleReturn.table_cursor i init es z Ready Ow Fit Earlier Prior
    prefix data site tail choices own h F M n receiver 0 ps pos tag tree0 index 123 resume rho held mem op J
    Cut Beg Rest End At Map Addr Stored Rows Bound (or_introl eq_refl))
    as [Done|(later & st & suffix & out & Flow & Part & Before & After & Seen & _)];[now left|].
  pose proof (map_row _ _ _ _ _ index _ _ Map Nth) as Pair.
  assert (Pay : read_result prefix i init es z choices own (fun _ => reverse_command d q p donor cont)
      F (State M n) (Normal (RVal VUnit))).
  { refine (read_join _ _ _ _ _ _ _ _ _ _ _ _ Flow _).
    refine (advance_result_at later i init es z choices own (fun _ => body donor cont) F M n
      (Normal (RVal VUnit)) (fun _ => reverse_command d q p donor cont) F (State M n)
      (Normal (RVal VUnit)) [] _ End _ _).
    - eexists _,suffix,out,h. exact (conj Part (conj Before (conj After (conj eq_refl Seen)))).
    - exact (NativeUnrTableSubtractLoop.to_subscript (actual i) M n d (NativeUnrTableSubtractText.sub_env q p)
        donor NativeUnrTableSubtractResult.subtract_kind None cont F ix v Pair). }
  destruct (subtraction_with_rows _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End gen rs Order Fits
    prefix choices own d L y n ix donor v q p cont F ltac:(change (c <> S (S f));lia)
    Pair Key Value Pay False) as [Done|[Bad|Got]];[|now left|contradiction|].
  - intros current back saved now node _ _ Path Past View. left.
    rewrite <- Call in Beg,At.
    refine (terms_in_order i init (List.length es) Ready Ow Fit Earlier Prior prefix data site choices own h cmd F M n
      es current back choices own saved (reverse_command d q p donor cont) F M n d gen rs y
      Beg Past At View Recent (Nat.le_refl _) (or_intror Recent) _
      (NativeCxxHeapLogic.lookup_cons_eq _ _ _) (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Working).
    intros allow ReadOnly _ base Old. exact (Path allow ReadOnly (fun _ _ _ Bad => False_rect _ Bad) base Old).
  - destruct (boxed_step_in_run i init es z Ready Ow Fit Earlier Prior rho held mem op J End
      choices own a K call start prefix c ps x y f N gen rs n index count ix v Early (Nat.lt_le_incl _ _ Time)
      Bound CellAt Scan Order Fits Key Value Pair Got) as [Done|Step];[now left|right].
    exists prefix. exact (conj Reads Step).
Qed.

Definition boxed_turn i init es z choices own a K call pre c ps y f N :=
  let p := copy_place true c in let q := at_cell (S c) in
  let d := S (S f) in let L := reverse_memory f N in let n := S d in
  let F := reverse_frames f a p q call K in let M := reverse_store f N y in
  let body := NativeUnrTableSubtractText.sub_body d q p in let ret := subtraction_return d q p in
  let loc := stamped 0 (NativeUnrTableSubtractText.terms_member p) in
  let donor := NativeUnrSource.row_at loc 0 in
  match ps with
  | [] => scan_with_terms pre i init es z choices own (ret CNext) F (State M n) d []
  | (ix,v)::rs =>
    let next := turn_cont loc 0 (S (List.length (enc_terms rs))) (List.length (enc_terms rs)) body ret in
    let k := NativeUnrTableSubtractLoop.after_subscript d (NativeUnrTableSubtractText.sub_env q p)
      donor NativeUnrTableSubtractResult.subtract_kind None next in
    subscript_paid pre i init es z choices own d L y n ix k F /\
    boxed_step i init es z choices own a K call pre c ps y f N 0 [] n 0 (List.length (enc_terms rs)) ix v
  end.

Lemma reverse_turn_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall choices own a K call pre c ps x y f N,
  let p := copy_place true c in let q := at_cell (S c) in
  let d := S (S f) in let L := reverse_memory f N in let n := S d in
  let F := reverse_frames f a p q call K in let M := reverse_store f N y in
  c < f -> rows_fit ps -> lookup c N = Some (Cell 0 (copy_object true ps x)) ->
  (ps = [] -> installed_operand i init es 1 c (copy_object true [] x)) ->
  installed_operand i init es 0 d (enc_expression [] y) ->
  boxed_scan pre i init es z choices own (reverse_scan_rows f p q ps) F (State M n) c ps ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  boxed_turn i init es z choices own a K call pre c ps y f N.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros choices own a K call pre c ps x y f N p q d L n F M
    Early Fits CellAt Box Birth Scan.
  set (body := NativeUnrTableSubtractText.sub_body d q p).
  set (ret := subtraction_return d q p).
  set (receiver := NativeUnrTableSubtractText.terms_member p).
  assert (Read : lookup c M = Some (Cell 0 (copy_object true ps x))).
  { unfold M,NativeUnrTableSubtractResult.working,NativeUnrTableScaleText.factor_memory.
    now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  assert (Map : map_at T_terms (enc_terms ps) 0 (State M n) receiver).
  { exists (copy_object true ps x). split;[exact Read|]. split;[now right|reflexivity]. }
  destruct ps as [|[ix v] rs].
  - destruct Scan as (prefix & entry & Flow & Seen & Reach & _).
    destruct (installed_range i init es z Ready Ow Fit Earlier Prior rho held mem op J End
      choices own 1 c (copy_object true [] x) (copy_object true [] x) body ret F M n prefix
      (Box eq_refl) Read eq_refl Map Seen) as [Done|(later & st & Reads & Next & Beg & _)];[now left|right].
    exists later,st. split;[exact (through_join _ _ _ _ _ _ Flow Reads)|].
    split;[exact Next|]. split;[exact Beg|].
    destruct Next as ([data pt] & post & out & live & Split & Before & _ & Place & At).
    cbn [snd] in Place. subst pt.
    rewrite <- (List.app_nil_r later) in Beg.
    pose proof (drop_walk _ _ _ _ _ Before _ _ Beg) as Empty. inversion Empty;subst st.
    destruct (installed_in_prefix i init es Ready Ow Fit Earlier Prior 0 d (enc_expression [] y)
      later data out choices own live (ret CNext) F M n Birth ltac:(rewrite Split,length_app;lia)
      Before At (NativeCxxHeapLogic.lookup_cons_eq _ _ _) eq_refl) as (pos & tag & Addr & Stored).
    exists pos,tag,Leaf. exact (conj Addr (conj Stored eq_refl)).
  - destruct (subtract_nonempty_at true i init es z Ready Ow Fit Earlier Prior rho held mem op J End
      pre choices own M n d q c 0 ix v rs F Map Scan) as [Done|Pay];[now left|].
    set (loc := stamped 0 receiver). set (donor := NativeUnrSource.row_at loc 0).
    set (cont := turn_cont loc 0 (S (List.length (enc_terms rs))) (List.length (enc_terms rs)) body ret).
    pose proof (map_row _ _ _ _ _ 0 _ _ Map eq_refl) as Pair.
    destruct Fits as [[Key Value] _].
    destruct (subtraction_with_rows _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End 0 [] ltac:(constructor) I
      pre choices own d L y n ix donor v q p cont F ltac:(change (c <> S (S f));lia)
      Pair Key Value Pay False) as [Done|[Bad|Got]];[|now left|contradiction|].
    intros current out live pt state _ _ Flow Past Seen. left.
    destruct (installed_in_prefix i init es Ready Ow Fit Earlier Prior 0 d (enc_expression [] y)
      es current out choices own live (reverse_command d q p donor cont) F M n Birth (Nat.le_refl _)
      Past Seen (NativeCxxHeapLogic.lookup_cons_eq _ _ _) eq_refl) as (pos & tag & Addr & Stored).
    exists pos,tag,Leaf. exact (conj Addr (conj Stored eq_refl)).
    destruct (boxed_step_in_run i init es z Ready Ow Fit Earlier Prior rho held mem op J End
      choices own a K call pre pre c ((ix,v)::rs) x y f N 0 [] n 0 (List.length (enc_terms rs)) ix v
      Early (Nat.le_refl _) (Nat.lt_0_succ _) CellAt Scan ltac:(constructor) I Key Value Pair Got)
      as [Done|Step];[now left|right;exact (conj Got Step)].
Qed.

Definition comparison_answer i init es z choices own a M clock call K start copy ps x y :=
  exists g H cs Q n answer pre,
    lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) /\
    clock < n /\ through_calls i init start pre (writes_terms copy) /\
    result_at pre i init es z choices own call K (State Q n) (Normal answer) /\
    NativeUnrTableBuildConstrain.constraint_recorded a M g H cs
      (NativeUnrTableFinishInvocation.kept_pairs ps) (x-y+0)%Z Q (Normal answer).

Lemma answer_comparison : forall i init es z dest choices own a M clock call K start copy ps x y,
  calling (snd z) = Some dest ->
  difference_settled i init es z choices own a M clock reverse_reply (Caller call :: K) start copy ps x y ->
  comparison_answer i init es z choices own a M clock call K start copy ps x y.
Proof.
  intros * End (g & H & cs & Q & n & answer & pre & Get & Later & Path & Seen & Recorded).
  assert (Exit : passage (actual i) [] (Running (reverse_reply answer) (Caller call::K) (State Q n))
      (Running (call answer) K (State Q n))).
  { destruct Recorded as [(-> & _)|[-> _]].
    - exact (NativeUnrTablePathEqualityText.equality_exit (actual i) Q n call K true VUnit).
    - exact (NativeUnrTablePathEqualityText.equality_exit (actual i) Q n call K false _). }
  destruct (advance_result_at pre i init es z choices own reverse_reply (Caller call::K) Q n (Normal answer)
    call K (State Q n) (Normal answer) [] dest End Seen Exit) as (last & Flow & Returned).
  exists g,H,cs,Q,n,answer,last. split;[exact Get|]. split;[exact Later|]. split.
  - refine (through_join _ _ _ _ _ _ Path _).
    intros allow Read _ base Before. exact (Flow allow Read (fun _ _ _ Bad => False_rect _ Bad) base Before).
  - exact (conj Returned Recorded).
Qed.

Definition empty_return i init es z choices own a K call pre c x y f N :=
  let p := copy_place true c in let q := at_cell (S c) in
  read_difference i init es z choices own a N (S f) q p reverse_reply (Caller call::K) pre [] y x /\
  comparison_answer i init es z choices own a N (S f) call K pre (S (S f)) [] y x.

Lemma range_reverse_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall choices own a K call start pre c x y f N gen stop rows donor g H cs,
  let p := copy_place true c in let q := at_cell (S c) in
  let d := S (S f) in let L := reverse_memory f N in
  let F := reverse_frames f a p q call K in let M := subtotal d L gen rows y in
  a < c -> c < f -> d < stop -> rows_fit rows -> fits_wide x ->
  lookup a N = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) ->
  fetch N p = Some (enc_expression donor x) ->
  through_calls i init start pre (writes_terms d) ->
  scan_with_terms pre i init es z choices own (subtraction_return d q p CNext) F (State M stop) d rows ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (range_difference i init es z choices own a N (S f) q p reverse_reply (Caller call::K) pre stop rows y x /\
   comparison_answer i init es z choices own a N (S f) call K start d rows y x).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros choices own a K call start pre c x y f N gen stop rows donor g H cs p q d L F M Early Late Time Fits Wide Get Value Path Seen.
  destruct (range_difference_in_run i init es z Ready Ow Fit Earlier Prior rho held mem op J End
    choices own a N (S f) q p reverse_reply (Caller call::K) pre d gen stop rows donor y x g H cs ltac:(lia) ltac:(unfold d;lia) Time Fits Wide
    ltac:(change (c < S f);lia) Get Value Seen) as [Done|Answer];[now left|right].
  split;[exact Answer|]. refine (answer_comparison i init es z _ _ _ _ _ _ _ _ _ _ _ _ _ End _).
  refine (settle_difference i init es z _ choices own a N (S f) reverse_reply (Caller call::K)
    start d stop rows y x g H cs End ltac:(lia) ltac:(unfold d in Time;lia) Get _).
  destruct Answer as [_ Paid]. unfold difference_response.
  destruct (NativeCxxInteger.in_kind (KI 128) (y-x)) eqn:OK.
  - destruct Paid as (origin & R & Flow & Accepted).
    exists origin. split;[|now exists R].
    refine (through_join _ _ _ _ _ _ Path _).
    intros allow Read _ base Before. exact (Flow allow Read (fun _ _ _ Bad => False_rect _ Bad) base Before).
  - exists pre. exact (conj Path Paid).
Qed.

Lemma empty_reverse_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall choices own a K call pre c x y f N g H cs,
  let p := copy_place true c in let q := at_cell (S c) in
  let d := S (S f) in let L := reverse_memory f N in let n := S d in
  let F := reverse_frames f a p q call K in let M := reverse_store f N y in
  a < c -> c < f -> fits_wide x ->
  lookup a N = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) ->
  fetch N p = Some (enc_expression [] x) ->
  scan_with_terms pre i init es z choices own (subtraction_return d q p CNext) F (State M n) d [] ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  empty_return i init es z choices own a K call pre c x y f N.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros choices own a K call pre c x y f N g H cs p q d L n F M Early Late Wide Get Value Seen.
  exact (range_reverse_in_run i init es z Ready Ow Fit Earlier Prior rho held mem op J End
    choices own a K call pre pre c x y f N 0 n [] [] g H cs Early Late (Nat.lt_succ_diag_r _) I
    Wide Get Value (fun _ _ _ _ before => before) Seen).
Qed.

Definition boolean_reverse_for (finish : nat -> NativeCxxLogic.heap -> Prop -> Prop)
    i init es z choices own a K M clock call pre c rows x bit :=
  let p := copy_place true c in let q := at_cell (S c) in
  let z0 := (x - expected_bit bit + 0)%Z in
  exists g H cs f,
    let N := update a (Cell (S g) (NativeUnrTableRegistrationBound.around H
      (cs ++ [NativeUnrTableFinishText.constraint_value (NativeUnrTableFinishInvocation.kept_pairs rows) z0]))) M in
    clock < f /\ lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) /\
    fits_wide z0 /\ fits_size (S (List.length cs)) /\
    read_result pre i init es z choices own
      (fun _ => NativeUnrTablePathEqualityText.comparison a q p NativeUnrTablePathEqualityText.second_reply)
      (Caller call::K) (State N (S f)) (Normal (RVal VUnit)) /\
    installed_operand i init es 0 (S (S f)) (enc_expression [] (expected_bit bit)) /\
    finish f N (boxed_scan pre i init es z choices own (reverse_scan_rows f p q rows)
      (reverse_frames f a p q call K) (State (reverse_store f N (expected_bit bit)) (S (S (S f)))) c rows).

Definition boolean_reverse := boolean_reverse_for (fun _ _ proof => proof).

Definition subtract_row rs (r : nat * Z) :=
  kept_rows (fst r) (NativeCxxInteger.convert (KI 128) (entry_coefficient (fst r) rs - snd r)) rs.

Definition returned_range i init es z choices own a K call start f N rows x y :=
  (exists prefix n, S f < n /\ through_calls i init start prefix (writes_terms (S (S f))) /\
     result_at prefix i init es z choices own call K (State N n) (Normal coefficient_error)) \/
  (occupied rows /\ rows_fit rows /\
   comparison_answer i init es z choices own a N (S f) call K start (S (S f)) rows y x).

Lemma finish_boxed : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall choices own a K call start c ps x y f N g H cs,
  let p := copy_place true c in let q := at_cell (S c) in
  let d := S (S f) in let L := reverse_memory f N in let F := reverse_frames f a p q call K in
  a < c -> c < f -> fits_wide x -> lookup c N = Some (Cell 0 (copy_object true ps x)) ->
  lookup a N = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) ->
  boxed_scan start i init es z choices own (reverse_scan_rows f p q ps) F (State (reverse_store f N y) (S d)) c ps ->
  forall rest done index ix v pre base_gen rs n,
  ps = done ++ (ix,v)::rest -> List.length done = index -> rows_fit rest -> S d <= n ->
  through_calls i init start pre (writes_terms d) ->
  boxed_step i init es z choices own a K call pre c ps y f N base_gen rs n index (List.length (enc_terms rest)) ix v ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  returned_range i init es z choices own a K call start f N (fold_left subtract_row ((ix,v)::rest) rs) x y.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros choices own a K call start c ps x y f N g H cs p q d L F Early Late Wide CellAt Get Scan.
  induction rest as [|[key amount] rest IH]; intros done index ix v pre base_gen rs n Split Length Fits Time PriorFlow
    (prefix & entry & _ & Flow & _ & _ & _ & [(_ & back & Local & Returned)|
      (_ & Order & Safe & after & Route & More)]).
  1,3: right;left; eexists back,_;split;[|split;[|exact Returned]];
    [unfold access_clock;destruct (NativeKernelCertificate.row_found ix rs);unfold d in *;lia|
     refine (through_join _ _ _ _ _ _ (through_join _ _ _ _ _ _ PriorFlow Flow) _);
     intros allow Read _ base Before;exact (Local allow Read (fun _ _ _ Bad => False_rect _ Bad) base Before)].
  - set (val := NativeCxxInteger.convert (KI 128) (entry_coefficient ix rs-v)) in *.
    set (kept := kept_rows ix val rs) in *.
    set (gen := kept_stamp (stamp_after base_gen ix rs) val) in *.
    set (stop := S (S (S (access_clock n ix rs)))) in *.
    set (body := NativeUnrTableSubtractText.sub_body d q p).
    set (ret := subtraction_return d q p).
    set (loc := stamped 0 (NativeUnrTableSubtractText.terms_member p)).
    assert (Total : List.length (enc_terms ps) = S index).
    { unfold enc_terms. rewrite length_map,Split,length_app,Length. cbn [List.length];lia. }
    change (scan_with_terms after i init es z choices own
      (reverse_loop loc (S index) (List.length (enc_terms ps)) 0 body ret)
      F (State (subtotal d L gen kept y) stop) d kept) in More.
    rewrite Total,(proj2 (proj2 (range_stop loc index (S index) 0 body ret (RVal VUnit)))) in More.
    assert (Value : fetch N p = Some (enc_expression ps x)).
    { unfold fetch. change (root p) with c. now rewrite CellAt. }
    destruct (range_reverse_in_run i init es z Ready Ow Fit Earlier Prior rho held mem op J End
      choices own a K call start after c x y f N gen stop kept ps g H cs Early Late
      ltac:(unfold stop,access_clock;destruct (NativeKernelCertificate.row_found ix rs);lia)
      Safe Wide Get Value (through_join _ _ _ _ _ _ (through_join _ _ _ _ _ _ PriorFlow Flow) Route) More)
      as [Done|[_ Answer]];[now left|right;right]. exact (conj Order (conj Safe Answer)).
  - set (val := NativeCxxInteger.convert (KI 128) (entry_coefficient ix rs-v)) in *.
    set (kept := kept_rows ix val rs) in *.
    set (gen := kept_stamp (stamp_after base_gen ix rs) val) in *.
    set (stop := S (S (S (access_clock n ix rs)))) in *.
    assert (Later : S d < stop).
    { unfold stop,access_clock. destruct (NativeKernelCertificate.row_found ix rs);lia. }
    assert (Next : ps = (done ++ [(ix,v)]) ++ (key,amount)::rest) by now rewrite <- app_assoc.
    assert (Size : List.length (done ++ [(ix,v)]) = S index)
      by (rewrite length_app,Length;cbn [List.length];lia).
    assert (At : nth_error ps (S index) = Some (key,amount)).
    { rewrite Next,<- Size,nth_error_app2 by lia. now rewrite Nat.sub_diag. }
    destruct Fits as [[Key Value] Tail].
    destruct (boxed_next_in_run i init es z Ready Ow Fit Earlier Prior rho held mem op J End
      choices own a K call start after c ps x y f N gen kept stop (S index) (List.length (enc_terms rest)) key amount
      Late Later CellAt Scan Order Safe Key Value At More) as [Done|(before & Reads & Step)];[now left|].
    refine (IH _ _ key amount before gen kept stop Next Size Tail (Nat.lt_le_incl _ _ Later) _ Step).
    refine (through_join _ _ _ _ _ _ (through_join _ _ _ _ _ _ (through_join _ _ _ _ _ _ PriorFlow Flow) Route) _).
    intros allow Read _ base Before. exact (Reads allow Read (fun _ _ _ Bad => False_rect _ Bad) base Before).
Qed.

Definition singleton_answer i init es z choices own a K call pre f N ix v x y :=
  let val := NativeCxxInteger.convert (KI 128) (0-v) in
  let d := S (S f) in let stop := S (S (S (S (S d)))) in
  (NativeCxxInteger.in_kind (KI 128) (0-v) = false /\
   exists prefix, through_calls i init pre prefix (writes_terms d) /\
     read_result prefix i init es z choices own call K (State N (S (S (S (S stop))))) (Normal coefficient_error)) \/
  comparison_answer i init es z choices own a N (S f) call K pre d (if Z.eqb val 0 then [] else [(ix,val)]) y x.

Lemma singleton_reverse_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall choices own a K call pre c ix v x y f N g H cs,
  let p := copy_place true c in let q := at_cell (S c) in
  let d := S (S f) in let n := S d in
  let val := NativeCxxInteger.convert (KI 128) (0-v) in
  a < c -> c < f -> fits_index ix -> fits_wide x ->
  lookup a N = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) ->
  fetch N p = Some (enc_expression [(ix,v)] x) ->
  boxed_turn i init es z choices own a K call pre c [(ix,v)] y f N ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  singleton_answer i init es z choices own a K call pre f N ix v x y.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros choices own a K call pre c ix v x y f N g H cs p q d n val Early Late Key Wide Get Value
    (_ & prefix & entry & _ & Flow & _ & _ & _ & [[Bad Returned]|[Ok (_ & Rows & after & More & Next)]]).
  - right. left. split;[exact Bad|]. exists prefix. exact (conj Flow Returned).
  - set (kept := if Z.eqb val 0 then [] else [(ix,val)]).
    set (gen := if Z.eqb val 0 then 2 else 1).
    set (body := NativeUnrTableSubtractText.sub_body d q p).
    set (ret := subtraction_return d q p).
    set (loc := stamped 0 (NativeUnrTableSubtractText.terms_member p)).
    assert (Kept : kept_rows ix val [] = kept).
    { unfold kept_rows,kept. destruct (Z.eqb val 0);[|reflexivity].
      change (remove_at (NativeKernelCertificate.rows_before ix [(ix,val)]) [(ix,val)] = []).
      rewrite NativeKernelCertificate.rows_before_cons,Nat.ltb_irrefl. reflexivity. }
    change (entry_coefficient ix []) with 0%Z in Next,Rows. fold val in Next,Rows.
    rewrite Kept in Next,Rows.
    pose proof (proj2 (proj2 (range_stop loc 0 1 0 body ret (RVal VUnit)))) as Stop.
    change (scan_with_terms after i init es z choices own
      (NativeUnrSource.turns_over 123 125 0 (RVal (VIter loc 1)) (RVal (VIter loc 1)) body ret)
      (reverse_frames f a p q call K)
      (State (subtotal d (reverse_memory f N) gen kept y) (S (S (S (S n))))) d kept) in Next.
    rewrite Stop in Next.
    destruct (range_reverse_in_run i init es z Ready Ow Fit Earlier Prior rho held mem op J End
      choices own a K call pre after c x y f N gen (S (S (S (S n)))) kept [(ix,v)] g H cs
      Early Late ltac:(unfold n;lia) Rows Wide Get Value (through_join _ _ _ _ _ _ Flow More) Next)
      as [Done|[_ Answer]];[now left|right;now right].
Qed.

Definition boolean_resumed i init es z choices own a K M clock call pre c rows x bit :=
  boolean_reverse_for (fun f N scan => scan /\
    boxed_turn i init es z choices own a K call pre c rows (expected_bit bit) f N /\
    (rows = [] -> empty_return i init es z choices own a K call pre c x (expected_bit bit) f N) /\
    (forall ix v, rows = [(ix,v)] ->
      singleton_answer i init es z choices own a K call pre f N ix v x (expected_bit bit)) /\
    returned_range i init es z choices own a K call pre f N (fold_left subtract_row rows []) x (expected_bit bit))
    i init es z choices own a K M clock call pre c rows x bit.

Lemma resume_boolean : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall choices own a K R call pre c ps x bit,
  let M := expected_heap (NativeUnrTableBuildText.held_sub c ps x R) (S c) bit in
  let clock := S (S (S c)) in
  a < c -> rows_fit ps -> fits_wide x ->
  (ps = [] -> installed_operand i init es 1 c (copy_object true [] x)) ->
  boolean_reverse i init es z choices own a K M clock call pre c ps x bit ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  boolean_resumed i init es z choices own a K M clock call pre c ps x bit.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  intros choices own a K R call pre c ps x bit M clock Early Fits X Box
    (g & H & cs & f & Late & Get & Wide & Size & Back & Empty & Scan).
  set (N := update a (Cell (S g) (NativeUnrTableRegistrationBound.around H
    (cs ++ [NativeUnrTableFinishText.constraint_value (NativeUnrTableFinishInvocation.kept_pairs ps)
      (x - expected_bit bit + 0)%Z]))) M) in *.
  assert (CellAt : lookup c N = Some (Cell 0 (copy_object true ps x))).
  { unfold N. rewrite NativeCxxHeapLogic.lookup_update_other by lia.
    unfold M,expected_heap. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  pose proof (NativeCxxHeapLogic.lookup_update_same a (Cell (S g) (NativeUnrTableRegistrationBound.around H
    (cs ++ [NativeUnrTableFinishText.constraint_value (NativeUnrTableFinishInvocation.kept_pairs ps)
      (x - expected_bit bit + 0)%Z]))) M _ Get) as Builder.
  destruct (reverse_turn_in_run i init es z Ready Ow Fit Earlier Prior rho held mem op J End
    choices own a K call pre c ps x (expected_bit bit) f N
    ltac:(unfold clock in Late;lia) Fits CellAt Box Empty Scan) as [Done|Turn].
  - now left.
  - assert (Finish : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
        (ps = [] -> empty_return i init es z choices own a K call pre c x (expected_bit bit) f N)).
    { destruct ps as [|r rs].
      2: { right. discriminate. }
      assert (Value : fetch N (copy_place true c) = Some (enc_expression [] x)).
      { unfold fetch. change (root (copy_place true c)) with c. now rewrite CellAt. }
      destruct (empty_reverse_in_run i init es z Ready Ow Fit Earlier Prior rho held mem op J End
        choices own a K call pre c x (expected_bit bit) f N _ _ _
        Early ltac:(unfold clock in Late;lia) X Builder Value Turn) as [Done|Returned].
      - now left.
      - right. now intros _. }
    destruct Finish as [Done|Returned];[now left|].
    assert (Single : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
      (forall ix v, ps = [(ix,v)] ->
        singleton_answer i init es z choices own a K call pre f N ix v x (expected_bit bit))).
    { destruct ps as [|[ix v] [|r rs]];try (right;intros * Eq;discriminate).
      assert (Value : fetch N (copy_place true c) = Some (enc_expression [(ix,v)] x)).
      { unfold fetch. change (root (copy_place true c)) with c. now rewrite CellAt. }
      destruct (singleton_reverse_in_run i init es z Ready Ow Fit Earlier Prior rho held mem op J End
        choices own a K call pre c ix v x (expected_bit bit) f N _ _ _ Early ltac:(unfold clock in Late;lia)
        (proj1 (proj1 Fits)) X Builder Value Turn) as [Done|Paid];[now left|right].
      intros u w Eq. now injection Eq as <- <-. }
    destruct Single as [Done|Paid];[now left|].
    assert (All : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
      returned_range i init es z choices own a K call pre f N (fold_left subtract_row ps []) x (expected_bit bit)).
    { destruct ps as [|[ix v] rs].
      - right. right. split;[constructor|]. exact (conj I (proj2 (Returned eq_refl))).
      - exact (finish_boxed i init es z Ready Ow Fit Earlier Prior rho held mem op J End
          choices own a K call pre c ((ix,v)::rs) x (expected_bit bit) f N _ _ _
          Early ltac:(unfold clock in Late;lia) X CellAt Builder Scan
          rs [] 0 ix v pre 0 [] (S (S (S f))) eq_refl eq_refl (proj2 Fits) (Nat.le_refl _)
          (fun _ _ _ _ before => before) (proj2 Turn)). }
    destruct All as [Done|Result];[now left|right].
    exists g,H,cs,f. do 6 (split;[assumption|]). exact (conj Scan (conj Turn (conj Returned (conj Paid Result)))).
Qed.

Lemma boolean_reverse_in_run : forall i init es z dest,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  calling (snd z) = Some dest ->
  forall choices own a K R call pre c rows x bit,
  let M := expected_heap (NativeUnrTableBuildText.held_sub c rows x R) (S c) bit in
  let clock := S (S (S c)) in
  a < c ->
  result_at pre i init es z choices own (fun _ => NativeUnrTableBuildFactCompare.compare_operands false a
      (copy_place true c) (at_cell (S c)) call)
    K (State M clock) (Normal (RVal VUnit)) ->
  (rows = [] -> installed_operand i init es 1 c (copy_object true [] x)) ->
  boolean_scan i init es z choices own a K M clock call pre c rows x ->
  boolean_difference i init es z choices own a K M clock call pre c rows x bit ->
  (forall n, a < n -> past_result i init es z choices own call K (State M n) (Normal comparison_error) -> False) ->
  boolean_reverse i init es z choices own a K M clock call pre c rows x bit.
Proof.
  intros * Ready Ow Fit Earlier Prior End. intros * Old Before Box Scan0 [_ Effect] Reject.
  assert (Early : a < clock) by (unfold clock;lia).
  set (p := copy_place true c) in *. set (q := at_cell (S c)) in *.
  set (first := first_comparison a p q) in *.
  set (F := Caller call::K) in *.
  set (y := expected_bit bit) in *.
  set (copy := copy_clock (S clock) rows x) in *.
  set (d := NativeUnrTableSubtractText.final_clock (actual i) (S copy) x y) in *.
  assert (Later : clock < d).
  { unfold d,NativeUnrTableSubtractText.final_clock,copy,NativeUnrTableSubtractText.copied_clock.
    destruct (owns_storage _);destruct (NativeCxxInteger.in_kind _ _);try lia;
      unfold NativeUnrTablePathRepeat.diagnostic_clock;destruct (serve _ _ _ _);lia. }
  assert (Declined : forall n, clock < n -> past_result i init es z choices own first F
      (State M n) (Normal comparison_error) -> False).
  { intros n Time Past. apply (Reject (S n) ltac:(lia)).
    exact (advance_result i init es z choices own first F M n _ call K (State M (S n)) (Normal comparison_error) [] _ End Past
      (NativeUnrTablePathEqualityText.equality_declined (actual i) M n a p q call K _)). }
  destruct (NativeCxxInteger.in_kind (KI 128) (x-y)) eqn:Ok.
  2: { exfalso. apply (Declined (S (S d)) ltac:(lia)). exact (read_forget _ _ _ _ _ _ _ _ _ _ _ Effect). }
  destruct Effect as (origin & receipt & Read & g & H & cs & N & f & v & prefix & [data point] & tail & site & h &
    Get & Next & Cut & Beg & Rest & Where & At & Time & Recorded & Clean & Keep).
  change (S (S d) <= f) in Time.
  assert (Seen : result_at prefix i init es z choices own comparison_end (difference_stack d clock first F)
      (State N f) (Normal v)).
  { exists (data,point),tail,site,h. exact (conj Cut (conj Beg (conj Rest (conj Where At)))). }
  assert (Stored : lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs))).
  { unfold NativeUnrTableBuildText.held_sub,NativeUnrTableScaleText.factor_memory in Get.
    fold d in Get. now rewrite !NativeCxxHeapLogic.lookup_cons_ne in Get by lia. }
  destruct (NativeUnrTablePathBeforeText.before_depart (actual i) M clock d 0 rows (x-y) first F f (Normal v)
    a g H cs _ _ N Early Later Recorded) as (Q & Kept & Exited).
  pose proof (NativeUnrTableSubtractReference.recording_cost _ _ _ _
    (NativeUnrTableSubtractReference.recorded_client _ _ _ _ Exited)) as Leave.
  destruct Kept as [(-> & Wide & Size & ->)|[-> ->]].
  2: { exfalso. apply (Declined f ltac:(lia)).
       exact (advance_result i init es z choices own _ _ N f _ first F (State M f) (Normal comparison_error) [] _ End (ex_intro _ prefix Seen) Leave). }
  exists g,H,cs,f. split;[lia|]. split;[exact Stored|]. split;[exact Wide|]. split;[exact Size|].
  split.
  { refine (read_join _ _ _ _ _ _ _ _ _ _ _ _ (through_join _ _ _ _ _ _ Read Next) _).
    refine (advance_result_at prefix i init es z choices own _ _ N f _ _ _ _ _ [] _ End Seen _).
    refine (passage_join _ [] _ _ [] _ Leave _).
    exact (NativeUnrTablePathEqualityText.equality_reverse (actual i) _ f a p q call K _ _ _
      (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Stored)). }
  set (U := update a (Cell (S g) (NativeUnrTableRegistrationBound.around H
    (cs ++ [NativeUnrTableFinishText.constraint_value (NativeUnrTableFinishInvocation.kept_pairs rows) (x-y+0)%Z]))) M) in *.
  assert (New : lookup a U = Some (Cell (S g) (NativeUnrTableRegistrationBound.around H
    (cs ++ [NativeUnrTableFinishText.constraint_value (NativeUnrTableFinishInvocation.kept_pairs rows) (x-y+0)%Z])))).
  { exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Stored). }
  assert (LeftCell : lookup c U = Some (Cell 0 (copy_object true rows x))).
  { unfold U. rewrite NativeCxxHeapLogic.lookup_update_other by lia.
    unfold M,expected_heap. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _). }
  assert (Left : fetch U p = Some (enc_expression rows x)).
  { unfold fetch,U. rewrite NativeCxxHeapLogic.lookup_update_other by (change (c <> a);lia).
    change (fetch M p = Some (enc_expression rows x)).
    unfold M,expected_heap. rewrite NativeCxxLogic.fetch_there by (change (c <> S c);lia).
    exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
  assert (Right : fetch U q = Some (enc_expression [] y)).
  { unfold fetch,U. rewrite NativeCxxHeapLogic.lookup_update_other by (change (S c <> a);lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  destruct (reverse_opening_rows (actual i) U f a p q call K rows x y _ _ _ New Left Right
    ltac:(change (c < f);unfold clock in *;lia) ltac:(change (S c < f);unfold clock in *;lia))
    as (take & Open & Scan).
  set (B := Begin (enc_expression [] y) take).
  set (J := reverse_prefix f a p q call K).
  set (L0 := reverse_memory f U).
  cbn [snd] in Where. subst point.
  assert (Active : opening_trace (actual i) []
    (Running (comparison_end (NativeUnrTableRegistrationBound.accepted VUnit))
       (difference_stack d clock first F) (State N f))
    (Running B J (State L0 (S (S f))))).
  { exact (seen_passage_join NativeUnrTableSubtractReference.ask_event
      NativeUnrTableSubtractReference.write_event _ [] _ _ [] _ Exited Open). }
  destruct (returned_preserving true i init es z prefix data site tail choices own h comparison_end
    (difference_stack d clock first F) N f (Normal (NativeUnrTableRegistrationBound.accepted VUnit))
    (fun _ => B) J (State L0 (S (S f))) (Normal (RVal VUnit)) [] dest Cut Beg Rest End At
    (NativeUnrTableSubtractReference.recording_cost _ _ _ _
      (NativeUnrTableSubtractReference.recorded_client _ _ _ _ Active))
    ltac:(intros;exists [];split;[exact Active|constructor]))
    as (past & [now state] & remain & out & live & Path & Split & Beg2 & After & Place & Live & Idle & _).
  change (state = (A.outside false out (at_host i choices own live B J),0)) in Place. subst state.
  destruct (Clean eq_refl I) as [Out Mark].
  destruct (Idle _ _ eq_refl eq_refl eq_refl Ready Ow Fit Earlier Prior Out Mark) as [Empty _].
  split.
  { exists past,now,out,choices,own,live,take,J,remain.
    split;[exact Split|]. split;[exact Beg2|]. split.
    - rewrite <- (NativeUnrBufferHost.view_next own live). change (next (src own live) = S (S f)).
      change (client_at i (at_host i choices own live B J) (choices,Running B J (State L0 (S (S f))))) in Live.
      now rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Live).
    - change (outgoing (fst now) = None) in Empty. unfold installed_count.
      cbn [NativeUnrTableStorage.expression enc_expression]. split;[reflexivity|]. rewrite Empty. now split. }
  refine (boolean_payload i init es z Ready Ow Fit Earlier Prior choices own a K M clock call pre c rows x
    (reverse_scan_rows f p q rows) (reverse_frames f a p q call K) (reverse_store f U y) (S (S (S f)))
    Box Scan0 ltac:(lia) _ _).
  - unfold NativeUnrTableSubtractResult.working,NativeUnrTableScaleText.factor_memory.
    now rewrite !NativeCxxHeapLogic.lookup_cons_ne by (unfold clock in *;lia).
  - refine (read_join _ _ _ _ _ _ _ _ _ _ _ _ (through_join _ _ _ _ _ _ Read Next) _).
    refine (read_join _ _ _ _ _ _ _ _ _ _ _ _ Path _).
    refine (advance_result_at past i init es z choices own (fun _ => B) J L0 (S (S f)) (Normal (RVal VUnit))
      (fun _ => reverse_scan_rows f p q rows) (reverse_frames f a p q call K)
      (State (reverse_store f U y) (S (S (S f)))) (Normal (RVal VUnit)) [] _
      End _ Scan). exists (now,(A.outside false out (at_host i choices own live B J),0)),remain,out,live.
    exact (conj Split (conj Beg2 (conj After (conj eq_refl Live)))).
Qed.

From CppL Require NativeKernelLinearSystem.

Lemma final_constraints : forall E M n a g H cs ret K,
  let N := (a,Cell g (NativeUnrTableRegistrationBound.around H cs))::M in
  exists v cl, passage E []
    (Running (final_value a (fun u => Leave (ret u))) (Automatic a::K) (State N n))
    (ends (fun v => Leave (ret (CReturn v))) (Automatic a::K) (State ((a,cl)::M) n) (system_ok v)).
Proof.
  intros *.
  assert (Get : lookup a N = Some (Cell g (NativeUnrTableRegistrationBound.around H cs))).
  { unfold N. cbn [lookup]. now rewrite Nat.eqb_refl. }
  assert (View : fetch N (NativeCxxValue.member (at_cell a) F_system_) =
    Some (VObj C_ArithmeticSystem ((F_variables,NativeUnrTableRegistrationBound.saved_variables H)::
      (F_constraints,VVec (RClass C_LinearConstraint) cs)::NativeUnrTableRegistrationBound.system_tail H))).
  { unfold fetch. change (root _) with a. rewrite Get. reflexivity. }
  do 2 eexists.
  unfold final_value. nested_call. expose_source.
  eapply pass_peek;[exact View|reflexivity|expose_source].
  eapply pass_load;[exact View|reflexivity|reflexivity|expose_source].
  eapply pass_write;
    [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get)|reflexivity|
     unfold assign;cbn [memory root NativeCxxValue.member extend at_cell];
     rewrite Get;unfold N;cbn [update];rewrite Nat.eqb_refl;reflexivity|expose_source].
  step_control. expose_source. apply resting.
Qed.

Lemma builder_below : forall a M cl base ds limits G r U,
  NativeKernelLinear.builder_at M a ds limits G r U -> lookup a M = Some cl ->
  (forall j, j < a -> lookup j M = lookup j base) ->
  NativeKernelLinear.builder_at ((a,cl)::base) a ds limits G r U.
Proof.
  intros * (g & b & pc & pl & lv & revision & q & first & t & before & after & Get & Builder &
    Lo & Context & Fit & Low & Limits & Safe & Span & Early & Count & Locals & Size & Types) Lookup Same.
  rewrite Get in Lookup. injection Lookup as <-.
  unfold fetch in Context,Limits,Locals. rewrite Same in Context,Limits,Locals by assumption.
  exists g,b,pc,pl,lv,revision,q,first,t,before,after.
  split;[apply NativeCxxHeapLogic.lookup_cons_eq|]. split;[exact Builder|]. split;[exact Lo|].
  split;[now rewrite NativeCxxLogic.fetch_there by lia|]. split;[exact Fit|]. split;[exact Low|].
  split;[now rewrite NativeCxxLogic.fetch_there by lia|]. split;[exact Safe|]. split;[exact Span|].
  split;[exact Early|]. split;[exact Count|]. split;[now rewrite NativeCxxLogic.fetch_there by lia|].
  exact (conj Size Types).
Qed.

Definition after_boolean U rows x bit :=
  Linear.constrain (Linear.constrain U (Linear.mkE rows (x - expected_bit bit)) 0)
    (Linear.mkE (fold_left subtract_row rows []) (expected_bit bit - x)) 0.

Lemma builder_after_boolean : forall a M base ds limits G U g H cs rows x bit,
  let back := fold_left subtract_row rows [] in
  let first := NativeUnrTableFinishText.constraint_value (NativeUnrTableFinishInvocation.kept_pairs rows)
    (x - expected_bit bit + 0)%Z in
  let second := NativeUnrTableFinishText.constraint_value (NativeUnrTableFinishInvocation.kept_pairs back)
    (expected_bit bit - x + 0)%Z in
  let fresh := Cell (S (S g)) (NativeUnrTableRegistrationBound.around H ((cs ++ [first]) ++ [second])) in
  NativeKernelLinear.builder_at M a ds limits G fuel_bound U ->
  lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) ->
  (forall j, j < a -> lookup j M = lookup j base) ->
  occupied rows -> rows_fit rows -> occupied back -> rows_fit back ->
  fits_wide (x - expected_bit bit + 0)%Z -> fits_size (S (List.length cs)) ->
  fits_wide (expected_bit bit - x + 0)%Z -> fits_size (S (List.length (cs ++ [first]))) ->
  NativeKernelLinear.builder_at ((a,fresh)::base) a ds limits G fuel_bound (after_boolean U rows x bit).
Proof.
  intros * Model Get Lower Order Fits Back Safe Wide Size Ok Bound.
  pose proof (NativeUnrTableBuildLimitRun.limit_cons ds limits G M a fuel_bound U H g cs rows (x - expected_bit bit)
    (Linear.mkE rows (x - expected_bit bit)) 0 (S g) (cs ++ [first]) Model Get
    (conj Order (conj (fun _ => eq_refl) eq_refl)) Fits
    (conj Wide (conj Size (conj eq_refl eq_refl)))) as One.
  pose proof (NativeUnrTableBuildLimitRun.limit_cons ds limits G _ a fuel_bound _ H (S g) (cs ++ [first])
    back (expected_bit bit - x) (Linear.mkE back (expected_bit bit - x)) 0 (S (S g)) ((cs ++ [first]) ++ [second])
    One (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Get)
    (conj Back (conj (fun _ => eq_refl) eq_refl)) Safe
    (conj Ok (conj Bound (conj eq_refl eq_refl)))) as Two.
  rewrite NativeCxxHeapLogic.update_update in Two.
  refine (builder_below a (update a fresh M) fresh base ds limits G fuel_bound _ Two
    (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Get) _).
  intros j Low. rewrite NativeCxxHeapLogic.lookup_update_other by lia. now apply Lower.
Qed.

Definition waiting_cache i init es z own a exit stack M env places ds limits G U since start :=
  let K := Automatic a::stack in
  let tables := (map division_row (Linear.sdivs U), Linear.svarmap U) in
  (exists picks L key t w sign F resume later,
    only_reads i init start later /\ recorded_cache i init es z a L later /\
    division_guard since i init es z a tables later /\
    result_at later i init es z picks own (fun _ => cache_find a key resume) F
      (State L (S key)) (Normal (RVal VUnit)) /\
    NativeKernelLinear.builder_at L a ds limits G (Nat.pred fuel_bound) U /\
    NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch L (at_cell key) = Some (enc_typed w sign t) /\
    NativeUnrTableBuildBoundary.issued_operand a key L resume w sign t (actual i) F fuel_bound U ds limits G exit K M /\
    NativeUnrTableBuildBoundary.continuing_lookup a key L resume w sign t (actual i) F exit K M
      (Nat.pred fuel_bound) U env places).

Definition waiting_constraint i init es z own a exit stack M env places ds limits G U since start :=
  let K := Automatic a::stack in
  let tables := (map division_row (Linear.sdivs U), Linear.svarmap U) in
  (exists picks later tick cont F L,
    only_reads i init start later /\ recorded_cache i init es z a L later /\
    division_guard since i init es z a tables later /\ a < tick /\
    result_at later i init es z picks own (fun _ => impossible_call a cont) F
      (State L tick) (Normal (RVal VUnit)) /\
    NativeKernelLinear.builder_at L a ds limits G fuel_bound U /\
    NativeUnrTableBuildBoundary.constraint_resume (actual i) a cont F L exit K M env places).

Definition equation_step i init es z own a exit stack M env places ds limits G U since start :=
  let K := Automatic a::stack in
  let tables := (map division_row (Linear.sdivs U), Linear.svarmap U) in
  waiting_cache i init es z own a exit stack M env places ds limits G U since start \/
  (exists picks later tick,
    only_reads i init start later /\ recorded_cache i init es z a M later /\
    division_guard since i init es z a tables later /\ a < tick /\
    result_at later i init es z picks own (fun _ => request_done a env places (fun u => Leave (exit u))) K
      (State M tick) (Normal (RVal VUnit))) \/
  waiting_constraint i init es z own a exit stack M env places ds limits G U since start.

Lemma equation_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest, calling (snd z) = Some dest ->
  forall choices own exit stack base size, invocation_before i init es a size ->
  ~ builder_finish i init es z a own exit stack base size ->
  forall fresh n k env places ds limits G U since start refute p w sign x y,
  let M := (a,fresh)::base in let K := Automatic a::stack in
  let Q := Syntax.PEq (Syntax.TInt w sign) x y in
  a < n -> NativeKernelLinear.builder_at M a ds limits G fuel_bound U ->
  builder_answer a env places (fun u => Leave (exit u)) k ->
  fetch M p = Some (enc_of_prop Q) -> root p < a -> NativeKernelTrees.prop_fits Q ->
  recorded_cache i init es z a M start ->
  division_guard since i init es z a (map division_row (Linear.sdivs U),Linear.svarmap U) start ->
  result_at start i init es z choices own (fun _ => proposition_call refute a p k) K
    (State M n) (Normal (RVal VUnit)) ->
  equation_step i init es z own a exit stack M env places ds limits G U since start.
Proof.
  intros * Ready Ow Fit Earlier. intros * End. intros * Enter Stay. intros * Early Model Reply Read Low Size
    Cache Guard ([data point] & post & out & held & Cut & Beg & Tail & Here & At).
  cbn [snd] in Here. subst point.
  destruct (NativeUnrTableBuildBoundary.equation_from_source i choices own held K k refute p a M n
    ds limits G U w sign x y env places exit Ow Fit At Model Reply Read Low Size Early)
    as [[(events & picks & live & d & answer & Walk & Seen & Late & Only)|
          (events & picks & live & L & key & t & F & resume & Walk & Seen & Current & Valid & Key & Keep)]|
         (_ & picks & live & q & f & lhs & d & rhs & j & source & term & t & holds & cb & events &
          Walk & Seen & _ & Before & Later & Last & Current & _ & Arg & Away & Small & Back)].
  all: destruct (client_prefix _ _ _ Walk data out post z dest Tail End)
    as (final & suffix & Parts & Steps & Rest).
  all: assert (Whole : es = (start ++ events) ++ suffix) by now rewrite Cut,Parts,app_assoc.
  all: pose proof (routed_join _ _ _ _ _ Beg Steps) as Begin.
  - exfalso. apply Stay.
    refine (returned_on_stack i init es z a Ready Ow Fit Earlier dest End own exit stack base size fresh picks
      d answer Enter Late Only _).
    exists (start ++ events). eexists _,suffix,out,live.
    exact (conj Whole (conj Begin (conj Rest (conj eq_refl Seen)))).
  - left. exists picks,L,key,t,w,sign,F,resume,(start ++ events).
    assert (Reads : only_reads i init start (start ++ events))
      by exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ out eq_refl) Walk).
    split;[exact Reads|]. split.
    { refine (cache_in_memory _ _ _ _ _ _ _ _ (cache_through_terms _ _ _ _ _ _ _ _ Cache
        (reads_terms_only _ _ _ _ Reads)) _).
      exact (proj1 (proj2 (builder_tables _ _ _ _ _ _ _ _ _ _ Model Current eq_refl eq_refl eq_refl))). }
    split;[exact (guard_reads since _ _ _ _ _ _ _ _ Guard Reads)|]. split.
    { eexists _,suffix,out,live. exact (conj Whole (conj Begin (conj Rest (conj eq_refl Seen)))). }
    exact (conj Current (conj Valid (conj Key Keep))).
  - destruct (NativeUnrTableBuildBoundary.truth_to_lookup i picks own live K k cb env places exit a M n
      q f lhs d rhs j source ds limits G U term t holds Ow Fit Seen Early Before Later Last Current
      Arg Away Small Back Reply)
      as [(hist & sigma & saved & R & key & val & width & signed & stack0 & resume & Move & AtKey &
            Built & Valid & Key & Keep)|
          [(hist & sigma & saved & tick & answer & Move & AtEnd & Late & Only)|
          [(hist & saved & tick & Move & AtNext & Late)|
           (hist & saved & tick & cont & stack0 & R & Move & AtCall & Built & Late & Resume)]]].
    all: destruct (client_prefix _ _ _ Move final out suffix z dest Rest End)
      as (last & tail & More & Path & After).
    all: assert (Split : es = ((start ++ events) ++ hist) ++ tail) by now rewrite Whole,More,app_assoc.
    all: pose proof (routed_join _ _ _ _ _ Begin Path) as Full.
    all: assert (Reads : only_reads i init start ((start ++ events) ++ hist))
      by exact (through_join _ _ _ _ _ _ (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ out eq_refl) Walk)
        (through_client _ _ _ _ _ _ _ _ Begin (ex_intro _ out eq_refl) Move)).
    all: pose proof (cache_through_terms _ _ _ _ _ _ _ _ Cache (reads_terms_only _ _ _ _ Reads)) as LaterCache.
    all: pose proof (guard_reads since _ _ _ _ _ _ _ _ Guard Reads) as Keys.
    + left. exists sigma,R,key,val,width,signed,stack0,resume,((start ++ events) ++ hist).
      split;[exact Reads|]. split.
      { refine (cache_in_memory _ _ _ _ _ _ _ _ LaterCache _).
        exact (proj1 (proj2 (builder_tables _ _ _ _ _ _ _ _ _ _ Model Built eq_refl eq_refl eq_refl))). }
      split;[exact Keys|]. split.
      { eexists _,tail,out,saved. exact (conj Split (conj Full (conj After (conj eq_refl AtKey)))). }
      exact (conj Built (conj Valid (conj Key Keep))).
    + exfalso. apply Stay.
      refine (returned_on_stack i init es z a Ready Ow Fit Earlier dest End own exit stack base size fresh sigma
        tick answer Enter Late Only _).
      exists ((start ++ events) ++ hist). eexists _,tail,out,saved.
      exact (conj Split (conj Full (conj After (conj eq_refl AtEnd)))).
    + right. left. exists picks,((start ++ events) ++ hist),tick.
      split;[exact Reads|]. split;[exact LaterCache|]. split;[exact Keys|]. split;[lia|].
      eexists _,tail,out,saved. exact (conj Split (conj Full (conj After (conj eq_refl AtNext)))).
    + right. right. exists picks,((start ++ events) ++ hist),tick,cont,stack0,R.
      split;[exact Reads|]. split.
      { refine (cache_in_memory _ _ _ _ _ _ _ _ LaterCache _).
        exact (proj1 (proj2 (builder_tables _ _ _ _ _ _ _ _ _ _ Model Built eq_refl eq_refl eq_refl))). }
      split;[exact Keys|]. split;[lia|]. split.
      { eexists _,tail,out,saved. exact (conj Split (conj Full (conj After (conj eq_refl AtCall)))). }
      exact (conj Built Resume).
Qed.

Definition next_fact i init es z choices own a exit stack base fresh n later bound env places ds limits G U since :=
  let ret := fun u => Leave (exit u) in
  let M := (a,fresh)::base in
  exists p rest goal cb refute q Q prefix,
    places = p::rest /\ List.length rest < bound /\
    NativeUnrTableBuildBoundary.remaining_facts a base (List.length rest) env rest /\
    builder_request a goal rest cb = proposition_call refute a q cb /\
    builder_answer a env rest ret cb /\
    (rest = [] <-> refute = true) /\
    fetch M q = Some (enc_of_prop Q) /\ root q < a /\
    NativeKernelTrees.prop_fits Q /\ NativeKernelLinearSystem.admitted Q /\
    (exists w sign x y, Q = Syntax.PEq (Syntax.TInt w sign) x y /\
      equation_step i init es z own a exit stack M env rest ds limits G U since prefix) /\
    only_reads i init later prefix /\
    result_at prefix i init es z choices own (fun _ => proposition_call refute a q cb)
      (Automatic a::stack) (State M n) (Normal (RVal VUnit)).

Lemma continue_facts : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest, calling (snd z) = Some dest ->
  forall choices own exit stack base size, invocation_before i init es a size ->
  ~ builder_finish i init es z a own exit stack base size ->
  forall bound env places g H cs n later ds limits G U since,
  let fresh := Cell g (NativeUnrTableRegistrationBound.around H cs) in
  let M := (a,fresh)::base in
  let tail := fun u => Leave (exit u) in
  let cmd := fun _ : rv => request_done a env places tail in
  NativeKernelLinear.builder_at M a ds limits G fuel_bound U ->
  recorded_cache i init es z a M later ->
  division_guard since i init es z a (map division_row (Linear.sdivs U),Linear.svarmap U) later ->
  a < n -> NativeUnrTableBuildBoundary.remaining_facts a base bound env places ->
  result_at later i init es z choices own cmd (Automatic a::stack) (State M n) (Normal (RVal VUnit)) ->
  next_fact i init es z choices own a exit stack base fresh n later bound env places ds limits G U since.
Proof.
  intros * Ready Ow Fit Earlier. intros * End. intros * Enter Stay. intros * Model Cache Guard Time Remaining Here.
  destruct places as [|p rest].
  { exfalso. apply Stay.
    destruct (final_constraints (actual i) base n a g H cs exit stack) as (v & cl & Move).
    refine (returned_on_stack i init es z a Ready Ow Fit Earlier dest End own exit stack base size cl choices n
      (system_ok v) Enter Time I _).
    exact (advance_result i init es z choices own cmd (Automatic a::stack) M n _ _ _ _ _ [] dest End
      (ex_intro _ later Here) Move). }
  destruct Remaining as (Short & pc & pl & ps & goal & facts & Fs & P & j & -> & Goal & EarlierGoal &
    Fits & Admit & Sizes & Valid & Len & Points).
  destruct (fact_tail a base fresh j p rest Fs Len Points) as (LaterPoints & Typed).
  assert (Obj : exists fields, fetch M (at_cell a) = Some (VObj C_Builder fields)).
  { unfold fetch,M. cbn [lookup root at_cell]. rewrite Nat.eqb_refl. eexists. reflexivity. }
  destruct Obj as (fields & Obj).
  destruct (builder_turn (actual i) pc pl ps goal facts a rest tail (Automatic a::stack) M n fields Obj Typed)
    as (cb & Text & Reply).
  assert (Length : S j + List.length rest = List.length Fs) by (cbn in Len;lia).
  destruct (builder_choice base a goal Fs P rest (S j) cb Goal EarlierGoal Fits Admit Sizes Valid Length LaterPoints)
    as (refute & q & Q & Choice & Read & Low & FitQ & Ok & Which).
  rewrite Choice in Text.
  destruct (advance_result_at later i init es z choices own cmd (Automatic a::stack) M n _
    (fun _ => proposition_call refute a q cb) (Automatic a::stack) (State M n) (Normal (RVal VUnit)) [] dest End Here Text)
    as (prefix & Reads & Now).
  exists p,rest,goal,cb,refute,q,Q,prefix. split;[reflexivity|]. split;[exact Short|]. split.
  { split;[reflexivity|]. exists pc,pl,ps,goal,facts,Fs,P,(S j).
    exact (conj eq_refl (conj Goal (conj EarlierGoal (conj Fits
      (conj Admit (conj Sizes (conj Valid (conj Length LaterPoints)))))))). }
  split;[exact Choice|]. split;[exact Reply|]. split.
  { destruct Which as [(-> & -> & _)|(rem & -> & -> & _)];split;congruence. }
  assert (Seen : fetch M q = Some (enc_of_prop Q)) by (unfold M;now rewrite NativeCxxLogic.fetch_there by lia).
  split;[exact Seen|]. split;[exact Low|]. split;[exact FitQ|]. split;[exact Ok|].
  split;[|exact (conj Reads Now)].
  destruct Q as [T x y| | | | | |];try contradiction.
  - destruct T as [w sign| | |];try contradiction. exists w,sign,x,y. split;[reflexivity|].
    exact (equation_in_run i init es z a Ready Ow Fit Earlier dest End choices own exit stack base size Enter Stay
      fresh n cb (in_builder pc pl ps goal facts a) rest ds limits G U since prefix refute q w sign x y
      Time Model Reply Seen Low FitQ
      (cache_through_terms _ _ _ _ _ _ _ _ Cache (reads_terms_only _ _ _ _ Reads))
      (guard_reads since _ _ _ _ _ _ _ _ Guard Reads) Now).
  - exfalso. apply Stay.
    destruct (NativeUnrTableBuildBoundary.false_leaves (actual i) refute q a base fresh n stack cb (in_builder pc pl ps goal facts a) rest exit
      ds limits G fuel_bound U Model Reply
      ltac:(destruct Which as [(-> & _)|(rem & _ & -> & _)];congruence) Seen)
      as (price & L & d & answer & Late & (cl & ->) & Only & Move).
    refine (returned_on_stack i init es z a Ready Ow Fit Earlier dest End own exit stack base size cl choices d
      answer Enter ltac:(lia) Only _).
    exact (advance_result i init es z choices own (fun _ => proposition_call refute a q cb)
      (Automatic a::stack) M n _ _ _ _ _ price dest End (ex_intro _ prefix Now) Move).
Qed.

Definition fact_lookup i init es z own a exit stack base ds limits G U since start bound env :=
  exists prefix rest fresh count,
    let V := Nat.iter count (fun B => Linear.constrain B (Linear.enone 0) 1) U in
    only_reads i init start prefix /\ count + List.length rest < bound /\
    NativeUnrTableBuildBoundary.remaining_facts a base (List.length rest) env rest /\
    NativeKernelLinear.builder_at ((a,fresh)::base) a ds limits G fuel_bound V /\
    waiting_cache i init es z own a exit stack ((a,fresh)::base) env rest ds limits G V since prefix.

Lemma remaining_calls : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall own exit stack base size, invocation_before i init es a size ->
  ~ builder_finish i init es z a own exit stack base size ->
  forall ds limits G since bound env places choices n start g H cs U,
  let fresh := Cell g (NativeUnrTableRegistrationBound.around H cs) in
  NativeKernelLinear.builder_at ((a,fresh)::base) a ds limits G fuel_bound U ->
  next_fact i init es z choices own a exit stack base fresh n start bound env places ds limits G U since ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  pending_expression i init es z \/
  fact_lookup i init es z own a exit stack base ds limits G U since start bound env.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Enter Stay. intros ds limits G since bound.
  induction bound as [bound IH] using lt_wf_ind.
  intros * Built (p & rest & goal & cb & refute & q & Q & prefix & _ & Smaller & Remaining &
    _ & _ & _ & _ & _ & _ & _ & (w & sign & x & y & _ & Step) & Read & _).
  destruct Step as [Lookup|[(picks & later & tick & Flow & Cache & Guard & Late & Here)|
    (picks & at_call & clock & cont & F & L & Flow & Cache & Guard & Late & Here & Model & Resume)]].
  - right. right. exists prefix,rest,fresh,0.
    exact (conj Read (conj Smaller (conj Remaining (conj Built Lookup)))).
  - pose proof (continue_facts i init es z a Ready Ow Fit Earlier _ End picks own exit stack base size Enter Stay
      (List.length rest) env rest g H cs tick later ds limits G U since Built Cache Guard Late Remaining Here) as Next.
    destruct (IH (List.length rest) Smaller env rest picks tick later g H cs U Built Next)
      as [Done|[Wait|(last & tail & cell & count & More & Short & Pending & Call)]];[now left|now right;left|].
    right. right. exists last,tail,cell,count. split;[|split;[lia|exact (conj Pending Call)]].
    exact (through_join _ _ _ _ _ _ Read (through_join _ _ _ _ _ _ Flow More)).
  - destruct Here as (entry & post & site & h & Cut & Beg & Tail & On & At).
    destruct (impossible_at_call i init es z a Ready Ow Fit Earlier Prior at_call entry post false site
      picks own h F cont L clock rho op J held mem Cut Beg On Tail At End (ex_intro _ ds (ex_intro _ limits
        (ex_intro _ G (ex_intro _ fuel_bound (ex_intro _ U Model))))))
      as [Done|[[Wait _]|Back]];[now left|now right;left|].
    destruct (constraint_result i init es z a (List.length at_call) own cont F L clock exit stack base fresh
      ds limits G U _ env rest Ow Fit End Built Resume Back)
      as [(cell & before & mid & suffix & tau & live & d & answer & Whole & Reach & Rem & _ & Time & [st Active] &
            Seen & Only)|
          (first & following & cell & before & mid & suffix & tau & live & d & st & Eq & New & Whole & Reach &
            Rem & _ & _ & Active & Seen & Time & Reads & _)].
    + exfalso. apply Stay.
      refine (returned_on_stack i init es z a Ready Ow Fit Earlier _ End own exit stack base size cell tau
        d answer Enter Time Only _).
      exists before,mid,suffix,st,live. exact (conj Whole (conj Reach (conj Rem (conj Active Seen)))).
    + specialize (Reads at_call eq_refl).
      destruct (NativeUnrTablePathEqualityCall.builder_arranged _ _ _ _ _ _ _ New) as (g' & H' & cs' & Get).
      rewrite NativeCxxHeapLogic.lookup_cons_eq in Get. injection Get as ->.
      set (V := Linear.constrain U (Linear.enone 0) 1).
      set (next := Cell g' (NativeUnrTableRegistrationBound.around H' cs')).
      assert (Current : recorded_cache i init es z a ((a,next)::base) before).
      { refine (cache_in_memory _ _ _ _ _ _ _ _ (cache_through_terms _ _ _ _ _ _ _ _ Cache
          (reads_terms_only _ _ _ _ Reads)) _).
        exact (proj1 (proj2 (builder_tables _ _ _ _ _ _ _ _ _ _ Model New eq_refl eq_refl eq_refl))). }
      subst rest.
      pose proof (continue_facts i init es z a Ready Ow Fit Earlier _ End tau own exit stack base size Enter Stay
        _ env (first::following) g' H' cs' d before ds limits G V since New Current
        (guard_reads since _ _ _ _ _ _ _ _ Guard Reads) Time Remaining
        (ex_intro _ mid (ex_intro _ suffix (ex_intro _ st (ex_intro _ live
          (conj Whole (conj Reach (conj Rem (conj Active Seen))))))))) as Next.
      destruct (IH _ Smaller env (first::following) tau d before g' H' cs' V New Next)
        as [Done|[Wait|(last & tail & final & count & More & Short & Pending & Call)]];[now left|now right;left|].
      right. right. exists last,tail,final,(S count). rewrite Nat.iter_succ_r.
      split;[|split;[lia|exact (conj Pending Call)]].
      exact (through_join _ _ _ _ _ _ Read
        (through_join _ _ _ _ _ _ Flow (through_join _ _ _ _ _ _ Reads More))).
Qed.

Definition fact_operand i init es z own a exit stack M env places ds limits G U since start :=
  let K := Automatic a::stack in
  exists pre k F L term ty x w sign,
    only_reads i init start pre /\ recorded_cache i init es z a L pre /\
    division_guard (Some since) i init es z a (map division_row (Linear.sdivs U),Linear.svarmap U) pre /\
    NativeKernelLinear.builder_at L a ds limits G fuel_bound U /\
    NativeUnrTableBuildBoundary.take_operand (actual i) a k F L
      (NativeUnrTableBuildBoundary.system_exit (actual i) a exit K M)
      (NativeUnrTableBuildBoundary.system_pass (actual i) a exit K M env places) /\
    second_factor_with (fun _ _ _ _ _ _ H => H) i init es z a own k F L term ty ds limits G
      (Nat.pred (Nat.pred fuel_bound)) U x w sign pre since.

Lemma fact_operand_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own exit stack base size, invocation_before i init es a size ->
  ~ builder_finish i init es z a own exit stack base size ->
  forall fresh env places ds limits G U since start,
  cache_space U ->
  waiting_cache i init es z own a exit stack ((a,fresh)::base) env places ds limits G U (Some since) start ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  fact_operand i init es z own a exit stack ((a,fresh)::base) env places ds limits G U since start.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Enter Stay. intros * Room
    (picks & L & key & t & w & sign & F & resume & pre & Reads & Cache & Guard & Here & Active & Valid & Key &
     (term & ty & x & M & n & k & K & f & R & Built & Res & Norm & TypeAt & Apart & Low & Later & Restore &
      Eq & Take & Stack & Memory & Reject) & _ & _ & Next).
  destruct Here as (pt & post & out & live & Cut & Beg & Rest & Point & Seen).
  assert (Call : calling (snd pt) = Some (at_host i picks own live (cache_find a key resume) F))
    by (rewrite Point;reflexivity).
  destruct post as [|e tail].
  { left. assert (Same : pt = z) by now inversion Rest.
    rewrite Same,End in Call. injection Call as E1 E2 E3 E4 E5. subst rho op J held mem.
    pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen) as Source.
    destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Active)
      as (gen & pc & pl & lv & hints & vt & xt & dt & rt & Obj & _).
    rewrite app_nil_r in Cut.
    refine (recorded_request _ _ _ _ _ Ready Ow Fit Earlier _ _ pre L (map value_row xt) Path Cache
      _ _ _ (or_intror (or_introl _))).
    - rewrite Cut. intros P _ _ b H. exact H.
    - now rewrite Source.
    - rewrite Source. cbn [memory]. unfold fetch. change (root (values_field a)) with a. rewrite Obj. reflexivity.
    - exists key,w,sign,t,resume. split;[reflexivity|]. split;[exact Valid|now rewrite Source]. }
  assert (Same : fetch L (values_field a) = fetch M (values_field a))
    by exact (proj1 (proj2 (builder_tables _ _ _ _ _ _ _ _ _ _ Built Active eq_refl eq_refl eq_refl))).
  pose proof (cache_in_memory _ _ _ _ _ _ _ _ Cache (eq_sym Same)) as Stored.
  assert (Past : past_lookup i init es z a own k K M term ty ds limits G fuel_bound U x w sign pre).
  { exists pre,pt,e,tail,picks,live,F,resume,key,t,L.
    split;[exact Cut|]. split;[exact Beg|]. split;[exact Rest|]. split;[exact Call|].
    split;[exact Seen|]. split;[exact Valid|]. split;[exact Key|]. split;[lia|].
    split;[intros P _ _ b H;exact H|]. split;[exact Same|]. split.
    - exists n,f. split;[exact Res|]. split;[exact Norm|]. split;[exact TypeAt|]. split;[exact Apart|].
      split;[|exact Restore]. exists f,w,sign,t,k,K,R. exact (conj Low (conj Later (conj Stack Memory))).
    - split;[now rewrite Eq|]. split;[exact Active|].
      exists n,f,t,R. exact (conj Take (conj Stack Memory)). }
  destruct (lookup_after_save i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    pre own k K M term ty ds limits G fuel_bound U x w sign Stored Past) as [Done|Returned];[now left|].
  destruct (second_operand_in_run i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    own k K M term ty ds limits G (Nat.pred fuel_bound) U x w sign pre (Nat.le_refl _) Room (or_intror Returned))
    as [Done|Operand];[now left|].
  destruct (second_factor_in_run i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    own k K M term ty ds limits G (Nat.pred (Nat.pred fuel_bound)) U x w sign pre since Apart Guard Operand)
    as [Done|[(tau & d & answer & Error & Failed)|Step]];[now left| |].
  { exfalso. destruct (Reject d answer Error) as (price & clock & final & Late & Only & Exit).
    pose proof (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ price _ End Failed Exit) as Left.
    destruct final as [v|ex].
    2: { exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End Only Left). }
    apply Stay. refine (returned_on_stack i init es z a Ready Ow Fit Earlier _ End own exit stack base size fresh
      tau clock (Normal v) Enter _ Only Left).
    destruct Left as (before & entry & suffix & site & h & _ & _ & _ & _ & At).
    exact (running_below _ _ _ _ _ _ _ _ At a fresh (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
  right. exists pre,k,K,M,term,ty,x,w,sign.
  split;[exact Reads|]. split;[exact Stored|]. split;[exact Guard|]. split;[exact Built|]. split;[|exact Step].
  specialize (Next n f w sign t k K R Stack Memory).
  intros cl c rows y fields N.
  assert (Back : update a cl R = N).
  { unfold N. change (took_level a M (S (Nat.pred fuel_bound)) R) in Take.
    destruct (NativeUnrTableVariableLayout.assignment_root _ _ _ _ _ Take) as [cell ->].
    apply NativeCxxHeapLogic.update_update. }
  specialize (Next cl c rows y fields). now rewrite Back in Next.
Qed.

Definition remaining_operand i init es z own a exit stack base ds limits G U since later bound env :=
  pending_expression i init es z \/
  exists prefix rest cell count,
    let V := Nat.iter count (fun B => Linear.constrain B (Linear.enone 0) 1) U in
    only_reads i init later prefix /\ count + List.length rest < bound /\
    NativeUnrTableBuildBoundary.remaining_facts a base (List.length rest) env rest /\
    NativeKernelLinear.builder_at ((a,cell)::base) a ds limits G fuel_bound V /\
    fact_operand i init es z own a exit stack ((a,cell)::base) env rest ds limits G V since prefix.

Definition continued_boolean i init es z choices own a exit stack base ds limits G U M start c rows x bit since :=
  let first := NativeUnrTableFinishText.constraint_value (NativeUnrTableFinishInvocation.kept_pairs rows)
    (x - expected_bit bit + 0)%Z in
  let back := fold_left subtract_row rows [] in
  let second := NativeUnrTableFinishText.constraint_value (NativeUnrTableFinishInvocation.kept_pairs back)
    (expected_bit bit - x + 0)%Z in
  exists g H cs bound env places f n prefix later,
    let fresh := Cell (S (S g)) (NativeUnrTableRegistrationBound.around H ((cs ++ [first]) ++ [second])) in
    lookup a M = Some (Cell g (NativeUnrTableRegistrationBound.around H cs)) /\
    NativeUnrTableBuildBoundary.remaining_facts a base bound env places /\
    fits_wide (x - expected_bit bit + 0)%Z /\ fits_wide (expected_bit bit - x + 0)%Z /\
    fits_size (S (List.length (cs ++ [first]))) /\ occupied back /\ rows_fit back /\
    c < f /\ S f < n /\ through_calls i init start prefix (writes_terms (S (S f))) /\
    only_reads i init prefix later /\
    result_at later i init es z choices own
      (fun _ => NativeUnrTableBuildFacts.request_done a env places (fun u => Leave (exit u)))
      (Automatic a::stack) (State ((a,fresh)::base) (S n)) (Normal (RVal VUnit)) /\
    NativeKernelLinear.builder_at ((a,fresh)::base) a ds limits G fuel_bound (after_boolean U rows x bit) /\
    recorded_cache i init es z a ((a,fresh)::base) later /\
    division_guard (Some since) i init es z a (map division_row (Linear.sdivs U),Linear.svarmap U) later /\
    next_fact i init es z choices own a exit stack base fresh (S n) later bound env places
      ds limits G (after_boolean U rows x bit) (Some since) /\
    remaining_operand i init es z own a exit stack base ds limits G (after_boolean U rows x bit) since later bound env.

Lemma continue_boolean : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, let dest := at_host i rho held mem op J in calling (snd z) = Some dest ->
  declaration_path i init es z (src held mem) a ->
  forall choices own exit stack base size, invocation_before i init es a size ->
  ~ builder_finish i init es z a own exit stack base size ->
  forall K M call start c rows x bit old bound env places ds limits G U since,
  NativeKernelLinear.builder_at M a ds limits G fuel_bound U -> cache_space U -> occupied rows -> rows_fit rows ->
  recorded_cache i init es z a M start ->
  division_guard (Some since) i init es z a (map division_row (Linear.sdivs U),Linear.svarmap U) start ->
  a < c -> NativeUnrTableBuildBoundary.remaining_facts a base bound env places ->
  boolean_resumed i init es z choices own a K M (S (S (S c))) call start c rows x bit ->
  (forall cl f err, NativeKernelInterface.core_error err ->
    NativeUnrTableBuildBoundary.system_exit (actual i) a exit (Automatic a::stack) ((a,old)::base) cl f
      (ends call K (State (update a cl M) f) (Normal (NativeUnrTableRegistrationBound.rejected err)))) ->
  (forall cl f fields, contents cl = VObj C_Builder fields ->
    NativeUnrTableBuildBoundary.system_pass (actual i) a exit (Automatic a::stack) ((a,old)::base) env places cl f M
      (ends call K (State (update a cl M) f) (Normal (NativeUnrTableRegistrationBound.accepted VUnit)))) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  continued_boolean i init es z choices own a exit stack base ds limits G U M start c rows x bit since.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Enter Stay. intros * Model Room Order Fits Cache Guard Early Remaining
    (g & H & cs & f & Late & Get & Wide & Size & Back & Empty & Scan & Turn & Returned & Single & All) Changed Passed.
  set (first := NativeUnrTableFinishText.constraint_value (NativeUnrTableFinishInvocation.kept_pairs rows)
    (x - expected_bit bit + 0)%Z).
  set (partial := Cell (S g) (NativeUnrTableRegistrationBound.around H (cs ++ [first]))).
  set (N := update a partial M).
  assert (Refused : forall prefix n msg, S f < n ->
    result_at prefix i init es z choices own call K (State N n)
      (Normal (NativeUnrTableRegistrationBound.rejected (NativeKernelSubtractDiagnostic.malformed msg))) -> False).
  { intros prefix n msg Time Here.
    assert (Bad : NativeKernelInterface.core_error (NativeKernelSubtractDiagnostic.malformed msg)).
    { exists 6%Z,msg. split;[lia|reflexivity]. }
    destruct (Changed partial n _ Bad) as (price & clock & answer & Limit & Result & Leave).
    rewrite NativeCxxHeapLogic.update_cons_eq in Leave.
    apply Stay. refine (finished_on_stack _ _ _ _ _ Ready Ow Fit Earlier _ End
      own exit stack base size partial choices clock answer Enter ltac:(lia) Result _).
    exact (advance_result i init es z choices own call K N n _ _ _ _ _ price _ End (ex_intro _ prefix Here) Leave). }
  destruct All as [(prefix & n & Time & Flow & Seen)|
    (Ordered & Safe & g' & H' & cs' & Q & n & answer & prefix & Get' & Time & Flow & Seen & Recorded)].
  { exfalso. exact (Refused prefix n coefficient_message Time Seen). }
  change (lookup a N = Some (Cell g' (NativeUnrTableRegistrationBound.around H' cs'))) in Get'.
  unfold N in Get'. rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Get) in Get'.
  cbn [NativeUnrTableBuildConstrain.constraint_recorded] in Recorded.
  destruct Recorded as [(-> & Ok & Bound & ->)|(-> & ->)].
  2: { exfalso. exact (Refused prefix n NativeUnrTableSubtractText.constant_message Time Seen). }
  unfold partial in Get'. injection Get' as <- G1 G2 G3 G4 G5 <- G6 G7.
  assert (Eq : H' = H).
  { destruct H,H'. cbn in *. congruence. }
  subst H'.
  set (second := NativeUnrTableFinishText.constraint_value
    (NativeUnrTableFinishInvocation.kept_pairs (fold_left subtract_row rows [])) (expected_bit bit - x + 0)%Z).
  set (fresh := Cell (S (S g)) (NativeUnrTableRegistrationBound.around H ((cs ++ [first]) ++ [second]))).
  destruct (Passed fresh n _ eq_refl) as (Lower & FlowOut).
  rewrite NativeCxxHeapLogic.update_cons_eq in FlowOut.
  assert (Base : forall j, j < a -> lookup j M = lookup j base).
  { intros j Low. rewrite (Lower j Low). apply NativeCxxHeapLogic.lookup_cons_ne. lia. }
  pose proof (builder_after_boolean a M base ds limits G U g H cs rows x bit Model Get Base Order Fits
    Ordered Safe Wide Size Ok Bound) as Built.
  rewrite NativeCxxHeapLogic.update_update in Seen.
  destruct (advance_result_at prefix i init es z choices own call K (update a fresh M) n _
    (fun _ => NativeUnrTableBuildFacts.request_done a env places (fun u => Leave (exit u)))
    (Automatic a::stack) (State ((a,fresh)::base) (S n)) (Normal (RVal VUnit)) [] _ End Seen FlowOut)
    as (later & Reads & Now).
  assert (Writes : terms_only i init start later).
  { exact (through_join _ _ _ _ _ _ (proj1 (subscript_effects _ _ _ _ _ Flow)) (reads_terms_only _ _ _ _ Reads)). }
  assert (Live : recorded_cache i init es z a ((a,fresh)::base) later).
  { refine (cache_in_memory _ _ _ _ _ _ _ _ (cache_through_terms _ _ _ _ _ _ _ _ Cache Writes) _).
    exact (proj1 (proj2 (builder_tables _ _ _ _ _ _ _ _ _ _ Model Built eq_refl eq_refl eq_refl))). }
  pose proof (guard_terms (Some since) _ _ _ _ _ _ _ _ Guard Writes) as Keys.
  pose proof (continue_facts i init es z a Ready Ow Fit Earlier dest End choices own exit stack base size Enter Stay
    bound env places (S (S g)) H ((cs ++ [first]) ++ [second]) (S n) later ds limits G (after_boolean U rows x bit)
    (Some since) Built Live Keys ltac:(lia) Remaining Now) as Next.
  destruct (remaining_calls i init es z a Ready Ow Fit Earlier Prior rho held mem op J End own exit stack base size
    Enter Stay ds limits G (Some since) bound env places choices (S n) later (S (S g)) H ((cs ++ [first]) ++ [second])
    (after_boolean U rows x bit) Built Next) as [Done|Calls];[now left|].
  assert (After : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
    remaining_operand i init es z own a exit stack base ds limits G (after_boolean U rows x bit) since later bound env).
  { destruct Calls as [Wait|(pre & rest & cell & count & More & Short & Pending & New & Call)];[now right;left|].
    assert (Space : forall j, cache_space
      (Nat.iter j (fun B => Linear.constrain B (Linear.enone 0) 1) (after_boolean U rows x bit))).
    { intros j. induction j as [|j IH];[exact Room|exact IH]. }
    destruct (fact_operand_in_run i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
      own exit stack base size Enter Stay cell env rest ds limits G _ since pre (Space count) Call)
      as [Done|Step];[now left|].
    right. right. exists pre,rest,cell,count. exact (conj More (conj Short (conj Pending (conj New Step)))). }
  destruct After as [Done|Final];[now left|right].
  exists g,H,cs,bound,env,places,f,n,prefix,later.
  split;[exact Get|]. split;[exact Remaining|]. split;[exact Wide|]. split;[exact Ok|].
  split;[exact Bound|]. split;[exact Ordered|]. split;[exact Safe|]. split;[lia|].
  split;[exact Time|]. split;[exact Flow|]. split;[exact Reads|]. split;[exact Now|].
  split;[exact Built|].
  split;[exact Live|]. split;[exact Keys|].
  exact (conj Next Final).
Qed.

Definition right_in_run i init es z a own exit stack base ds limits G U rows x K R c pre :=
  let L := NativeUnrTableBuildText.held_sub c rows x R in
  exists later, only_reads i init pre later /\
  ((exists term ty ret arg w sign,
      fetch R term = Some (enc_of_term arg) /\ root term <> a /\ NativeKernelTrees.term_fits arg /\
      fetch R ty = Some (type_value w sign) /\ root ty <> a /\ fits_width w /\
      running_second i init es z a c K R ret rows x own term ty ds limits G U arg w sign later (List.length pre)) \/
   exists bit ret picks,
     boolean_return ret /\
     result_at later i init es z picks own
       (fun _ => NativeUnrTableBuildFactCompare.compare_operands false a
          (NativeUnrTableBuildFactCompare.expression_pointer c) (at_cell (S c)) ret)
       (Automatic (S c)::Automatic c::K) (State (expected_heap L (S c) bit) (S (S (S c))))
       (Normal (RVal VUnit)) /\
     boolean_after_range i init es z picks own a (Automatic (S c)::Automatic c::K)
       (expected_heap L (S c) bit) (S (S (S c))) ret later c rows x /\
     boolean_difference i init es z picks own a (Automatic (S c)::Automatic c::K)
       (expected_heap L (S c) bit) (S (S (S c))) ret later c rows x bit /\
     boolean_resumed i init es z picks own a (Automatic (S c)::Automatic c::K)
       (expected_heap L (S c) bit) (S (S (S c))) ret later c rows x bit /\
     continued_boolean i init es z picks own a exit stack base ds limits G U (expected_heap L (S c) bit) later c rows x bit
       (List.length pre)).

Lemma next_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own exit stack base size, invocation_before i init es a size ->
  ~ builder_finish i init es z a own exit stack base size ->
  forall ds limits G U rows x k K R c pre picks,
  NativeKernelLinear.builder_at R a ds limits G fuel_bound U ->
  cache_space U -> occupied rows -> rows_fit rows -> fits_wide x -> recorded_cache i init es z a R pre ->
  division_guard (Some (List.length pre)) i init es z a
    (map division_row (Linear.sdivs U),Linear.svarmap U) pre ->
  result_at pre i init es z picks own k K (State R c)
    (Normal (NativeUnrTableSubtractText.successful rows x)) ->
  carried_at i init pre rows ->
  (forall fields, NativeCxxLogic.below c R -> fetch R (at_cell a) = Some (VObj C_Builder fields) ->
    exists old fresh bound env places, NativeUnrTableBuildBoundary.remaining_facts a base bound env places /\
      NativeUnrTableBuildBoundary.after_operand_value (actual i) a k K R c rows x
      (NativeUnrTableBuildBoundary.system_exit (actual i) a exit (Automatic a::stack) ((a,old)::base) fresh)
      (NativeUnrTableBuildBoundary.system_exit (actual i) a exit (Automatic a::stack) ((a,old)::base))
      (NativeUnrTableBuildBoundary.system_pass (actual i) a exit (Automatic a::stack) ((a,old)::base) env places)) ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  right_in_run i init es z a own exit stack base ds limits G U rows x K R c pre.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Enter Stay. intros * Model Room Order Fits Constant Cache Guard Here Given Next.
  assert (Below : NativeCxxLogic.below c R).
  { destruct Here as (entry & tail & out & h & _ & _ & _ & _ & At).
    exact (running_below _ _ _ _ _ _ _ _ At). }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Below) as Early. change (a < c) in Early.
  set (L := NativeUnrTableBuildText.held_sub c rows x R).
  destruct (Next fields Below Obj) as (old & fresh & bound & env & places & Remaining & [(term & ty & ret & arg & w & sign & Read & Away & Small &
    Typed & Other & Width & Back & Fail & Step)|(bit & ret & Reply & (arg & n & d & ->) & Reject & Changed & Passed & Step)]).
  - destruct (advance_result_at pre i init es z picks own k K R c _
      (fun _ => builder_value a term ty ret) (Automatic c::K) (State L (S (S c)))
      (Normal (RVal VUnit)) [] _ End Here Step) as (later & Reads & Now).
    assert (Get : forall q v, fetch R q = Some v -> fetch L q = Some v).
    { intros q v At. unfold L,NativeUnrTableBuildText.held_sub.
      rewrite NativeCxxLogic.fetch_there;[exact At|exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ At Below))]. }
    assert (Keep : recorded_cache i init es z a L later).
    { refine (cache_in_memory _ _ _ _ _ _ _ _ (cache_through_terms _ _ _ _ _ _ _ _ Cache
        (reads_terms_only _ _ _ _ Reads)) _).
      unfold L,NativeUnrTableBuildText.held_sub. apply NativeCxxLogic.fetch_there.
      exact (Nat.lt_neq a c Early). }
    assert (Built : NativeKernelLinear.builder_at L a ds limits G fuel_bound U)
      by (exact (NativeUnrTableBuildPrefix.builder_above _ _ _ _ _ _ _ _ _ Model Early)).
    destruct (value_after_save i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
      later picks own ret (Automatic c::K) L (S (S c)) term ty ds limits G fuel_bound U arg w sign
      Built Keep (Get _ _ Read) Away Small (Get _ _ Typed) Other Width Now) as [Done|Lookup];[now left|].
    destruct (second_operand_in_run _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
      own ret (Automatic c::K) L term ty ds limits G (Nat.pred fuel_bound) U arg w sign later
      (Nat.le_refl _) Room Lookup) as [Done|Second];[now left|].
    destruct (second_factor_in_run i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
      own ret (Automatic c::K) L term ty ds limits G (Nat.pred (Nat.pred fuel_bound)) U arg w sign
      later (List.length pre) Other (guard_reads _ _ _ _ _ _ _ _ _ Guard Reads) Second)
      as [Done|Result];[now left|].
    right. exists later. split;[exact Reads|]. left. exists term,ty,ret,arg,w,sign.
    do 6 (split;[assumption|]).
    refine (continue_second i init es z _ End a c K R ret rows x own term ty ds limits G U arg w sign
      later (List.length pre) Early Below Back Built _ Result).
    intros (tau & d & [v|e] & Bad & At).
    2: { exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End Bad At). }
    destruct Bad as (err & -> & Error).
    assert (Late : c < d).
    { destruct At as (post & entry & tail & out & h & _ & _ & _ & _ & View).
      exact (running_below _ _ _ _ _ _ _ _ View _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
    destruct (Fail d err Error) as (price & clock & answer & Time & Rejected & Leave).
    rewrite NativeCxxHeapLogic.update_cons_eq in Leave.
    apply Stay. refine (finished_on_stack _ _ _ _ _ Ready Ow Fit Earlier _ End
      own exit stack base size fresh tau clock answer Enter ltac:(lia) Rejected _).
    exact (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ price _ End At Leave).
  - pose proof (expected_installed i init es z Ready Ow Fit Earlier _ pre picks own a arg n d K R c rows x
      End Here) as Installed.
    destruct (advance_result_at pre i init es z picks own (boolean_reply a arg n d) K R c _
      (fun _ => NativeUnrTableBuildFactCompare.compare_operands false a
          (NativeUnrTableBuildFactCompare.expression_pointer c) (at_cell (S c)) ret)
      (Automatic (S c)::Automatic c::K) (State (expected_heap L (S c) bit) (S (S (S c))))
      (Normal (RVal VUnit)) [] _ End Here
      (NativeUnrTableSubtractReference.recording_cost _ _ _ _
        (NativeUnrTableSubtractReference.recorded_client _ _ _ _ Step))) as (later & Reads & Now).
    assert (Copy : rows = [] -> installed_operand i init es 0 (S (S (S (S c)))) (enc_expression [] x)).
    { intros ->.
      destruct (NativeUnrTablePathEqualityCall.builder_arranged _ _ _ _ _ _ _ Model) as (g & H & cs & Get).
      exact (boolean_copy_ready i init es z _ picks own a arg n d K R c x bit ret pre g H cs
        End Early Get Here Step). }
    pose proof (boolean_in_run i init es z Ready Ow Fit Earlier Prior _ picks own a
      (Automatic (S c)::Automatic c::K) R c rows x bit ret later ds limits G U End Early Model Now) as Scan.
    destruct (boolean_range i init es z Ready Ow Fit Earlier Prior rho held mem op J End picks own a
      (Automatic (S c)::Automatic c::K) R c rows x bit ret later Installed Copy Scan)
      as [Done|Later];[now left|].
    destruct (boolean_subtraction i init es z Ready Ow Fit Earlier Prior rho held mem op J End picks own a
      (Automatic (S c)::Automatic c::K) R c rows x bit ret later ds limits G U Early Fits Model Later)
      as [Done|Difference];[now left|].
    assert (Box : rows = [] -> installed_operand i init es 1 c (copy_object true [] x)).
    { intros ->. exact (returned_boolean_box i init es z picks own a arg n d K R c x pre Here Given). }
    assert (Reverse : boolean_reverse i init es z picks own a (Automatic (S c)::Automatic c::K)
      (expected_heap L (S c) bit) (S (S (S c))) ret later c rows x bit).
    { refine (boolean_reverse_in_run i init es z _ Ready Ow Fit Earlier Prior End picks own a _ R ret
        later c rows x bit Early Now Box Scan Difference _).
      intros f Time Past.
      assert (Bad : NativeKernelInterface.core_error
        (NativeKernelSubtractDiagnostic.malformed NativeUnrTableSubtractText.constant_message)).
      { exists 6%Z,NativeUnrTableSubtractText.constant_message. split;[lia|reflexivity]. }
      destruct (Reject f _ Bad) as (price & clock & answer & Late & Result & Leave).
      rewrite NativeCxxHeapLogic.update_cons_eq in Leave.
      apply Stay. refine (finished_on_stack _ _ _ _ _ Ready Ow Fit Earlier _ End
        own exit stack base size fresh picks clock answer Enter ltac:(lia) Result _).
      exact (advance_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ price _ End Past Leave). }
    destruct (resume_boolean i init es z Ready Ow Fit Earlier Prior rho held mem op J End picks own a
      (Automatic (S c)::Automatic c::K) R ret later c rows x bit Early Fits Constant Box Reverse)
      as [Done|Turn];[now left|].
    assert (Kept : NativeKernelLinear.builder_at (expected_heap L (S c) bit) a ds limits G fuel_bound U).
    { unfold expected_heap,L,NativeUnrTableBuildText.held_sub. do 2 (apply builder_above;[|lia]). exact Model. }
    assert (Cached : recorded_cache i init es z a (expected_heap L (S c) bit) later).
    { refine (cache_in_memory _ _ _ _ _ _ _ _ (cache_through_terms _ _ _ _ _ _ _ _ Cache
        (reads_terms_only _ _ _ _ Reads)) _).
      exact (proj1 (proj2 (builder_tables _ _ _ _ _ _ _ _ _ _ Model Kept eq_refl eq_refl eq_refl))). }
    destruct (continue_boolean i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path picks own exit stack base size Enter Stay
      (Automatic (S c)::Automatic c::K) (expected_heap L (S c) bit) ret later c rows x bit old bound env places
      ds limits G U (List.length pre) Kept Room Order Fits Cached
      (guard_reads _ _ _ _ _ _ _ _ _ Guard Reads) Early Remaining Turn Changed Passed) as [Done|Finished];[now left|].
    right. exists later. split;[exact Reads|]. right. exists bit,ret,picks.
    split;[exact Reply|]. split;[exact Now|]. split;[exact Later|]. split;[exact Difference|]. split;[exact Turn|].
    exact Finished.
Qed.

Definition live_literal_with (keep : Prop -> Prop -> Prop) cs i init es z a own ret J N :=
  (older_dispatch i init es a /\ exists d, prior_tree i init es d) \/
  exists start n F M x d key ds limits G w sign t,
    let St := NativeUnrTableFreshTerms.constraints_only cs in
    system_refusal i a ret J N F M /\ reads_from i init a (List.length start) /\
    fetch M (at_cell key) = Some (enc_typed w sign t) /\
    NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound) St /\
    read_exit i init es z a own n F M [] x d key /\
    caller_read_at (Nat.pred fuel_bound) i init es z a own n F M [] x
      (fun _ K R pre _ c => keep (saved_model a M d key [] x (Nat.pred fuel_bound) fuel_bound R /\
        NativeKernelLinear.builder_at R a ds limits G fuel_bound (Linear.with_value St w sign t (Linear.enone x)) /\
        through_calls i init start pre (cache_put a) /\ recorded_cache i init es z a R pre /\ fits_wide x)
        (right_in_run i init es z a own ret J N ds limits G (Linear.with_value St w sign t (Linear.enone x)) [] x K R c pre)).

Definition live_literal := live_literal_with (fun now _ => now).

Lemma literal_on_stack : forall cs i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall who ret K N,
  literal_from cs (tracked_read i init a (system_refusal i a ret K N)) who i init es z a ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (after_literal cs i init es z a /\ literal_caller cs i init es z a /\
    live_literal cs i init es z a who ret K N).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Literal.
  destruct (literal_in_run cs i init es z a Ready Ow Fit Earlier Prior rho held mem op J End
    (literal_from_request _ _ _ _ _ _ _ _ Literal)) as [Done|Later];[now left|].
  destruct Literal as (pre & entry & suffix & tau & own & h & frames & key & d & k &
    Cut & Beg & Tail & Call & Birth & Frame & Saving).
  pose proof Frame as (term & ty & n & f & F & L & c & x & Stack & Resume & At & Empty & V & M & defs & lm & ctx &
    Locals & Low & (Active & Owner & Reads & start & input & _ & Return) & Model &
    w & sign & t & v & Time & Key & Valid & Shape & Width & Wide & Value).
  subst who. destruct suffix as [|e rest].
  - rewrite app_nil_r in Cut. subst pre.
    destruct (literal_history _ _ _ Ready Ow Fit Earlier es entry tau own h
      (save_call a key (S d) k) frames d (Nat.le_refl _) Call Birth) as [Tree|Known].
    + right. split;[exact Later|]. destruct (tree_written _ _ _ _ Ready Ow Fit Earlier Prior Tree) as [_ Write].
      split.
      * left. exists es,d,[]. rewrite app_nil_r. exact (conj eq_refl (conj Tree Write)).
      * left. split;[exact (write_before_birth _ _ _ _ Write Reads)|now exists d].
    + assert (Same : entry = z) by now inversion Tail. subst entry.
      specialize (Saving (or_introl Known)). rewrite End in Call. injection Call as -> -> -> -> ->.
      left. right. right. left. exact Saving.
  - right. split;[exact Later|]. subst L frames k x.
    change (fetch (save_heap (S d) 0 [] (Semantics.twrap w sign v) ((d,V)::M)) (values_field a) =
      Some (map_value T_values [])) in Empty.
    unfold save_heap in Empty. rewrite !NativeCxxLogic.fetch_there in Empty by
      (change (root (values_field a)) with a;lia).
    set (amount := Semantics.twrap w sign v).
    set (St := NativeUnrTableFreshTerms.constraints_only cs).
    destruct (literal_saved_in_run i init es z a Ready Ow Fit Earlier Prior _ pre entry e rest tau own h F d term ty n f key V M c
      defs lm ctx (Nat.pred fuel_bound) St w sign t v
      (fun _ _ R prefix _ _ => saved_model a M d key [] amount (Nat.pred fuel_bound) fuel_bound R /\
        NativeKernelLinear.builder_at R a defs lm ctx fuel_bound (Linear.with_value St w sign t (Linear.enone amount)) /\
        through_calls i init pre prefix (cache_put a) /\ recorded_cache i init es z a R prefix /\ fits_wide amount)
      End Cut Beg Tail Call At Low Time (Nat.le_refl _) Active Model Empty Key Valid Shape Width Wide
      (fun _ _ _ _ _ _ _ _ _ _ _ Change ValueFits _ Built _ _ _ _ Flow Cache => conj Change (conj Built (conj Flow (conj Cache ValueFits)))))
      as [Exit Back].
    split.
    + right. exists own,n,F,M,amount,d,key,defs,lm,ctx,w,sign,t.
      split;[exact Key|]. split;[exact Model|]. split;[exact Exit|].
      destruct Back as (f0 & w0 & sign0 & t0 & k0 & K0 & L0 & rho0 & N0 & c0 & R0 &
        Early & Fresh & Stack & Cells & Move & Level & Holds & Rows & prefix & Done & Handed & Update & Built & _).
      exists f0,w0,sign0,t0,k0,K0,L0,rho0,N0,c0,R0.
      do 8 (split;[assumption|]). exists prefix.
      exact (conj Done (conj Handed (conj Update Built))).
    + right. exists pre,n,F,M,amount,d,key,defs,lm,ctx,w,sign,t.
      exact (conj Return (conj Reads (conj Key (conj Model (conj Exit Back))))).
Qed.

Lemma advance_literal : forall cs i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall who ret K N size, invocation_before i init es a size ->
  ~ builder_finish i init es z a who ret K N size ->
  live_literal cs i init es z a who ret K N ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  live_literal_with and cs i init es z a who ret K N.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Enter Stay [Older|Active].
  { right. now left. }
  destruct Active as (start & n & F & M & x & d & key & ds & limits & G & w & sign & t &
    Keep & Reads & Typed & Original & Exit & f & w' & s' & t' & k & J' & L & picks & H & c & R &
    Low & High & Stack & Heap & Move & Level & Retain & Rows & pre & Here & Given & Change & Built & Saved & Cache & Constant).
  set (U := Linear.with_value (NativeUnrTableFreshTerms.constraints_only cs) w sign t (Linear.enone x)).
  assert (Room : cache_space U).
  { exists 1. split;[exact (Nat.le_refl 1)|vm_compute;discriminate]. }
  pose proof (guard_after_save None i init es z a ([],[]) start pre
    (literal_guard i init es z a Ready Ow Fit Earlier Prior start Reads) Saved) as Guard.
  assert (Next : forall fields, NativeCxxLogic.below c R -> fetch R (at_cell a) = Some (VObj C_Builder fields) ->
      exists old fresh bound env places, NativeUnrTableBuildBoundary.remaining_facts a N bound env places /\
      NativeUnrTableBuildBoundary.after_operand_value (actual i) a k J' R c [] x
      (NativeUnrTableBuildBoundary.system_exit (actual i) a ret (Automatic a::K) ((a,old)::N) fresh)
      (NativeUnrTableBuildBoundary.system_exit (actual i) a ret (Automatic a::K) ((a,old)::N))
      (NativeUnrTableBuildBoundary.system_pass (actual i) a ret (Automatic a::K) ((a,old)::N) env places)).
  { destruct Keep as (cl & _ & bound & env & places & Remaining & Tail). destruct Move as [cell ->].
    intros fields Below Obj. exists cl,cell,bound,env,places. split;[exact Remaining|].
    exact (Tail n f w' s' t' k J' L Stack Heap cell c [] x fields Below Obj). }
  destruct (next_in_run i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    who ret K N size Enter Stay ds limits G U [] x k J' R c pre picks Built Room ltac:(constructor) I Constant Cache Guard Here Given Next)
    as [Done|Later];[now left|].
  right. right. exists start,n,F,M,x,d,key,ds,limits,G,w,sign,t.
  split;[exact Keep|]. split;[exact Reads|]. split;[exact Typed|]. split;[exact Original|]. split;[exact Exit|].
  exists f,w',s',t',k,J',L,picks,H,c,R. do 8 (split;[assumption|]). exists pre.
  exact (conj Here (conj Given (conj (conj Change (conj Built (conj Saved (conj Cache Constant)))) Later))).
Qed.

From CppL Require NativeUnrTableBuildCacheRestore.

Lemma operand_after_registration : forall E a n F M U reject passed,
  value_frame a n F M -> NativeKernelLinearMembers.moved a M U ->
  NativeUnrTableBuildBoundary.next_operand_after E a F M reject passed ->
  NativeUnrTableBuildBoundary.next_operand_after E a F U reject passed.
Proof.
  intros * (f & w & s & t & k & J & L & Low & Later & Stack & Heap) Move Next.
  specialize (Next n f w s t k J L Stack Heap).
  subst M F.
  destruct (NativeUnrTableBuildCacheRestore.caller_cell _ _ _ _ _ _ _ _ Low Later Move)
    as (P & -> & cell & ->).
  intros n' f' w' s' t' k' J' R Frames Cells.
  assert (Same : k = k' /\ J = J').
  { unfold prepared_stack,division_stack in Frames. injection Frames. intros. split;congruence. }
  destruct Same as [<- <-].
  assert (Heap : update a cell L = R).
  { unfold prepared_memory,norm_memory,frame_at in Cells.
    cbn [born memory] in Cells. injection Cells. intros. congruence. }
  subst R. intros cl c rows x fields Q.
  unfold Q. rewrite NativeCxxHeapLogic.update_update. exact (Next cl c rows x fields).
Qed.

Definition advanced_direct cs i init es z a exit stack base sign own M n F w poly route amount parts :=
  let reg := NativeKernelLinearVariable.variable_registered
    (NativeUnrTableFreshTerms.constraints_only cs) w sign (Normalize.rfactors w sign parts) in
  let rows := [(0,amount)] in let x := factor_constant poly w route in
  caller_read_at (Nat.pred fuel_bound) i init es z a own n F M rows x
    (fun _ K R pre _ c => exists start d key ds limits G t,
      let St := Linear.with_value reg w sign t (Linear.mkE rows x) in
      clear_fields i init a start /\ through_calls i init start pre (cache_put a) /\
      recorded_cache i init es z a R pre /\ Normalize.read w sign t = poly /\
      fetch M (at_cell key) = Some (enc_typed w sign t) /\
      NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound) reg /\
      saved_model a M d key rows x (Nat.pred fuel_bound) fuel_bound R /\
      NativeKernelLinear.builder_at R a ds limits G fuel_bound St /\
      right_in_run i init es z a own exit stack base ds limits G St rows x K R c pre).

Definition advanced_wrap i init es z a exit stack base own n F N ys x :=
  caller_read_at (Nat.pred fuel_bound) i init es z a own n F N ys x
    (fun _ J R pre _ c => exists ds limits G B,
      NativeKernelLinear.builder_at R a ds limits G fuel_bound B /\
      recorded_cache i init es z a R pre /\
      right_in_run i init es z a own exit stack base ds limits G B ys x J R c pre).

Lemma advance_wrapped_factor : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own ret K N size, invocation_before i init es a size ->
  ~ builder_finish i init es z a own ret K N size ->
  forall first U n F M ys x,
  slot_from (tracked_read i init a (system_refusal i a ret K N)) a n F U ->
  NativeKernelLinearMembers.moved a U M ->
  saved_factor_caller i init es z a first own n F M ys x ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  advanced_wrap i init es z a ret K N own n F M ys x.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path own ret K N size Enter Stay.
  intros first U n F M ys x (prefix & L0 & u & Frame & Moved & _ & cl & _ & bound & env & places & Remaining & Tail) Bounded
    (f & w & s & t & k & J' & L & picks & H & c & R & Low & High & Stack & Heap & Move &
     Level & Retain & Rows & pre & Here & Given & start & ds & limits & G & B &
     Clear & Saved & Cache & Built & Divs & Variables & Room & Order & Fits & Constant).
  assert (Changed : NativeKernelLinearMembers.moved a L0 M).
  { destruct Moved as [old ->], Bounded as [fresh ->].
    exists fresh. apply NativeCxxHeapLogic.update_update. }
  pose proof (operand_after_registration (actual i) a n F L0 M _ _ Frame Changed Tail) as Next.
  specialize (Next n f w s t k J' L Stack Heap).
  assert (Before : division_guard None i init es z a (map division_row (Linear.sdivs B),Linear.svarmap B) start).
  { destruct first.
    - exact (initial_guard i init es z a Ready Ow Fit Earlier Prior start (Linear.svarmap B)
        Clear Variables (Linear.sdivs B) Divs).
    - destruct Clear as [Read Seen]. rewrite Divs. split;[exact Read|]. split;[|exact Variables].
      exact (untouched_field _ _ _ _ _ Ready Ow Fit Earlier Prior start F_divisions_ T_divisions
        (or_introl eq_refl) Seen). }
  assert (Space : cache_space B) by (destruct first;[exact (uncharged_space B Room)|exact Room]).
  pose proof (guard_after_save None i init es z a _ start pre Before Saved) as Guard.
  assert (Step : forall fields, NativeCxxLogic.below c R -> fetch R (at_cell a) = Some (VObj C_Builder fields) ->
    exists old fresh bound env places, NativeUnrTableBuildBoundary.remaining_facts a N bound env places /\
      NativeUnrTableBuildBoundary.after_operand_value (actual i) a k J' R c ys x
      (NativeUnrTableBuildBoundary.system_exit (actual i) a ret (Automatic a::K) ((a,old)::N) fresh)
      (NativeUnrTableBuildBoundary.system_exit (actual i) a ret (Automatic a::K) ((a,old)::N))
      (NativeUnrTableBuildBoundary.system_pass (actual i) a ret (Automatic a::K) ((a,old)::N) env places)).
  { destruct Move as [cell ->]. intros fields Below Obj. exists cl,cell,bound,env,places. split;[exact Remaining|].
    exact (Next cell c ys x fields Below Obj). }
  destruct (next_in_run i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    own ret K N size Enter Stay ds limits G B ys x k J' R c pre picks Built Space
    Order Fits Constant Cache Guard Here Given Step) as [Done|Later];[now left|].
  right. exists f,w,s,t,k,J',L,picks,H,c,R. do 8 (split;[assumption|]).
  exists pre. split;[exact Here|]. split;[exact Given|].
  exists ds,limits,G,B. exact (conj Built (conj Cache Later)).
Qed.

Lemma advance_direct : forall cs i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own ret K N size, invocation_before i init es a size ->
  ~ builder_finish i init es z a own ret K N size ->
  direct_step (slot_from (tracked_read i init a (system_refusal i a ret K N)) a)
    (advanced_direct cs i init es z a ret K N) (fun _ => False) (fun _ => advanced_wrap i init es z a ret K N) cs i init es z a
    (row_origin i init (List.length es) (fst (fst z)) op (src held mem)) own.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path own ret K N size Enter Stay.
  split;[exact (wrap_refused_on_stack _ _ _ _ _ Ready Ow Fit Earlier _ End own ret K N size Enter Stay)|].
  split;[exact (advance_wrapped_factor i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    own ret K N size Enter Stay)|].
  intros sign M n F w poly route amount parts Variables
    [(prefix & L0 & u & Frame & Moved & _ & cl & _ & bound & env & places & Remaining & Tail)
     (f & w' & s' & t' & k & J' & L & picks & H & c & R & Low & High & Stack & Heap & Move &
      Level & Retain & Rows & pre & Here & Given & start & d & key & ds & limits & G & t &
      Clear & Saved & Cache & Read & Typed & Original & Fits & Constant & Change & Built)].
  pose proof (operand_after_registration (actual i) a n F L0 M _ _ Frame Moved Tail) as Next.
  specialize (Next n f w' s' t' k J' L Stack Heap).
  set (reg := NativeKernelLinearVariable.variable_registered
    (NativeUnrTableFreshTerms.constraints_only cs) w sign (Normalize.rfactors w sign parts)).
  set (ys := [(0,amount)]). set (x := factor_constant poly w route).
  set (U := Linear.with_value reg w sign t (Linear.mkE ys x)).
  assert (Room : cache_space U).
  { apply uncharged_space. destruct w;change (1 <= 2);lia. }
  pose proof (initial_guard i init es z a Ready Ow Fit Earlier Prior start (Linear.svarmap reg)
    Clear (Variables start Clear) (Linear.sdivs reg) ltac:(destruct w;reflexivity)) as Before.
  pose proof (guard_after_save None i init es z a _ start pre Before Saved) as Guard.
  assert (Step : forall fields, NativeCxxLogic.below c R -> fetch R (at_cell a) = Some (VObj C_Builder fields) ->
    exists old fresh bound env places, NativeUnrTableBuildBoundary.remaining_facts a N bound env places /\
      NativeUnrTableBuildBoundary.after_operand_value (actual i) a k J' R c ys x
      (NativeUnrTableBuildBoundary.system_exit (actual i) a ret (Automatic a::K) ((a,old)::N) fresh)
      (NativeUnrTableBuildBoundary.system_exit (actual i) a ret (Automatic a::K) ((a,old)::N))
      (NativeUnrTableBuildBoundary.system_pass (actual i) a ret (Automatic a::K) ((a,old)::N) env places)).
  { destruct Move as [cell ->]. intros fields Below Obj. exists cl,cell,bound,env,places. split;[exact Remaining|].
    exact (Next cell c ys x fields Below Obj). }
  destruct (next_in_run i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    own ret K N size Enter Stay ds limits G U ys x k J' R c pre picks Built Room ltac:(repeat constructor) Fits Constant Cache Guard Here Given Step) as [Done|Later];[now left|].
  right. exists f,w',s',t',k,J',L,picks,H,c,R. do 8 (split;[assumption|]).
  exists pre. split;[exact Here|]. split;[exact Given|].
  exists start,d,key,ds,limits,G,t.
  exact (conj Clear (conj Saved (conj Cache (conj Read (conj Typed (conj Original
    (conj Change (conj Built Later)))))))).
Qed.

Definition expression_on_stack i init es z s a who ret J N cs :=
  dispatch_for (slot_from (tracked_read i init a (system_refusal i a ret J N)) a)
    (advanced_direct cs i init es z a ret J N) (fun _ => False) (fun _ => advanced_wrap i init es z a ret J N)
    (after_literal cs i init es z a /\ literal_caller cs i init es z a /\
    live_literal_with and cs i init es z a who ret J N)
    (fun _ _ _ _ _ _ _ => False) i init es z s a cs.

Lemma dispatch_retained : forall i init es r b site u tau cmd K own h a,
  let p := at_host i tau own h cmd K in let s := src own h in
  let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> calling (snd z) = Some p ->
  declaration_path i init es z s a -> first_builder_call i init es z a ->
  forall who ret J N size, invocation_before i init es a size ->
  ~ builder_finish i init es z a who ret J N size ->
  forall cs, polynomial_with i init es z a who (system_refusal i a ret J N) cs ->
  row_origin i init (List.length es) (fst r) cmd s \/ expression_on_stack i init es z s a who ret J N cs.
Proof.
  intros * Ready Ow Fit Earlier Prior End Path Call. intros * Before Stay cs.
  refine (dispatch_to_caller_with (slot_from (tracked_read i init a (system_refusal i a ret J N)) a)
    (advanced_direct cs i init es z a ret J N) (fun _ => False) (fun _ => advanced_wrap i init es z a ret J N) i init es r b site u tau cmd K own h a Ready Ow Fit Earlier Prior
    End Path Call cs (fun held M n k F ty w sign parts =>
      framed_site_for (slot_from (tracked_read i init a (system_refusal i a ret J N)) a)
        cs i init es a n k F ty w sign parts /\
      factor_source (tracked_read i init a (system_refusal i a ret J N)) a who held M k F ty w sign parts)
    (fun _ _ _ _ _ _ _ => False)
    _ _ _ _ _).
  { intros held M n k F ty w sign parts [_ [Equal _]]. subst held.
    exact (advance_direct cs i init es z a Ready Ow Fit Earlier Prior tau own h cmd K End Path
      who ret J N size Before Stay). }
  2: { intro Literal.
       destruct (literal_on_stack cs i init es z a Ready Ow Fit Earlier Prior tau own h cmd K End who ret J N Literal)
         as [Done|(After & Caller & Live)];[now left|].
       destruct (advance_literal cs i init es z a Ready Ow Fit Earlier Prior tau own h cmd K End Path who ret J N size Before Stay Live)
         as [Done|Later];[now left|right;exact (conj After (conj Caller Later))]. }
  intros held M n k F ty w sign parts [Site ReturnTo]. split;[exact Site|].
  intros picks cost original c answer Fuel Same Kind Returned.
  apply Stay. exact (index_refused_on_stack i init es z a Ready Ow Fit Earlier p End
    who held ret J N size M k F ty w sign parts n Before ReturnTo
    picks cost original c answer Fuel Same Kind Returned).
Qed.

Definition active_during i init es z s (history : nat -> Prop) :=
  exists a who ret J N size,
    declaration_path i init es z s a /\ first_builder_call i init es z a /\
    invocation_before i init es a size /\ ~ builder_finish i init es z a who ret J N size /\
    (older_dispatch i init es a -> history size) /\
    reading_for i init es z a who ret J N size
      (expression_on_stack i init es z s a who ret J N []) (expression_on_stack i init es z s a who ret J N).

Definition active_builder i init es z s := active_during i init es z s (fun _ => True).

(* The callback is reached only while the invocation is still pending.
   A rejected factor, including a failed conversion or division, has
   already gone through the handler and the shorter caller suffix. *)
Lemma select_during : forall i init es r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in let s := src own h in
  let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> at_table p = true ->
  forall history, pending_during i init es z own h history False ->
  row_origin i init (List.length es) (fst r) cmd s \/
  active_during i init es z s history.
Proof.
  intros * Ready Ow Fit Earlier Prior Table history (a & who & ret & J & N & size & Path & Call & Read & Before & Older & Stay).
  assert (End : calling (snd z) = Some p).
  { change ((if at_table p then Some p else None) = Some p). now rewrite Table. }
  destruct Read as [(cl & ty & since & Apart & Miss & Expression & Next)|
    (pre & x & rest & arm & st & picks & held & F & resume & L & tick &
     Split & Start & At & Tail & Seen & Model & Pending)].
  - destruct (dispatch_retained i init es r b site u tau cmd K own h a Ready Ow Fit Earlier Prior
      End Path Call who ret J N size Before Stay [] Next) as [Done|Live];[now left|right].
    exists a,who,ret,J,N,size. split;[exact Path|]. split;[exact Call|]. split;[exact Before|]. split;[exact Stay|]. split;[exact Older|].
    left. exists cl,ty,since. exact (conj Apart (conj Miss (conj Expression Live))).
  - assert (Cases : row_origin i init (List.length es) (fst r) cmd s \/
      pending_expression i init es z /\ older_dispatch i init es a \/
      resumed_constraint i init es z a /\ after_constraint_from i init es z a who ret J N Linear.empty
        (expression_on_stack i init es z s a who ret J N)).
    { destruct Pending as [Wait|(Returned & First & cs & cl & ty & since & Low & Reads & Miss & Taken & Next)].
      - right;now left.
      - destruct (dispatch_retained i init es r b site u tau cmd K own h a Ready Ow Fit Earlier Prior
          End Path Call who ret J N size Before Stay cs Next) as [Done|Live];[now left|right;right].
        split;[exact Returned|]. split;[exact First|]. exists cs,cl,ty,since.
        exact (conj Low (conj Reads (conj Miss (conj Taken Live)))). }
    destruct Cases as [Done|Advanced];[now left|right].
    exists a,who,ret,J,N,size. split;[exact Path|]. split;[exact Call|]. split;[exact Before|]. split;[exact Stay|]. split;[exact Older|].
    right. exists pre,x,rest,arm,st,picks,held,F,resume,L,tick.
    exact (conj Split (conj Start (conj At (conj Tail (conj Seen (conj Model Advanced)))))).
Qed.

Lemma pending_selection : forall i init es r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in let s := src own h in
  let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> at_table p = true ->
  pending_at i init es z own h False ->
  row_origin i init (List.length es) (fst r) cmd s \/
  active_builder i init es z s.
Proof.
  intros * Ready Ow Fit Earlier Prior Table.
  exact (select_during i init es r b site u tau cmd K own h Ready Ow Fit Earlier Prior Table (fun _ => True)).
Qed.

Definition dispatched_builder i init es z s :=
  exists a, declaration_path i init es z s a /\ first_builder_call i init es z a /\
    (resumed_miss i init es z a /\ (exists ty, root ty <> a /\
      expression_started i init es z a ty (Nat.pred fuel_bound) Linear.empty /\
      expression_dispatch i init es z s a []) \/ reached_impossible i init es z a /\
      (pending_expression i init es z \/ after_constraint i init es z a (expression_dispatch i init es z s a))).

Lemma pending_dispatch : forall i init es r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in let s := src own h in
  let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
  let n := List.length es in
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  pending_builder i init es z own h ->
  row_origin i init n (fst r) cmd s \/ (at_table p = true /\ dispatched_builder i init es z s).
Proof.
  intros * Ready Ow Fit Earlier Prior (a & Path & Call & Next).
  assert (Table : at_table p = true).
  { destruct Path as (prefix & r0 & flag & site0 & us & sigma & old & h0 & k & ret & frames &
      pc & pl & ps & goal & facts & kind & current & q & f & amount & fc & fl & post &
      r1 & b1 & s1 & u1 & rho & cmd1 & J & held1 & mem & _ & _ & _ & _ & _ & _ & _ & End & Here & _).
    exact (eq_trans (f_equal (fun state : NativeUnrTableRouting.point =>
      at_table (A.client_point (fst (snd state)))) End) Here). }
  assert (Current : calling (snd z) = Some p).
  { change ((if at_table p then Some p else None) = Some p). now rewrite Table. }
  destruct Next as [Hit|(pre & x & rest & arm & st & picks & owner & held & F & resume & L & clock &
     Split & Start & At & Tail & Seen & _ & Pending)].
  - destruct Hit as (History & ty & Apart & Read & Next).
    destruct (polynomial_dispatch i init es r b site u tau cmd K own h a Ready Ow Fit Earlier Prior
      Current Path Call [] Next) as [Done|Later];[now left|right;split;[exact Table|]].
    exists a. split;[exact Path|]. split;[exact Call|]. left. split;[exact History|].
    exists ty. exact (conj Apart (conj Read Later)).
  - assert (Remaining : row_origin i init n (fst r) cmd s \/
        pending_expression i init es z \/ after_constraint i init es z a (expression_dispatch i init es z s a)).
    { destruct Pending as [Wait|(Returned & who & ret & stack & M & FirstRequest & cs & cell & ty & since &
        Low & Reads & Miss & Read & Next)];[right;now left|].
      destruct (polynomial_dispatch i init es r b site u tau cmd K own h a Ready Ow Fit Earlier Prior
        Current Path Call cs Next) as [Done|Later];[now left|].
      right. right. split;[exact Returned|]. exists who,ret,stack,M. split;[exact FirstRequest|].
      exists cs,cell,ty,since. exact (conj Low (conj Reads (conj Miss (conj Read Later)))). }
    destruct Remaining as [Done|More'];[now left|right;split;[exact Table|]].
    exists a. split;[exact Path|]. split;[exact Call|]. right. split;[|exact More'].
    exists pre,x,rest,picks,owner,held,F,resume,L,clock. split;[exact Split|]. split;[exact Start|].
    split;[exists st;now rewrite At|exact (conj Tail Seen)].
Qed.

Theorem table_with_expression :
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
       dispatched_builder i init es z s /\
       (before_dispatch (initial i init) es -> row_origin i init n (fst r) cmd s))) ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/
   after_payment i init n (fst r) cmd s \/ after_subscript i init n (fst r) cmd s \/
   active_sum i init es z (fst r) cmd s \/ live_checker i init es z (fst r) cmd s) ->
  m7 sorted_table.
Proof.
  intro Other. apply table_with_polynomial.
  intros i init Ready pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Prior More Linear.
  apply (Other i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request Prior More).
  intro Live. destruct (Linear Live) as [Done|(Active & _ & FirstAt)];[now left|].
  pose proof (proj1 (proj2 View)) as Ow. pose proof (proj1 (proj2 (proj2 View))) as Fit.
  destruct (live_arithmetic_read i init es z (fst r) cmd own h Ready Ow Fit Earlier Prior Live)
    as [Done|[_ Pending]];[now left|].
  destruct (pending_dispatch i init es r b site u tau cmd K own h Ready Ow Fit Earlier Prior Pending)
    as [Done|[_ Later]];[now left|right;exact (conj Active (conj Later FirstAt))].
Qed.

From CppL Require NativeUnrDefinitionLoads.

Theorem table_on_checks :
  (forall ctx im init, let i := Check ctx im in ready i ->
   NativeKernelGuardEntry.full_depth (NativeObligations.limits ctx) = false ->
   forall pi es r b site u tau cmd K own h,
   let p := at_host i tau own h cmd K in let s := src own h in
   let d := (tau,Running cmd K s) in let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
   let n := List.length es in
   runs (initial i init) es z -> past_to i init pi d -> B.observes i p d ->
   earlier i init n -> owned_heap (fst r) ->
   (forall l, observed_receiver s cmd = Some l -> ~ known_read i init n (fst r) s l) ->
   requests_rows i init n (fst r) cmd s -> receivers_before i init n ->
   (match cmd with
    | Load q _ => ~ NativeUnrBufferCountOrigin.argument_slot i q
    | Invoke _ _ _ => needs_caller i init es z cmd s
    | _ => False
    end) ->
   (live_arithmetic i init es z (fst r) cmd own h ->
      row_origin i init n (fst r) cmd s \/
      (after_truth i init es z own h cmd /\
       dispatched_builder i init es z s /\
       (before_dispatch (initial i init) es -> row_origin i init n (fst r) cmd s))) ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/
   after_payment i init n (fst r) cmd s \/ after_subscript i init n (fst r) cmd s \/
   active_sum i init es z (fst r) cmd s \/ live_checker i init es z (fst r) cmd s) ->
  m7 sorted_table.
Proof.
  intro Other. apply table_with_expression.
  intros i init Ready pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Prior More Linear.
  pose proof View as (_ & Ow & _ & _ & G & Lead & _).
  destruct (NativeUnrDefinitionLoads.open_checks i G tau cmd K s Ow Lead init n (fst r) Request)
    as (ctx & im & Eq & Room). subst i.
  refine (Other ctx im init Ready Room pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request Prior _ Linear).
  destruct cmd; cbn [requests_rows] in Request; try contradiction.
  - destruct Request as (v & l & x & ds & k1 & events & data & node & t & w & tick & held & mem & frames &
      _ & _ & _ & Outside & _). exact (Outside I).
  - apply More. exact (proj1 Request).
Qed.

From CppL Require NativeUnrCheckCaller NativeUnrCheckResume.

Theorem table_from_calls :
  (forall ctx im init, let i := Check ctx im in ready i ->
   NativeKernelGuardEntry.full_depth (NativeObligations.limits ctx) = false ->
   forall pi es r b site u tau cmd K own h,
   let p := at_host i tau own h cmd K in let s := src own h in
   let d := (tau,Running cmd K s) in let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
   let n := List.length es in
   runs (initial i init) es z -> past_to i init pi d -> B.observes i p d ->
   earlier i init n -> owned_heap (fst r) ->
   (forall l, observed_receiver s cmd = Some l -> ~ known_read i init n (fst r) s l) ->
   requests_rows i init n (fst r) cmd s -> receivers_before i init n ->
   (match cmd with
    | Load q _ => ~ NativeUnrBufferCountOrigin.argument_slot i q
    | Invoke _ _ _ => needs_caller i init es z cmd s
    | _ => False
    end) ->
   (forall prefix e post previous flag st path picks held mem j args k J,
      let call := Invoke j args k in let first := at_host i picks held mem call J in
      let x := (previous,(A.outside flag st first,0)) in
      let now := (picks,Running call J (src held mem)) in let M := memory (src held mem) in
      es = prefix ++ e :: post -> runs (initial i init) prefix x -> runs x (e :: post) z ->
      past_to i init path now -> B.observes i first now ->
      NativeUnrDefinitionLoads.retained true true i (NativeUnrDefinitionLoads.captured_lambda true i) (snd now) ->
      NativeUnrCheckCaller.boundary j -> NativeUnrCheckCaller.bound_call M j args ->
      row_origin i init n (fst r) cmd s \/
      (at_table p = true /\
       (NativeUnrCheckResume.system_inputs M (Invoke j args) \/
        NativeUnrCheckResume.checker_inputs M (Invoke j args)))) /\
   (at_table p = true -> ~ before_dispatch (initial i init) es ->
    builder_at_request i init es z own h cmd -> dispatched_builder i init es z s ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/
   after_payment i init n (fst r) cmd s \/ after_subscript i init n (fst r) cmd s \/
   active_sum i init es z (fst r) cmd s \/ live_checker i init es z (fst r) cmd s)) ->
  m7 sorted_table.
Proof.
  intro Close. apply table_on_checks.
  intros ctx im init i Ready Room pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Prior More _.
  pose proof View as (_ & Ow & Fit & _).
  destruct (Close ctx im init Ready Room pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request Prior More)
    as [Inputs Continue].
  assert (Current : row_origin i init n (fst r) cmd s \/
      builder_at_request i init es z own h cmd /\ pending_builder i init es z own h).
  { refine (NativeUnrCheckResume.request_from_inputs i init es r b site u tau cmd K own h Ready Ow Fit I
      Run Earlier Request Prior _).
    intros prefix e post previous flag st path picks held mem j args k J call first x now M
      Cut Begin Rest Reached At Kept Hit Bound Advance.
    destruct (Inputs prefix e post previous flag st path picks held mem j args k J
      Cut Begin Rest Reached At Kept Hit Bound) as [Done|[Table Typed]];[now left|].
    exact (Advance Table Typed). }
  destruct Current as [Done|[Builder Pending]];[now left|].
  destruct (pending_dispatch i init es r b site u tau cmd K own h Ready Ow Fit Earlier Prior Pending)
    as [Done|[Table Progress]];[now left|].
  assert (History : needs_caller i init es z cmd s).
  { destruct cmd;try discriminate;exact More. }
  destruct History as [Quiet|(pre & u0 & v0 & picks & held & mem & frames & id & args & k & t & fs & returned &
    q & x & post & num & Short & _ & Start & At & _)].
  - destruct Progress as (a & Path & Call & _). left.
    exact (builder_until_dispatch i init es z a Ready Ow Fit Earlier Prior Quiet
      r b site u tau cmd K own h eq_refl Table Path Call).
  - refine (Continue Table _ Builder Progress).
    intro Quiet. pose proof (no_prior_table _ _ _ Run Quiet _ _ Start Short) as NoCall.
    change (calling v0 = None) in NoCall. rewrite At in NoCall. discriminate.
Qed.

From CppL Require NativeUnrCheckFailures.

(* Any mutating member older than this Builder now has a completed
   arithmetic invocation before the exact entry prefix. *)
Theorem table_with_history :
  (forall ctx im init, let i := Check ctx im in ready i ->
   NativeKernelGuardEntry.full_depth (NativeObligations.limits ctx) = false ->
   forall pi es r b site u tau cmd K own h,
   let p := at_host i tau own h cmd K in let s := src own h in
   let d := (tau,Running cmd K s) in let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
   let n := List.length es in
   runs (initial i init) es z -> past_to i init pi d -> B.observes i p d ->
   earlier i init n -> owned_heap (fst r) ->
   (forall l, observed_receiver s cmd = Some l -> ~ known_read i init n (fst r) s l) ->
   requests_rows i init n (fst r) cmd s -> receivers_before i init n ->
   (match cmd with
    | Load q _ => ~ NativeUnrBufferCountOrigin.argument_slot i q
    | Invoke _ _ _ => needs_caller i init es z cmd s
    | _ => False
    end) ->
   ~ row_origin i init n (fst r) cmd s ->
   (forall prefix e post previous flag st path picks held mem j args k J,
      let call := Invoke j args k in let first := at_host i picks held mem call J in
      let x := (previous,(A.outside flag st first,0)) in
      let now := (picks,Running call J (src held mem)) in let M := memory (src held mem) in
      es = prefix ++ e :: post -> runs (initial i init) prefix x -> runs x (e :: post) z ->
      past_to i init path now -> B.observes i first now ->
      NativeUnrDefinitionLoads.retained true true i (NativeUnrDefinitionLoads.captured_lambda true i) (snd now) ->
      NativeUnrCheckCaller.boundary j -> NativeUnrCheckCaller.bound_call M j args ->
      ((j = NativeUnrTableBuildSystemCall.system_variant /\ flag = false /\
        walk NativeUnrBufferEndpoint.point event NativeUnrTablePickedHost.non_table_step
          (B.initial i init) prefix first) \/
       (at_table p = true /\ NativeUnrCheckResume.returned_translation i init es z (S (List.length post)))) ->
      (at_table p = true ->
       NativeUnrCheckResume.system_inputs M (Invoke j args) \/
       NativeUnrCheckResume.checker_inputs M (Invoke j args) -> False) -> False) /\
   (at_table p = true -> ~ before_dispatch (initial i init) es ->
    builder_at_request i init es z own h cmd -> active_during i init es z s
      (fun size => NativeUnrCheckResume.returned_translation i init es z (List.length es - size)) -> False)) ->
  m7 sorted_table.
Proof.
  intro Close. apply NativeUnrCheckFailures.table_by_progress.
  intros ctx im init i Ready Room pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Prior More Missing.
  pose proof View as (_ & Ow & Fit & _).
  destruct (Close ctx im init Ready Room pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request Prior More Missing)
    as [Inputs Continue].
  refine (NativeUnrCheckResume.request_during i init es r b site u tau cmd K own h False
    Ready Ow Fit I Run Earlier Request Prior Inputs Missing _).
  intros Table Builder Pending.
  destruct (select_during i init es r b site u tau cmd K own h Ready Ow Fit Earlier Prior Table _ Pending)
    as [Done|Progress];[exact (Missing Done)|].
  refine (Continue Table _ Builder Progress).
  intro Quiet. destruct Progress as (a & who & ret & J & N & size & Path & Call & _).
  exact (Missing (builder_until_dispatch i init es z a Ready Ow Fit Earlier Prior Quiet
    r b site u tau cmd K own h eq_refl Table Path Call)).
Qed.

Theorem table_with_active_builder :
  (forall ctx im init, let i := Check ctx im in ready i ->
   NativeKernelGuardEntry.full_depth (NativeObligations.limits ctx) = false ->
   forall pi es r b site u tau cmd K own h,
   let p := at_host i tau own h cmd K in let s := src own h in
   let d := (tau,Running cmd K s) in let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
   let n := List.length es in
   runs (initial i init) es z -> past_to i init pi d -> B.observes i p d ->
   earlier i init n -> owned_heap (fst r) ->
   (forall l, observed_receiver s cmd = Some l -> ~ known_read i init n (fst r) s l) ->
   requests_rows i init n (fst r) cmd s -> receivers_before i init n ->
   (match cmd with
    | Load q _ => ~ NativeUnrBufferCountOrigin.argument_slot i q
    | Invoke _ _ _ => needs_caller i init es z cmd s
    | _ => False
    end) ->
   ~ row_origin i init n (fst r) cmd s ->
   (forall prefix e post previous flag st path picks held mem j args k J,
      let call := Invoke j args k in let first := at_host i picks held mem call J in
      let x := (previous,(A.outside flag st first,0)) in
      let now := (picks,Running call J (src held mem)) in let M := memory (src held mem) in
      es = prefix ++ e :: post -> runs (initial i init) prefix x -> runs x (e :: post) z ->
      past_to i init path now -> B.observes i first now ->
      NativeUnrDefinitionLoads.retained true true i (NativeUnrDefinitionLoads.captured_lambda true i) (snd now) ->
      NativeUnrCheckCaller.boundary j -> NativeUnrCheckCaller.bound_call M j args ->
      ((j = NativeUnrTableBuildSystemCall.system_variant /\ flag = false /\
        walk NativeUnrBufferEndpoint.point event NativeUnrTablePickedHost.non_table_step
          (B.initial i init) prefix first) \/
       (at_table p = true /\ NativeUnrCheckResume.returned_translation i init es z (S (List.length post)))) ->
      (at_table p = true ->
       NativeUnrCheckResume.system_inputs M (Invoke j args) \/
       NativeUnrCheckResume.checker_inputs M (Invoke j args) -> False) -> False) /\
   (at_table p = true -> ~ before_dispatch (initial i init) es ->
    builder_at_request i init es z own h cmd -> active_builder i init es z s -> False)) ->
  m7 sorted_table.
Proof.
  intro Close. apply table_with_history.
  intros ctx im init i Ready Room pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Prior More Missing.
  destruct (Close ctx im init Ready Room pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request Prior More Missing)
    as [Inputs Continue].
  split;[exact Inputs|]. intros Table PriorCall Builder.
  intros (a & who & ret & J & N & size & Path & Call & Before & Stay & _ & Read).
  refine (Continue Table PriorCall Builder _).
  exists a,who,ret,J,N,size. split;[exact Path|]. split;[exact Call|].
  split;[exact Before|]. split;[exact Stay|]. split;[intros;exact I|exact Read].
Qed.

From CppL Require NativeUnrCheckInputs.

Theorem table_from_checked_inputs :
  (forall ctx im init, let i := Check ctx im in ready i ->
   NativeKernelGuardEntry.full_depth (NativeObligations.limits ctx) = false ->
   forall pi es r b site u tau cmd K own h,
   let p := at_host i tau own h cmd K in let s := src own h in
   let d := (tau,Running cmd K s) in let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
   let n := List.length es in
   runs (initial i init) es z -> past_to i init pi d -> B.observes i p d ->
   earlier i init n -> owned_heap (fst r) ->
   (forall l, observed_receiver s cmd = Some l -> ~ known_read i init n (fst r) s l) ->
   requests_rows i init n (fst r) cmd s -> receivers_before i init n ->
   (match cmd with
    | Load q _ => ~ NativeUnrBufferCountOrigin.argument_slot i q
    | Invoke _ _ _ => needs_caller i init es z cmd s
    | _ => False
    end) ->
   ~ row_origin i init n (fst r) cmd s ->
   (forall q f, cmd = Load q f -> ~ NativeUnrCheckInputs.settled_load i init es z) /\
   (at_table p = true -> ~ before_dispatch (initial i init) es ->
    builder_at_request i init es z own h cmd -> active_during i init es z s
      (fun size => NativeUnrCheckResume.ordinary_translation i init es z d (List.length es - size)) -> False)) ->
  m7 sorted_table.
Proof.
  intro Close. apply table_with_history.
  intros ctx im init i Ready Room pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Prior More Missing.
  pose proof View as (_ & Ow & Fit & _).
  destruct (Close ctx im init Ready Room pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request Prior More Missing)
    as [Loads Continue].
  split.
  - exact (NativeUnrCheckInputs.request_settled ctx im init es r b site u tau cmd K own h
      Ready Ow Fit Earlier Request Prior Loads).
  - intros Table Late At (a & who & ret & J & N & size & Path & Call & Before & Stay & Older & Read).
    apply (Continue Table Late At).
    exists a,who,ret,J,N,size.
    refine (conj Path (conj Call (conj Before (conj Stay (conj _ Read))))).
    intro Dispatch. exact (NativeUnrCheckResume.ordinary_before_table i init es r b site u tau cmd K own h
      Ready Ow Fit Earlier Table _ (Older Dispatch)).
Qed.
