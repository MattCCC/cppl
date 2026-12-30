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
  destruct Operation as
    [(events & picks & out & L & key & t & w & sign & F & next0 & Walk & Back & Cache & Valid & Key & cl & Prepared)|
     (events & picks & out & L & n & F & resume & Walk & Back & Model)].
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
      Shape Before AtCall After Back End Table Model) as [Done|Next];[now left|].
    right. split.
    + right. split;[|exact Next]. exists (prefix ++ events),pt,rest,picks,own,out,F,resume,L,n.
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

Lemma no_variable_receipt : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall a R v back, reads_from i init a n ->
  ~ NativeUnrTableFieldFrame.member_saved i init n (vars a) R v back.
Proof.
  intros * Ready Ow Fit Earlier Prior a R v back No
    (pre & u & node & tau & own & h & K & id & args & k & site & fs & out &
     Lt & Run & Call & _ & _ & Mut & Target & _).
  assert (Args : exists val tail, args = RLoc (vars a) :: val :: tail).
  { destruct Target as [[_ [(j & q & vs & done & _ & Eq & _)|
        [(key & done & Eq)|(c & addr & idx & done & _ & Eq)]]]|(c & addr & idx & done & _ & Eq)];
      injection Eq as _ -> _;do 2 eexists;reflexivity. }
  destruct Args as (val & tail & ->).
  destruct (prior_link (storage_at_launch NativeUnrTableCacheTag.launched_cache)
     _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _ Lt Run Call)
    as (pi & Past & View & _ & Link).
  destruct (receiver_read _ _ _ _ _ _ _ _ _ Link) as [obj Read].
  assert (Seen : client_at i (at_host i tau own h (Invoke id (RLoc (vars a)::val::tail) k) K)
      (tau,Running (Invoke id (RLoc (vars a)::val::tail) k) K (src own h))).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read (running_below _ _ _ _ _ _ _ _ Seen)) as Time.
  assert (Old : a < NativeUnrTableRouting.clock (u,node)).
  { destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i)) (begun i init)
      (Stay _ _ _ _) (Nat.lt_le_incl _ _ Lt) (Reached _ _ _ _ _ _ _)
      (P.first _ _ _ Ow Fit)) as (pi1 & d & _ & Actual & _).
    destruct (called _ _ Call) as (b & old & p & rs & replies & -> & Table).
    unfold NativeUnrTableRouting.clock. rewrite <- (P.on_time _ _ _ Actual).
    set (cmd := Invoke id (RLoc (vars a)::val::tail) k) in *.
    change (B.observes i p d /\ p = at_host i tau own h cmd K /\ rs = []) in Actual.
    destruct Actual as [Base [-> _]].
    rewrite (running_source i tau own h cmd K d Base). exact Time. }
  specialize (No _ _ _ _ _ _ _ _ _ Run Lt Old Call). congruence.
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

Lemma first_variable_origin : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in let s := src own h in
  z = (r,(A.Point (b,AtClient site p) p [] u,0)) ->
  declaration_path i init es z s a ->
  factor_at i init es z a [] ->
  row_origin i init (List.length es) (fst r) cmd s.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path
    (prefix & x & rho & held & mem & J & f & tail & ty & q & n & w & sign & key & k & M & c &
     ds & limits & G & budget & Cut & Start & Rem & Call & Here & Model & Valid & Key &
     Empty & Tick & Low & Site & Reads).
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

Definition variable_miss i init es z a :=
  exists prefix entry suffix tau own h K f tail ty q n w s u k M c ds limits G r,
    let cmd := on_miss a (borrowed ty q) n f tail in
    let frames := Automatic f :: division_stack n k K in
    let first := at_host i tau own h cmd frames in
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\ runs entry suffix z /\
    (exists site, snd entry = (A.outside false site first,0)) /\
    client_at i first (tau,Running cmd frames (State M c)) /\
    NativeKernelLinear.builder_at M a ds limits G r Linear.empty /\
    NativeKernelLinearValues.key_fits (w,s,u) /\ fetch M (at_cell f) = Some (enc_typed w s u) /\
    fetch M (vars a) = Some (map_value T_variables []) /\ S f <= c /\ a < f /\
    kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) /\
    reads_from i init a (List.length prefix).

Lemma variable_find_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall r b site u tau cmd K own h e rest,
  let p := at_host i tau own h cmd K in let s := src own h in
  z = (r,(A.Point (b,AtClient site p) p [] u,0)) ->
  calling (snd z) = Some p ->
  declaration_path i init es z s a ->
  factor_at i init es z a (e::rest) ->
  row_origin i init (List.length es) (fst r) cmd s \/ variable_miss i init es z a.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Eq End Path
    (prefix & [data node] & rho & held & mem & J & f & tail & ty & q & n & w & sign & key & k & M & c &
     ds & limits & G & budget & Cut & Start & Rem & Here & At & Model & Valid & Key &
     Empty & Tick & Low & Site & Reads).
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
    pose proof (member_reads i init a pre pt last st1 fs1 out1 _ picks held live top 134
      [RLoc (vars a)] resume Reach Call eq_refl eq_refl Found1 Text1 Read) as FromEnd.
    rewrite !length_app,Nat.add_assoc. rewrite <- length_app in FromEnd |- *.
    exact (client_reads _ _ _ (pre ++ fs1) _ _ _ _ (routed_join _ _ _ _ _ Reach Head1)
      (ex_intro _ out1 eq_refl) Walk1 FromEnd).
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
       (exists a, declaration_path i init es z s a /\ first_builder_call i init es z a /\
         (resumed_miss i init es z a /\ (exists ty, root ty <> a /\
           expression_started i init es z a ty (Nat.pred fuel_bound) Linear.empty /\
           (literal_request i init es z a \/ variable_miss i init es z a)) \/ reached_impossible i init es z a /\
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
  intro Live. destruct (Linear Live) as [Done|(Active & _ & FirstAt)];[now left|].
  pose proof (proj1 (proj2 View)) as Ow. pose proof (proj1 (proj2 (proj2 View))) as Fit.
  destruct (live_arithmetic_read i init es z (fst r) cmd own h Ready Ow Fit Earlier Prior Live)
    as [Done|[_ (a & Path & Call & Next)]];[now left|].
  assert (Table : at_table p = true).
  { destruct Path as (prefix & r0 & flag & site0 & us & sigma & old & h0 & k & ret & frames &
      pc & pl & ps & goal & facts & kind & current & q & f & amount & fc & fl & post &
      r1 & b1 & s1 & u1 & rho & cmd1 & J & held1 & mem & _ & _ & _ & _ & _ & _ & _ & End & Here & _).
    exact (eq_trans (f_equal (fun state : NativeUnrTableRouting.point =>
      at_table (A.client_point (fst (snd state)))) End) Here). }
  assert (Current : calling (snd z) = Some p).
  { change ((if at_table p then Some p else None) = Some p). now rewrite Table. }
  destruct Next as [Hit|(pre & x & rest & arm & st & picks & owner & held & F & resume & L & clock &
     Split & Start & At & Tail & Seen & Model)].
  - destruct Hit as (History & ty & Apart & Read & Next).
    assert (Remaining : row_origin i init n (fst r) cmd s \/
       literal_request i init es z a \/ variable_miss i init es z a).
    { destruct Next as [Literal|([|j tail] & Find)].
      - right. now left.
      - left. exact (first_variable_origin i init es z a Ready Ow Fit Earlier Prior
          r b site u tau cmd K own h eq_refl Path Find).
      - destruct (variable_find_in_run i init es z a Ready Ow Fit Earlier Prior
          r b site u tau cmd K own h j tail eq_refl Current Path Find) as [Done|Later];[now left|right;now right]. }
    destruct Remaining as [Done|Later];[now left|].
    right. split;[exact Active|]. split;[|exact FirstAt].
    exists a. split;[exact Path|]. split;[exact Call|]. left. split;[exact History|].
    exists ty. exact (conj Apart (conj Read Later)).
  - destruct (impossible_in_run i init es z a Ready Ow Fit Earlier Prior pre x rest arm st picks owner held F
      resume L clock r b site u tau cmd K own h Split Start At Tail Seen eq_refl Table Model)
      as [Done|Pending];[now left|].
    right. split;[exact Active|]. split;[|exact FirstAt].
    exists a. split;[exact Path|]. split;[exact Call|]. right. split;[|exact Pending].
    exists pre,x,rest,picks,owner,held,F,resume,L,clock. split;[exact Split|]. split;[exact Start|].
    split;[exists st;now rewrite At|exact (conj Tail Seen)].
Qed.
