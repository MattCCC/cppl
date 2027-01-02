From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine
  NativeUnrTableLogic NativeUnrTableSearch NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection
  NativeUnrTableClientPath NativeUnrTableBuildProposition NativeUnrTableBuildEqualityInputs
  NativeUnrTableBuildLinks NativeUnrTableBuildFactOperands NativeUnrTableBuildPrefix NativeUnrTableValueLookup
  NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixFlow NativeUnrTableBirth NativeUnrTableCache
  NativeUnrTablePathStep NativeUnrTableRegistrationConstrain NativeUnrTableBuildFacts NativeUnrTableBuildEntry
  NativeUnrTableAgreement NativeUnrTableStored NativeUnrTableRegistrationInput
  NativeUnrTableCompared NativeUnrTablePathConvertText NativeUnrTableRegistrationBound
  NativeUnrTableBuildRequest NativeUnrTableBuildSystem NativeUnrTableBuildNormalPair
  NativeUnrTableBuildNormalized NativeUnrTableBuildNormalCompare NativeUnrTableBuildTruthTests
  NativeUnrTableBuildTruthCall NativeUnrTableBuildTruth NativeUnrTableBuildTruthEntry NativeUnrTableBuildTruthNegation
  NativeUnrTableBuildTruthComparison NativeUnrTableBuildRepresentable NativeUnrTableBuildTruthDispatch
  NativeUnrTableBuildTruthLiteral NativeUnrTableArguments
  NativeUnrTableRangeSteps NativeUnrTableIndexGuard.
From CppL Require NativeUnrTableStorage NativeCxxLogic NativeKernelTrees NativeKernelLinear NativeKernelLinearValues
  NativeKernelLinearSystem NativeUnrTableLastCache NativeUnrTableArguments NativeUnrTableBuilder
  NativeUnrSource NativeUnrRun NativeUnrBufferHost NativeUnrBufferEndpoint NativeUnrTableStack
  NativeUnrBufferSource NativeUnrBufferAgreement NativeUnrTableSecured NativeKernelSubtractDiagnostic NativeUnrTablePathRepeat Linear Syntax.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).
Local Abbreviation cache_field a := (NativeCxxValue.member (at_cell a) F_values_).

Lemma builder_unwind : forall E d err k K M,
  passage E [] (Unwound err (Caller k :: K) (State M d)) (Unwound err K (State M d)).
Proof. intros. refine (crossing _ _ (Action Unwind) _ _ _ _ _ _);[exact I|intros;reflexivity|apply resting]. Qed.

Lemma copied_failure : forall E v c e,
  refusal E v c = Some e -> NativeCxxLogic.only_allocation e.
Proof.
  intros * Err. unfold refusal in Err. destruct (owns_storage v);[exact (serve_kind _ _ _ _ _ Err)|discriminate].
Qed.

Lemma rejected_failure : forall E f err e,
  rejected_type E f err = Thrown e -> NativeCxxLogic.only_allocation e.
Proof.
  intros * Eq. unfold rejected_type in Eq. destruct (owns_storage err);[|discriminate].
  destruct (serve E (S f) 0 (copy_needs err)) eqn:Bad;[|discriminate].
  injection Eq as ->. exact (serve_kind _ _ _ _ _ Bad).
Qed.

Lemma translation_exit : forall E c err, allocation_exit (translation_failure E c err).
Proof.
  intros. unfold translation_failure. destruct (refusal E err (S c)) eqn:Bad;
    [exact (copied_failure _ _ _ _ Bad)|exact I].
Qed.

(* Both exits of a failed translation have a fixed meaning, independent
   of the arithmetic problem. Retain the CoreError in the normal case. *)
Definition rejected_system (answer : ending rv) :=
  allocation_exit answer /\ forall ds limits G Fs P, system_result ds limits G Fs P answer.

Lemma translation_rejected : forall E c err, core_error err -> rejected_system (translation_failure E c err).
Proof.
  intros * Err. split;[apply translation_exit|]. intros.
  unfold translation_failure. destruct (refusal E err (S c)) eqn:Bad.
  - exact (copied_failure _ _ _ _ Bad).
  - right. exists err. now split.
Qed.

Lemma builder_rejection : forall E a err f k K M env places ret start,
  let leave := fun v => Leave (ret (CReturn v)) in
  builder_answer a env places (fun u => Leave (ret u)) k ->
  core_error err ->
  passage E (rejection_cost f err) start
    (ends Return (Caller k::K) (State M (rejection_clock f err)) (rejected_type E f err)) ->
  exists price d result, f <= d /\ rejected_system result /\ passage E price start (ends leave K (State M d) result).
Proof.
  intros * (_ & Refuse) Error Exit.
  set (d := rejection_clock f err) in *.
  assert (Later : f < d) by (unfold d,rejection_clock;destruct (owns_storage err);lia).
  destruct (rejected_type E f err) as [v|e] eqn:Decision.
  - assert (Eq : v = rejected err).
    { unfold rejected_type in Decision. destruct (owns_storage err);[destruct (serve E (S f) 0 (copy_needs err))|];
        congruence. }
    subst v. exists (rejection_cost f err ++ copy_request err (S d)),(after err (S d)),(translation_failure E d err).
    split;[unfold after;destruct (owns_storage err);lia|].
    split;[now apply translation_rejected|].
    eapply passage_join;[exact Exit|].
    eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|].
    exact (Refuse E K M d err Error).
  - exists (rejection_cost f err),d,(Thrown e). split;[lia|].
    split;[split;[|intros];exact (rejected_failure _ _ _ _ Decision)|].
    rewrite <- (app_nil_r (rejection_cost f err)). exact (passage_join _ _ _ _ _ _ Exit (builder_unwind E d e k K M)).
Qed.

Lemma decline_operand : forall E refute a p n M q w s K k f prior env places ret,
  let N := eq_store M n q w s in
  let F := equality_frame n (Caller k::K) in
  let leave := fun v => Leave (ret (CReturn v)) in
  builder_answer a env places (fun u => Leave (ret u)) k ->
  early_value prior ->
  exists price d result, f <= d /\ rejected_system result /\
    passage E price (ends (proposition_lhs refute a p n) F (State N f) prior)
      (ends leave K (State M d) result).
Proof.
  intros * Reply Declined.
  destruct prior as [v|e].
  2: { exists [],f,(Thrown e). split;[lia|]. split;[split;[|intros];exact Declined|]. apply pass_drop,pass_drop,builder_unwind. }
  destruct Declined as (err & -> & Error).
  exact (builder_rejection E a err f k K M env places ret _ Reply Error
    (reject_expression refute E a p n M q w s (Caller k::K) f err LeftValue Error)).
Qed.

Lemma decline_normal : forall E refute a p n M q K k f prior loc env places ret,
  let where_ := option_map fst loc in
  let R := normal_locals loc (eq_store M n q 1 false) in
  let J := normal_frames where_ (equality_frame n (Caller k::K)) in
  let leave := fun v => Leave (ret (CReturn v)) in
  builder_answer a env places (fun u => Leave (ret u)) k ->
  normalization_stopped prior ->
  exists price d result, f <= d /\ (allocation_exit prior -> allocation_exit result) /\
    passage E price (ends (normal_cont refute a p n where_) J (State R f) prior)
      (ends leave K (State M d) result).
Proof.
  intros * Reply Declined. destruct prior as [v|e].
  - destruct Declined as (err & -> & Error).
    destruct (builder_rejection E a err f k K M env places ret _ Reply Error
      (reject_normal refute E a p n M q (Caller k::K) f err loc Error)) as (qs & d & result & Later & Only & Exit).
    exists qs,d,result. exact (conj Later (conj (fun _ => proj1 Only) Exit)).
  - exists [],f,(Thrown e). split;[lia|].
    split;[exact (fun x => x)|].
    destruct loc as [[j t]|];cbn [J R ends where_ option_map normal_frames normal_locals equality_frame
      eq_store eq_memory normal_slot]; repeat apply pass_drop; apply builder_unwind.
Qed.

(* Missing entries can occur under another call to value.  Restore that
   caller's continuation and stack before propagating its result. *)
Definition return_lookup E n F L k K M (accept : ending rv -> Prop) :=
  forall d answer, early_value answer ->
  exists price clock result, d <= clock /\ accept result /\
    passage E price (ends (fun v => prepared_exit n (CReturn v)) F (State L d) answer)
      (ends k K (State M clock) result).

Definition failed_lookup E n F L ret K M :=
  return_lookup E n F L (fun v => Leave (ret (CReturn v))) K M rejected_system.

Definition value_frame a n F L :=
  exists f w sign t k K M, a < n /\ S (S n) <= f /\
    F = prepared_stack f (key_cell t f) (division_stack n k K) /\
    L = prepared_memory (memory (frame_at a M n true)) f w sign t.

Definition prepared_lookup_for a key L k w sign t E F ret K M r St accept term ty :=
  exists n f ds limits G,
    k = cache_resume (prepared_env a term ty n f key) (prepared_exit n) /\
    NativeKernelLinear.builder_at L a ds limits G r St /\
    fetch L (at_cell f) = Some (norm_value t) /\ fetch L ty = Some (type_value w sign) /\
    root ty <> a /\ return_lookup E n F L ret K M accept /\ value_frame a n F L.

Definition prepared_lookup a key L k w sign t E F ret K M r St :=
  exists term ty, prepared_lookup_for a key L k w sign t E F
    (fun v => Leave (ret (CReturn v))) K M r St rejected_system term ty.

From CppL Require NativeUnrTableBuildCacheRestore NativeUnrTableVariableLayout
  NativeKernelLinearMembers NativeCxxHeapLogic.

From CppL Require NativeUnrTableBuildFactCompare.

(* In all the paired tests the returned operand is installed at the
   current clock. Only the boolean fallback installs the expected bit
   locally. All other tests immediately ask value for their right side. *)
Definition rejected_right (reject : nat -> config -> Prop) k K M :=
  forall d err, NativeKernelInterface.core_error err ->
    reject d (ends k K (State M d) (value_error err)).

Definition system_exit E a ret K M (cl : cell) d start :=
  exists price clock answer, d <= clock /\ rejected_system answer /\
    passage E price start (ends (fun v => Leave (ret (CReturn v))) K (State (update a cl M) clock) answer).

Definition right_callback a c ret K R :=
  (exists refute p n, ret = proposition_rhs refute a p n c) \/
  (exists p n b o holds, ret = compare_rhs a p n c /\ a < n /\ root b <> a /\
    fetch R (at_cell (S (S n))) = Some (VPtr (Some b)) /\
    fetch R (NativeCxxValue.member b F_op) = Some (encoded_op o) /\
    fetch R (at_cell n) = Some (VBool holds) /\ Linear.is_comparison o = true) \/
  exists b call J, K = Caller call :: J /\ ret = NativeUnrTableBuildOperands.from_rhs (at_cell a) b c.

Definition right_dispatch a c d K cmd F tick :=
  (exists call, NativeUnrTableBuildFactCompare.comparison_return call /\
    tick = S (S d) /\ F = Automatic d :: Automatic c :: K /\
    ((exists refute, cmd = NativeUnrTableBuildFactCompare.compare_operands refute a
        (NativeUnrTableBuildFactCompare.expression_pointer c)
        (NativeUnrTableBuildFactCompare.expression_pointer d) call) \/
     exists o holds, Linear.is_comparison o = true /\ cmd = comparison_action o holds a c d call)) \/
  exists b call J, K = Caller call :: J /\ tick = S d /\
    F = NativeUnrTableBuildOperands.ub_stack c d call J /\
    cmd = NativeUnrTableBuildOperands.ub_run (at_cell a) b c d.

Lemma use_right : forall E a c k K R,
  right_callback a c k K R -> NativeCxxLogic.below c R -> a < c ->
  forall rows x ys y d Q fields,
  c < d -> fetch Q (at_cell a) = Some (VObj C_Builder fields) ->
  (forall p, root p <> a -> fetch Q p = fetch R p) ->
  let N := NativeUnrTableBuildText.held_sub c rows x Q in
  let L := NativeUnrTableBuildText.held_sub d ys y N in
  exists cmd F tick, right_dispatch a c d K cmd F tick /\
    passage E [] (Running (k (NativeUnrTableSubtractText.successful ys y)) (Automatic c::K) (State N d))
      (Running cmd F (State L tick)).
Proof.
  intros * Back Below Early. intros rows x ys y d Q fields Late Obj Same N L.
  assert (Kept : forall p v, root p <> a -> fetch R p = Some v -> fetch L p = Some v).
  { intros p v Different Read. pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Below).
    unfold L,N,NativeUnrTableBuildText.held_sub. rewrite !NativeCxxLogic.fetch_there by lia.
    now rewrite Same. }
  assert (Builder : fetch L (at_cell a) = Some (VObj C_Builder fields)).
  { unfold L,N,NativeUnrTableBuildText.held_sub.
    rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell];lia). exact Obj. }
  destruct Back as [(refute & p & n & ->)|
    [(p & n & b & o & holds & -> & Older & Away & Ptr & Op & Flag & Cmp)|(b & call & J & -> & ->)]].
  - destruct (NativeUnrTableBuildFactCompare.call_compare E refute a p n c d K Q rows x ys y fields Builder Late)
      as (call & Restore & Text).
    do 3 eexists. split;[|exact Text]. left. exists call. split;[exact Restore|].
    split;[reflexivity|]. split;[reflexivity|]. left. now exists refute.
  - destruct (switch_call E a p n c d K Q rows x ys y fields b o holds Builder Late
      (Kept (at_cell (S (S n))) _ ltac:(change (S (S n) <> a);lia) Ptr)
      (Kept (NativeCxxValue.member b F_op) _ Away Op) (Kept (at_cell n) _ ltac:(change (n <> a);lia) Flag) Cmp) as (call & Restore & Text).
    do 3 eexists. split;[|exact Text]. left. exists call. split;[exact Restore|].
    split;[reflexivity|]. split;[reflexivity|]. right. now exists o,holds.
  - do 3 eexists. split.
    2: { exact (NativeUnrTableBuildOperands.rhs_returned E Q (at_cell a) b c d rows ys x y call J). }
    right. exists b,call,J. repeat split.
Qed.

Definition after_operand_value E a k K M c rows x reject
    (changed : cell -> nat -> config -> Prop)
    (passed : cell -> nat -> NativeCxxLogic.heap -> config -> Prop) :=
  let L := NativeUnrTableBuildText.held_sub c rows x M in
  let start := Running (k (NativeUnrTableSubtractText.successful rows x)) K (State M c) in
  (exists term ty ret y w sign,
    fetch M term = Some (enc_of_term y) /\ root term <> a /\ NativeKernelTrees.term_fits y /\
    fetch M ty = Some (type_value w sign) /\ root ty <> a /\ fits_width w /\
    right_callback a c ret K M /\
    rejected_right reject ret (Automatic c :: K) L /\
    (exists take, k (NativeUnrTableSubtractText.successful rows x) =
       Begin (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression rows x)) take) /\
    passage E [] start (Running (builder_value a term ty ret) (Automatic c::K) (State L (S (S c))))) \/
  (exists bit ret, boolean_return ret /\
    (exists p n d, k = boolean_reply a p n d) /\
    (forall f err, core_error err ->
      reject f (ends ret (Automatic (S c)::Automatic c::K) (State (expected_heap L (S c) bit) f)
        (Normal (rejected err)))) /\
    (forall cl f err, core_error err ->
      changed cl f (ends ret (Automatic (S c)::Automatic c::K)
        (State (update a cl (expected_heap L (S c) bit)) f) (Normal (rejected err)))) /\
    (forall cl f fields, contents cl = VObj C_Builder fields ->
      passed cl f (expected_heap L (S c) bit) (ends ret (Automatic (S c)::Automatic c::K)
        (State (update a cl (expected_heap L (S c) bit)) f) (Normal (accepted VUnit)))) /\
    @NativeUnrTableClientPath.following BeforeGive event NativeUnrTableSubtractReference.ask_event
      NativeUnrTableSubtractReference.write_event E
      [ChangeCell false (NativeUnrTableSubtractText.constant_field (at_cell (S c))) (V_wide (expected_bit bit))]
      start (Running (NativeUnrTableBuildFactCompare.compare_operands false a
      (NativeUnrTableBuildFactCompare.expression_pointer c) (at_cell (S c)) ret)
      (Automatic (S c)::Automatic c::K) (State (expected_heap L (S c) bit) (S (S (S c)))))).

Definition take_operand E a k K M (reject : cell -> nat -> config -> Prop) (passed : cell -> nat -> NativeCxxLogic.heap -> config -> Prop) :=
  forall cl c rows x fields,
    let R := update a cl M in
    NativeCxxLogic.below c R -> fetch R (at_cell a) = Some (VObj C_Builder fields) ->
    after_operand_value E a k K R c rows x (reject cl) reject passed.

Lemma take_operand_map : forall E a k K M old passed (new : cell -> nat -> config -> Prop) (done : cell -> nat -> NativeCxxLogic.heap -> config -> Prop),
  take_operand E a k K M old passed ->
  (forall cl d start, old cl d start -> new cl d start) ->
  (forall cl d source start fields, contents cl = VObj C_Builder fields ->
    passed cl d source start -> done cl d source start) ->
  take_operand E a k K M new done.
Proof.
  intros * Take Lift Finish cl c rows x fields R Below Obj.
  destruct (Take cl c rows x fields Below Obj) as
    [(term & ty & ret & y & w & sign & Read & Away & Small & TypeAt & Apart & Width & Back & Fail & Go)|(bit & ret & Back & Frame & Fail & Updated & Accepted & Go)].
  - left. exists term,ty,ret,y,w,sign. do 7 (split;[assumption|]).
    split;[|exact Go]. intros d err Error. exact (Lift cl d _ (Fail d err Error)).
  - right. exists bit,ret. split;[exact Back|]. split;[exact Frame|].
    split;[intros f err Error;exact (Lift cl f _ (Fail f err Error))|].
    split;[intros cell f err Error;exact (Lift cell f _ (Updated cell f err Error))|].
    split;[|exact Go]. intros cell f fields' Value.
    exact (Finish cell f _ _ fields' Value (Accepted cell f fields' Value)).
Qed.

Definition next_operand_after E a F L reject passed :=
  forall n f w s t k K M,
    F = prepared_stack f (key_cell t f) (division_stack n k K) ->
    L = prepared_memory (memory (frame_at a M n true)) f w s t ->
    take_operand E a k K M reject passed.

Lemma take_restored : forall E a n f w s t k J N R r reject passed,
  took_level a N r R -> take_operand E a k J N reject passed ->
  next_operand_after E a (prepared_stack f (key_cell t f) (division_stack n k J))
    (prepared_memory (memory (frame_at a R n true)) f w s t) reject passed.
Proof.
  intros * Take Next n' f' w' s' t' k' J' M Stack Cells.
  assert (Same : k = k' /\ J = J').
  { unfold prepared_stack,division_stack in Stack. injection Stack. intros. split;congruence. }
  destruct Same as [<- <-].
  assert (Heap : R = M).
  { unfold prepared_memory,norm_memory,frame_at in Cells. cbn [born memory] in Cells.
    injection Cells. intros. congruence. }
  subst M. intros cl c rows x fields U.
  assert (Back : U = update a cl N).
  { unfold U. unfold took_level in Take. destruct r;[now subst R|].
    destruct (NativeUnrTableVariableLayout.assignment_root _ _ _ _ _ Take) as [cell ->].
    apply NativeCxxHeapLogic.update_update. }
  rewrite Back. exact (Next cl c rows x fields).
Qed.

Lemma take_right : forall E refute a p n q w sign x y K M,
  a < n -> root q <> a -> fetch (eq_store M n q w sign) q = Some (eq_value w sign x y) ->
  NativeKernelTrees.term_fits y -> fits_width w ->
  forall (reject : cell -> nat -> config -> Prop) (passed : cell -> nat -> NativeCxxLogic.heap -> config -> Prop),
  (forall cl c rows z, rejected_right (reject cl) (proposition_rhs refute a p n c) (Automatic c :: K)
    (NativeUnrTableBuildText.held_sub c rows z (update a cl (eq_store M n q w sign)))) ->
  take_operand E a (proposition_lhs refute a p n) K (eq_store M n q w sign) reject passed.
Proof.
  intros * Low Apart Get Fits Width reject passed Fail cl c rows z fields R Below Obj.
  assert (Ptr : fetch R (at_cell n) = Some (VPtr (Some q))).
  { unfold R,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by (change (n <> a);lia).
    fold (fetch (eq_store M n q w sign) (at_cell n)).
    unfold eq_store,eq_memory. rewrite NativeCxxLogic.fetch_there by (change (n <> S n);lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ptr Below) as Late. change (n < c) in Late.
  left. exists (NativeCxxValue.member q F_rhs),(at_cell (S n)),(proposition_rhs refute a p n c),y,w,sign.
  split.
  - assert (Read : fetch R q = Some (eq_value w sign x y)).
    { unfold R,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Apart. exact Get. }
    exact (NativeCxxLogic.fetch_member _ _ F_rhs _ _ Read eq_refl).
  - split;[exact Apart|]. split;[exact Fits|]. split.
    + unfold R,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by (change (S n <> a);lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    + split;[change (S n <> a);lia|]. split;[exact Width|].
      split;[left;now exists refute,p,n|]. split;[exact (Fail cl c rows z)|].
      split;[destruct refute;eexists;reflexivity|].
      exact (NativeUnrTableBuildEqualityInputs.second_operand E refute a p n R q K c fields rows z Obj Ptr Late ltac:(lia)).
Qed.

Lemma paired_tail : forall E a p n b o w s x y M K cl,
  a < n -> root b <> a ->
  fetch M (at_cell (S (S n))) = Some (VPtr (Some b)) ->
  lookup (root b) M = Some cl -> current b cl = true ->
  fetch M b = Some (NativeKernelLinear.enc_prim o w s [x;y]) ->
  NativeKernelTrees.term_fits y -> fits_width w ->
  (forall holds, fetch M (at_cell n) = Some (VBool holds) -> Linear.is_comparison o = true ->
   forall (reject : cell -> nat -> config -> Prop) (passed : cell -> nat -> NativeCxxLogic.heap -> config -> Prop),
   (forall cell c rows z, rejected_right (reject cell) (compare_rhs a p n c) (Automatic c::K)
     (NativeUnrTableBuildText.held_sub c rows z (update a cell M))) ->
   take_operand E a (compare_lhs a p n) K M reject passed) /\
  forall ret (reject : cell -> nat -> config -> Prop) (passed : cell -> nat -> NativeCxxLogic.heap -> config -> Prop),
   (forall cell c rows z, rejected_right (reject cell) (NativeUnrTableBuildOperands.from_rhs (at_cell a) b c)
     (Automatic c::Caller ret::K) (NativeUnrTableBuildText.held_sub c rows z (update a cell M))) ->
   take_operand E a (from_lhs (at_cell a) b) (Caller ret::K) M reject passed.
Proof.
  intros * Early Away Ptr Slot Live Prim Fits Width.
  assert (Side : forall cell c rows z fields k F reject changed passed,
    let R := update a cell M in let L := NativeUnrTableBuildText.held_sub c rows z R in
    NativeCxxLogic.below c R -> fetch R (at_cell a) = Some (VObj C_Builder fields) ->
    ((k = compare_lhs a p n /\ F = K /\ Linear.is_comparison o = true /\
      (exists holds, fetch M (at_cell n) = Some (VBool holds)) /\
      rejected_right reject (compare_rhs a p n c) (Automatic c::K) L) \/
     (k = from_lhs (at_cell a) b /\ exists ret, F = Caller ret :: K /\
      rejected_right reject (NativeUnrTableBuildOperands.from_rhs (at_cell a) b c)
        (Automatic c::Caller ret::K) L)) ->
    after_operand_value E a k F R c rows z reject changed passed).
  { intros cell c rows z fields k F reject changed passed R L0 Below Obj Next.
    set (L := NativeUnrTableBuildText.held_sub c rows z R).
    assert (Source : fetch R b = Some (NativeKernelLinear.enc_prim o w s [x;y])).
    { unfold R,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. exact Prim. }
    assert (Cell : lookup (root b) R = Some cl)
      by (unfold R;now rewrite NativeCxxHeapLogic.lookup_update_other by exact Away).
    assert (Args : fetch R (NativeCxxValue.member b F_arguments) =
        Some (VVec (RClass C_Term) [enc_of_term x;enc_of_term y]))
      by (eapply NativeCxxLogic.fetch_member;[exact Source|reflexivity]).
    assert (Supply : forall l v, fetch R l = Some v -> fetch L l = Some v).
    { intros l v Get. unfold L,NativeUnrTableBuildText.held_sub.
      rewrite NativeCxxLogic.fetch_there;[exact Get|exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Get Below))]. }
    left. exists (value_argument b cl 1),(NativeCxxValue.member b F_type).
    enough (Action : exists next, right_callback a c next F R /\ rejected_right reject next (Automatic c :: F) L /\
      (exists take, k (NativeUnrTableSubtractText.successful rows z) =
         Begin (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression rows z)) take) /\
      passage E [] (Running (k (NativeUnrTableSubtractText.successful rows z)) F (State R c))
        (Running (value_call (at_cell a) b cl 1 next) (Automatic c :: F) (State L (S (S c))))).
    { destruct Action as [next Step]. exists next,y,w,s.
      split;[eapply NativeCxxLogic.fetch_extend;[exact Cell|exact Args|reflexivity]|].
      split;[exact Away|]. split;[exact Fits|]. split.
      - eapply NativeCxxLogic.fetch_member;[exact Source|reflexivity].
      - exact (conj Away (conj Width Step)). }
    destruct Next as [[-> [-> [Cmp [[holds Flag] Fail]]]]|[-> (ret & -> & Fail)]].
    - exists (compare_rhs a p n c). split.
      { right. left. exists p,n,b,o,holds. split;[reflexivity|]. split;[exact Early|]. split;[exact Away|].
        split;[unfold R,fetch;rewrite NativeCxxHeapLogic.lookup_update_other by (change (S (S n) <> a);lia);exact Ptr|].
        split;[eapply NativeCxxLogic.fetch_member;[exact Source|reflexivity]|].
        split;[unfold R,fetch;rewrite NativeCxxHeapLogic.lookup_update_other by (change (n <> a);lia);exact Flag|exact Cmp]. }
      split;[exact Fail|]. split;[eexists;reflexivity|].
      refine (compare_second E a p cl R n K b c rows z fields x y (Supply _ _ Obj)
        (Supply _ _ _) _ Live (Supply _ _ Args)).
      + unfold R,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by (change (S (S n) <> a);lia). exact Ptr.
      + unfold L,NativeUnrTableBuildText.held_sub.
        rewrite NativeCxxHeapLogic.lookup_cons_ne;[exact Cell|exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Source Below))].
    - exists (NativeUnrTableBuildOperands.from_rhs (at_cell a) b c). split.
      { right. right. exists b,ret,K. now split. }
      split;[exact Fail|]. split;[eexists;reflexivity|].
      exact (unbounded_second E R c (at_cell a) b o w s x y ret K fields cl rows z Obj Source Cell Live Below). }
  split.
  - intros holds Flag Cmp reject passed Fail cell c rows z fields R Below Obj. apply Side with (fields:=fields);[exact Below|exact Obj|].
    left. exact (conj eq_refl (conj eq_refl (conj Cmp (conj (ex_intro _ holds Flag) (Fail cell c rows z))))).
  - intros ret reject passed Fail cell c rows z fields R Below Obj. apply Side with (fields:=fields);[exact Below|exact Obj|].
    right. split;[reflexivity|]. exists ret. exact (conj eq_refl (Fail cell c rows z)).
Qed.

Definition refusal_after E a F L ret K M r :=
  forall n U, value_frame a n F L ->
    NativeKernelLinearMembers.moved a L U -> NativeKernelLinear.level_at U a r ->
    exists cl, failed_lookup E n F U ret K (update a cl M).

Lemma refused_value : forall E a n f w s t k J N R r ret K M,
  a < n -> S (S n) <= f -> took_level a N r R ->
  (forall cl d answer, early_value answer ->
     exists price clock result, d <= clock /\ rejected_system result /\
       passage E price (ends k J (State (update a cl N) d) answer)
         (ends (fun v => Leave (ret (CReturn v))) K (State (update a cl M) clock) result)) ->
  refusal_after E a (prepared_stack f (key_cell t f) (division_stack n k J))
    (prepared_memory (memory (frame_at a R n true)) f w s t) ret K M (Nat.pred r).
Proof.
  intros * Early Fresh Take Refuse n' U
    (f' & w' & s' & t' & k' & J' & M' & _ & _ & Frames & _) Moved Level.
  assert (Same : n' = n).
  { unfold prepared_stack,division_stack in Frames. injection Frames. intros. congruence. }
  subst n'.
  destruct (NativeUnrTableBuildCacheRestore.caller_cell _ _ _ _ _ _ _ _ Early Fresh Moved)
    as (V & -> & Move).
  pose proof (NativeUnrTableBuildCacheRestore.returned_level _ _ _ _ _ _ _ _ Early Fresh Level) as Paid.
  destruct (NativeUnrTablePathStep.level_raise _ _ _ Paid) as (P & Restore).
  destruct (NativeUnrTableVariableLayout.assignment_root _ _ _ _ _ Restore) as [cl Put].
  assert (Back : P = update a cl N).
  { rewrite Put. destruct Move as [v ->]. change (update a cl (update a v R) = update a cl N).
    rewrite NativeCxxHeapLogic.update_update. unfold took_level in Take. destruct r as [|r];[now subst R|].
    destruct (NativeUnrTableVariableLayout.assignment_root _ _ _ _ _ Take) as [c ->].
    apply NativeCxxHeapLogic.update_update. }
  exists cl. intros d answer Bad. destruct (Refuse cl d answer Bad) as (price & clock & result & Later & Only & Exit).
  exists price,clock,result. split;[exact Later|]. split;[exact Only|]. rewrite <- Back in Exit.
  exact (passage_join _ [] _ _ _ _ (release_prepared E a V n P _ f d w s t k J answer Early Paid Restore) Exit).
Qed.

Definition below_builder a (source target : NativeCxxLogic.heap) :=
  forall j, j < a -> lookup j source = lookup j target.

Definition system_pass E a ret K M env places cl f source start :=
  below_builder a source M /\
  passage E [] start (Running (request_done a env places (fun u => Leave (ret u))) K
    (State (update a cl M) (S f))).

Definition truth_rejected (answer : ending rv) :=
  match answer with
  | Normal v => exists err, v = rejected err /\ core_error err
  | Thrown _ => True
  end.

Definition refusal_site E a k K M ret J L :=
  exists cb F N p n holds,
    let stack := prim_frames n cb F in
    ((exists d addr, ret = boolean_reply a p n d /\ J = Automatic d :: stack /\
      L = bool_heap (prim_heap N n holds addr) d) \/
     (exists cl, L = primitive_heap N n holds p cl /\
       ((ret = compare_lhs a p n /\ J = stack) \/
        (ret = from_lhs (at_cell a) (primitive_pointer p cl) /\ J = Caller (fit_exact a p n) :: stack)))) /\
    forall clock result, truth_rejected result ->
      passage E [] (ends cb F (State N clock) result) (ends k K (State M clock) result).

(* The lookup prefix changes a Builder counter and adds only non-expression
   temporaries. Any live expression away from that Builder keeps its cell. *)
Definition prior_expression a M L :=
  forall j g v p l b, j <> a ->
    lookup j L = Some (Cell g v) ->
    NativeUnrTableStorage.expression p v = Some (l,b) ->
    lookup j M = Some (Cell g v).

Lemma prepared_expression : forall a M r R n f w s t,
  took_level a M r R ->
  prior_expression a M (prepared_memory (memory (frame_at a R n true)) f w s t).
Proof.
  intros * Step j g v p l b Other Found Expr.
  unfold prepared_memory,norm_memory,frame_at in Found. cbn [born memory next lookup] in Found.
  destruct (Nat.eqb j (key_cell t f));[|destruct (Nat.eqb j f);[|destruct (Nat.eqb j (S n))]].
  - injection Found as _ <-. discriminate Expr.
  - injection Found as _ <-. unfold norm_value,enc_of_term,enc_term in Expr.
    destruct (enc_term_node (native_of_term t));discriminate Expr.
  - injection Found as _ <-. discriminate Expr.
  - destruct r as [|r].
    + now rewrite (Step : R = M) in Found.
    + rewrite (NativeCxxHeapLogic.assign_other _ _ _ _ j Step Other) in Found. exact Found.
Qed.

Lemma equality_expression : forall a M n q w s,
  prior_expression a M (eq_store M n q w s).
Proof.
  intros * j g v p l b Other Found Expr.
  unfold eq_store,eq_memory in Found. cbn [lookup] in Found.
  destruct (Nat.eqb j (S n));[|destruct (Nat.eqb j n)];[| |exact Found];
    injection Found as _ <-;discriminate Expr.
Qed.

Lemma comparison_expression : forall a M f lhs d rhs j source,
  prior_expression a M (truth_store M f lhs d rhs j source).
Proof.
  intros * i g v p l b Other Found Expr.
  unfold truth_store,eq_memory,NativeUnrTableBuildNormalCompare.normalized_pair,
    NativeUnrTableBuildNormalPair.normal_slot in Found. cbn [lookup] in Found.
  destruct (Nat.eqb i j);[|destruct (Nat.eqb i d);[|destruct (Nat.eqb i f)]].
  - injection Found as _ <-. discriminate Expr.
  - injection Found as _ <-. unfold NativeUnrTableBuildNormalPair.normalized,enc_of_term,enc_term in Expr.
    destruct (enc_term_node (native_of_term rhs));discriminate Expr.
  - injection Found as _ <-. unfold NativeUnrTableBuildNormalPair.normalized,enc_of_term,enc_term in Expr.
    destruct (enc_term_node (native_of_term lhs));discriminate Expr.
  - exact Found.
Qed.

Lemma primitive_expression : forall a M n h addr,
  prior_expression a M (prim_heap M n h addr).
Proof.
  intros * j g v p l b Other Found Expr.
  unfold prim_heap,holds_heap in Found. cbn [lookup] in Found.
  destruct (Nat.eqb j (S (S n)));[|destruct (Nat.eqb j n)];[| |exact Found];
    injection Found as _ <-;discriminate Expr.
Qed.

Definition refusal_origin E a ret stack base F L k :=
  forall m, value_frame a m F L ->
  exists reply frames N env places stamp,
    a < stamp /\ stamp <= m /\
    builder_answer a env places (fun u => Leave (ret u)) k /\
    (forall d answer, passage E []
      (ends (fun v => prepared_exit m (CReturn v)) F (State L d) answer)
      (ends reply frames (State N d) answer)) /\
    prior_expression a base L /\
    ((exists refute p q w sign, reply = proposition_lhs refute a p stamp /\
      frames = equality_frame stamp (Caller k::stack) /\ N = eq_store base stamp q w sign) \/
     exists cb part f lhs d rhs j source, truth_return cb /\
       refusal_site E a cb (truth_stack (Caller k::stack) stamp f d j)
         (truth_store (eq_store base stamp part 1 false) f lhs d rhs j source) reply frames N).

Definition continuing_lookup a key L k w sign t E F ret K M r St env places :=
  prepared_lookup a key L k w sign t E F ret K M r St /\ refusal_after E a F L ret K M r /\
  next_operand_after E a F L (system_exit E a ret K M) (system_pass E a ret K M env places).

Definition lookup_from entry a key L k w sign t E F ret K M r St env places :=
  prepared_lookup a key L k w sign t E F ret K M r St /\ refusal_after E a F L ret K M r /\
  next_operand_after E a F L (system_exit E a ret K M) (system_pass E a ret K M env places) /\
  refusal_origin E a ret K M F L entry.

(* Keep the original value call when an equality resumes after earlier facts. *)
Definition issued_operand a key L resume w sign t E F r St ds limits G ret stack base :=
  exists term ty x M n k K f R,
    NativeKernelLinear.builder_at M a ds limits G r St /\
    resume = cache_resume (prepared_env a term ty n f key) (prepared_exit n) /\
    fetch L (at_cell f) = Some (norm_value t) /\ fetch L ty = Some (type_value w sign) /\
    root ty <> a /\ a < n /\ S (S n) <= f /\
    (forall d answer, passage E []
      (ends (fun v => prepared_exit n (CReturn v)) F (State L d) answer) (ends k K (State M d) answer)) /\
    t = Normalize.norm (signature_of ds) (body_of ds) (S (max_term_depth limits)) x /\
    took_level a M r R /\ F = prepared_stack f (key_cell t f) (division_stack n k K) /\
    L = prepared_memory (memory (frame_at a R n true)) f w sign t /\
    (forall d answer, early_value answer ->
     exists price clock final, d <= clock /\ allocation_exit final /\
       passage E price (ends k K (State M d) answer)
         (ends (fun v => Leave (ret (CReturn v))) stack (State base clock) final)).

Lemma direct_to_lookup : forall i tau own h K k refute p a M n ds limits G r St w sign x y env places ret,
  let c := proposition_call refute a p k in let first := at_host i tau own h c K in
  let origin := (tau,Running c K (State M n)) in let leave := fun v => Leave (ret (CReturn v)) in
  owed i -> fit (environment i) -> client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  builder_answer a env places (fun u => Leave (ret u)) k ->
  fetch M p = Some (enc_of_prop (Syntax.PEq (Syntax.TInt w sign) x y)) -> root p < a ->
  NativeKernelTrees.prop_fits (Syntax.PEq (Syntax.TInt w sign) x y) ->
  ((Nat.eqb w 1 && negb sign) = false \/
   (w = 1 /\ sign = false /\ at_comparison i first own M n refute a p k K x y)) ->
  (exists events picks held d answer,
    let final := response_point (actual i) picks own held leave K answer 0 in
    host_walk first events final /\ client_at i final (picks,ends leave K (State M d) answer) /\ a < d /\ allocation_exit answer) \/
  (exists events picks held L key t F next,
    let cmd := cache_find a key next in let final := at_host i picks own held cmd F in
    host_walk first events final /\ client_at i final (picks,Running cmd F (State L (S key))) /\
    NativeKernelLinear.builder_at L a ds limits G (Nat.pred r) St /\
    NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch L (at_cell key) = Some (enc_typed w sign t) /\
      issued_operand a key L next w sign t (actual i) F r St ds limits G ret K M /\
      lookup_from k a key L next w sign t (actual i) F ret K M (Nat.pred r) St env places).
Proof.
  intros * Ow Fit At Builder Reply Read Low (Width & Size & Y) Bit.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Below) as Early.
  change (a < n) in Early.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Below) as Back.
  set (F := equality_frame n (Caller k::K)).
  set (command := eq_command refute a p n).
  assert (Ready : exists cl picks held tick events,
    let q := equality_part p cl in let H := eq_store M n q w sign in
    let dest := at_host i picks own held command F in
    fetch M q = Some (eq_value w sign x y) /\ n < tick /\ host_walk first events dest /\
    client_at i dest (picks,Running command F (State H tick))).
  { destruct Bit as [Bit|(-> & -> & Test)];[|exact Test].
    destruct (direct_equality_entry (actual i) refute a p k K M n w sign x y Back Read Bit)
      as (cl & _ & Eq & Enter).
    set (N := eq_store M n (equality_part p cl) w sign).
    destruct (client_progress i origin [] (turn (actual i)) tau own h c K M n (fun _ => command)
      F (State N (S (S n))) (Normal (RVal VUnit)) []
      ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) At Enter)
      as (steps & events & held & _ & _ & Walk & _ & Seen).
    exists cl,tau,held,(S (S n)),events. split;[exact Eq|]. split;[lia|exact (conj Walk Seen)]. }
  destruct Ready as (cl & sigma & saved & tick & head & Eq & TimeAt & Start & Ready).
  set (q := equality_part p cl) in *. change (root q < n) in Back.
  set (N := eq_store M n q w sign).
  set (term := NativeCxxValue.member q F_lhs).
  set (invoke := builder_value a term (at_cell (S n)) (proposition_lhs refute a p n)).
  assert (Current : NativeKernelLinear.builder_at N a ds limits G r St).
  { unfold N,eq_store,eq_memory. do 2 (apply builder_above;[|lia]). exact Builder. }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Current) as (fs & Value).
  pose proof (NativeUnrTableBuildEqualityInputs.first_operand (actual i) refute a p n M q w sign F
    tick fs Value) as Get.
  assert (EqN : fetch N q = Some (eq_value w sign x y)).
  { unfold N,eq_store,eq_memory. rewrite !NativeCxxLogic.fetch_there by (first [exact (Nat.lt_neq _ _ Back)|exact (Nat.lt_neq _ _ (Nat.lt_trans _ _ _ Back (Nat.lt_succ_diag_r n)))]). exact Eq. }
  assert (Arg : fetch N term = Some (enc_of_term x)).
  { eapply NativeCxxLogic.fetch_member;[exact EqN|reflexivity]. }
  set (initial := (sigma,Running command F (State N tick))).
  destruct (client_progress i initial [] (turn (actual i)) sigma own saved command F N tick (fun _ => invoke) F
    (State N (S tick)) (Normal (RVal VUnit)) []
    ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) Ready Get)
    as (pre & out & live & _ & _ & Operand & _ & Seen).
  pose proof (NativeUnrTableArguments.walks_together _ _ _ Start _ _ Operand) as Walk.
  destruct (value_before_table i sigma own live (proposition_lhs refute a p n) F N (S tick)
    a term (at_cell (S n)) ds limits G r St x w sign Ow Fit Seen Current Arg (Nat.lt_neq _ _ Low) Size
    (NativeCxxLogic.fetch_here _ _ _ [] _) ltac:(change (S n <> a);lia) Width)
    as [(events & picks & held & d & result & es & Move & Run & Here & Later & _ & Exit)|
        (events & picks & held & f & t & R & es & Move & _ & Here & Fresh & _ & Take & Model & Key & Got & Normalized & Normal & TypeRead & Restore)].
  - left. destruct (decline_operand (actual i) refute a p n M q w sign K k d result env places ret Reply Exit)
      as (price & clock & answer & Time & Only & Done).
    destruct (response_progress i _ es (turn (actual i)) picks own held (proposition_lhs refute a p n)
      F N d result leave K (State M clock) answer price Run Here Done)
      as (steps & tail & new & _ & _ & Last & _ & Final).
    exists ((head ++ out) ++ events ++ tail),picks,new,clock,answer. split;[|split;[exact Final|split;[lia|exact (proj1 Only)]]].
    eapply NativeUnrTableArguments.walks_together;[exact Walk|].
    exact (NativeUnrTableArguments.walks_together _ _ _ Move _ _ Last).
  - right. eexists ((head ++ out) ++ events),picks,held,_,_,t,_,_.
    split;[exact (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Move)|].
    split;[exact Here|]. split;[exact Model|]. split;[exact Key|]. split;[exact Got|]. split.
    { exists term,(at_cell (S n)),x,N,(S tick),(proposition_lhs refute a p n),F,f,R.
      split;[exact Current|]. split;[reflexivity|]. split;[exact Normalized|]. split;[exact TypeRead|].
      split;[change (S n <> a);lia|]. split;[lia|]. split;[exact Fresh|]. split;[exact Restore|].
      split;[exact Normal|]. split;[exact Take|]. split;[reflexivity|]. split;[reflexivity|].
      intros clock answer Error.
      destruct (decline_operand (actual i) refute a p n M q w sign K k clock answer env places ret Reply Error)
        as (price & final & value & Late & Only & Exit).
      exists price,final,value. exact (conj Late (conj (proj1 Only) Exit)). }
    split.
    2: { split.
         2: { split.
              2: { intros m (f' & w' & s' & t' & k' & J' & M' & _ & _ & Frames & _).
                   unfold prepared_stack,division_stack in Frames. injection Frames. intros.
                   assert (m = S tick) by congruence. subst m.
                   exists (proposition_lhs refute a p n),F,N,env,places,n.
                   split;[exact Early|]. split;[lia|]. split;[exact Reply|]. split;[exact Restore|].
                   split.
                   { intros j g val loc l b Away Found Expr.
                     exact (equality_expression a M n q w sign j g val loc l b Away
                       (prepared_expression _ _ _ _ _ _ _ _ _ Take j g val loc l b Away Found Expr) Expr). }
                   left. exists refute,p,q,w,sign. now repeat split. }
              eapply take_restored;[exact Take|].
              apply (take_right (actual i) refute a p n q w sign x y F M Early (Nat.lt_neq _ _ Low) EqN Y Width).
              intros cell0 d0 rows z g err Error. unfold F,eq_store,eq_memory.
              rewrite !NativeCxxHeapLogic.update_cons_ne by lia.
              exact (builder_rejection (actual i) a err g k K (update a cell0 M) env places ret _ Reply Error
                (reject_expression refute _ a p n (update a cell0 M) q w sign (Caller k::K) g err
                  (RightValue d0 rows z) Error)). }
         refine (refused_value (actual i) a (S tick) f w sign t (proposition_lhs refute a p n) F N R r ret K M
           ltac:(lia) Fresh Take _).
         intros cell0 g answer Failed. unfold N,eq_store,eq_memory.
         rewrite !NativeCxxHeapLogic.update_cons_ne by lia.
         exact (decline_operand (actual i) refute a p n (update a cell0 M) q w sign K k g answer env places ret Reply Failed). }
    do 7 eexists. split;[reflexivity|]. split;[exact Model|]. split;[exact Normalized|].
    split;[exact TypeRead|]. split;[change (S n <> a);lia|]. split.
    2: { exists f,w,sign,t,(proposition_lhs refute a p n),F,R.
         split;[lia|]. exact (conj Fresh (conj eq_refl eq_refl)). }
    intros g answer Failed.
    destruct (decline_operand (actual i) refute a p n M q w sign K k g answer env places ret Reply Failed)
      as (price & clock & result & Later & Only & Exit).
    exists price,clock,result. split;[exact Later|]. split;[exact Only|].
    exact (passage_join _ [] _ _ _ _ (Restore g answer) Exit).
Qed.

Lemma direct_until_lookup : forall i tau own h K k refute p a M n ds limits G r St w sign x y env places ret,
  let c := proposition_call refute a p k in let first := at_host i tau own h c K in
  let origin := (tau,Running c K (State M n)) in let leave := fun v => Leave (ret (CReturn v)) in
  owed i -> fit (environment i) -> client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  builder_links a M 1 0 0 0 2 0 3 0 ->
  builder_answer a env places (fun u => Leave (ret u)) k ->
  fetch M p = Some (enc_of_prop (Syntax.PEq (Syntax.TInt w sign) x y)) -> root p < a ->
  NativeKernelTrees.prop_fits (Syntax.PEq (Syntax.TInt w sign) x y) ->
  ((Nat.eqb w 1 && negb sign) = false \/
   (w = 1 /\ sign = false /\ at_comparison i first own M n refute a p k K x y)) ->
  (exists events picks held d answer,
    let final := response_point (actual i) picks own held leave K answer 0 in
    host_walk first events final /\ client_at i final (picks,ends leave K (State M d) answer) /\ a < d /\ allocation_exit answer) \/
  (exists events picks held L key t F next,
    let cmd := cache_find a key next in let final := at_host i picks own held cmd F in
    host_walk first events final /\ client_at i final (picks,Running cmd F (State L (S key))) /\
    NativeKernelLinear.builder_at L a ds limits G (Nat.pred r) St /\
    NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch L (at_cell key) = Some (enc_typed w sign t) /\
      lookup_from k a key L next w sign t (actual i) F ret K M (Nat.pred r) St env places).
Proof.
  intros * Ow Fit At Builder _ Reply Read Low Size Bit.
  destruct (direct_to_lookup i tau own h K k refute p a M n ds limits G r St
    w sign x y env places ret Ow Fit At Builder Reply Read Low Size Bit)
    as [Done|(events & picks & live & L & key & t & F & next & Walk & Seen & Current & Valid & Key & _ & Keep)];[now left|].
  right. exists events,picks,live,L,key,t,F,next.
  exact (conj Walk (conj Seen (conj Current (conj Valid (conj Key Keep))))).
Qed.

Lemma failed_before_leave : forall i first own k K M n refute a p env places ret,
  let leave := fun v => Leave (ret (CReturn v)) in
  builder_answer a env places (fun u => Leave (ret u)) k ->
  failed_normal i first own k K M n refute a p ->
  exists events picks held d answer,
    let final := response_point (actual i) picks own held leave K answer 0 in
    host_walk first events final /\ client_at i final (picks,ends leave K (State M d) answer) /\ n < d /\ allocation_exit answer.
Proof.
  intros * Reply (picks & out & q & f & loc & prior & before & Walk & Seen & Early & Error & Kind).
  set (where_ := option_map fst loc).
  set (callback := normal_cont refute a p n where_).
  set (R := normal_locals loc (eq_store M n q 1 false)).
  set (J := normal_frames where_ (equality_frame n (Caller k::K))).
  set (origin := (picks,ends callback J (State R f) prior)).
  destruct (decline_normal (actual i) refute a p n M q K k f prior loc env places ret Reply Error)
    as (price & d & result & Later & Only & Exit).
  assert (StayHere : through_call i origin (table_reply i (turn (actual i))) [] origin).
  { apply keep_course;[constructor|]. unfold origin. destruct prior;intros [Lost|Lost];discriminate. }
  destruct (response_progress i origin [] (turn (actual i)) picks own out callback J R f
    prior leave K (State M d) result price StayHere Seen Exit)
    as (steps & events & held & _ & _ & Move & _ & End).
  exists (before ++ events),picks,held,d,result.
  split;[exact (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Move)|].
  split;[exact End|split;[lia|exact (Only Kind)]].
Qed.

Lemma equation_from_source : forall i tau own h K k refute p a M n ds limits G St w sign x y env places ret,
  let c := proposition_call refute a p k in let first := at_host i tau own h c K in
  let origin := (tau,Running c K (State M n)) in let leave := fun v => Leave (ret (CReturn v)) in
  owed i -> fit (environment i) -> client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G fuel_bound St ->
  builder_answer a env places (fun u => Leave (ret u)) k ->
  fetch M p = Some (enc_of_prop (Syntax.PEq (Syntax.TInt w sign) x y)) -> root p < a ->
  NativeKernelTrees.prop_fits (Syntax.PEq (Syntax.TInt w sign) x y) ->
  a < n ->
  ((exists events picks held d answer,
    let final := response_point (actual i) picks own held leave K answer 0 in
    host_walk first events final /\ client_at i final (picks,ends leave K (State M d) answer) /\ a < d /\ allocation_exit answer) \/
  (exists events picks held L key t F next,
    let cmd := cache_find a key next in let final := at_host i picks own held cmd F in
    host_walk first events final /\ client_at i final (picks,Running cmd F (State L (S key))) /\
    NativeKernelLinear.builder_at L a ds limits G (Nat.pred fuel_bound) St /\
    NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch L (at_cell key) = Some (enc_typed w sign t) /\
      issued_operand a key L next w sign t (actual i) F fuel_bound St ds limits G ret K M /\
      lookup_from k a key L next w sign t (actual i) F ret K M (Nat.pred fuel_bound) St env places)) \/
  ((Nat.eqb w 1 && negb sign) = true /\
   truth_site i first own M n a k K ds limits G fuel_bound St 1 0 0 0 2 0 3 0).
Proof.
  intros * Ow Fit At Builder Reply Read Low Size Early.
  pose proof (direct_to_lookup i tau own h K k refute p a M n ds limits G fuel_bound St
    w sign x y env places ret Ow Fit At Builder Reply Read Low Size) as Direct.
  destruct (Nat.eqb w 1 && negb sign) eqn:Bit;[|left;exact (Direct (or_introl eq_refl))].
  apply andb_true_iff in Bit. destruct Bit as [Width Sign].
  apply Nat.eqb_eq in Width. apply negb_true_iff in Sign. subst w sign.
  destruct (boolean_position_from_source i tau own h k K M n refute a p ds limits G
    fuel_bound St x y 1 0 0 0 2 0 3 0 [] (truth_invoked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    Ow Fit At Builder Read (Nat.lt_neq _ _ Low) Size) as (_ & [Fail|[Compare|Truth]]).
  - destruct (failed_before_leave i first own k K M n refute a p env places ret Reply Fail)
      as (events & picks & out & d & answer & Walk & Seen & Later & Only).
    left. left. exists events,picks,out,d,answer. split;[exact Walk|]. split;[exact Seen|split;[lia|exact Only]].
  - left. exact (Direct (or_intror (conj eq_refl (conj eq_refl Compare)))).
  - right. exact (conj eq_refl Truth).
Qed.

Lemma equation_prefix : forall i tau own h K k refute p a M n ds limits G St w sign x y env places ret,
  let c := proposition_call refute a p k in let first := at_host i tau own h c K in
  let origin := (tau,Running c K (State M n)) in let leave := fun v => Leave (ret (CReturn v)) in
  owed i -> fit (environment i) -> client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G fuel_bound St ->
  builder_links a M 1 0 0 0 2 0 3 0 ->
  builder_answer a env places (fun u => Leave (ret u)) k ->
  fetch M p = Some (enc_of_prop (Syntax.PEq (Syntax.TInt w sign) x y)) -> root p < a ->
  NativeKernelTrees.prop_fits (Syntax.PEq (Syntax.TInt w sign) x y) ->
  a < n ->
  ((exists events picks held d answer,
    let final := response_point (actual i) picks own held leave K answer 0 in
    host_walk first events final /\ client_at i final (picks,ends leave K (State M d) answer) /\ a < d /\ allocation_exit answer) \/
  (exists events picks held L key t F next,
    let cmd := cache_find a key next in let final := at_host i picks own held cmd F in
    host_walk first events final /\ client_at i final (picks,Running cmd F (State L (S key))) /\
    NativeKernelLinear.builder_at L a ds limits G (Nat.pred fuel_bound) St /\
    NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch L (at_cell key) = Some (enc_typed w sign t) /\
      lookup_from k a key L next w sign t (actual i) F ret K M (Nat.pred fuel_bound) St env places)) \/
  ((Nat.eqb w 1 && negb sign) = true /\
   at_truth i first own M n a k K ds limits G fuel_bound St 1 0 0 0 2 0 3 0).
Proof.
  intros * Ow Fit At Builder Links Reply Read Low Size Early.
  destruct (equation_from_source i tau own h K k refute p a M n ds limits G St w sign x y env places ret
    Ow Fit At Builder Reply Read Low Size Early) as [[Done|(events & picks & live & L & key & t & F & next & Walk & Seen & Current & Valid & Key & _ & Keep)]|
      [Bit Test]];[now left;left|left;right|right].
  { exists events,picks,live,L,key,t,F,next.
    exact (conj Walk (conj Seen (conj Current (conj Valid (conj Key Keep))))). }
  split;[exact Bit|]. exact (truth_site_links _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Links Test).
Qed.

Lemma false_leaves : forall E refute p a M cell n K k env places ret ds limits G r St,
  let N := (a,cell)::M in let F := Automatic a::K in
  let c := proposition_call refute a p k in let leave := fun v => Leave (ret (CReturn v)) in
  NativeKernelLinear.builder_at N a ds limits G r St ->
  builder_answer a env places (fun u => Leave (ret u)) k ->
  (refute = true -> places = []) ->
  fetch N p = Some (enc_of_prop Syntax.PFalse) ->
  exists price L d answer, n <= d /\ (exists cl, L = (a,cl)::M) /\ allocation_exit answer /\
    passage E price (Running c F (State N n)) (ends leave F (State L d) answer).
Proof.
  intros * Builder (Yes & No) Last Read.
  pose proof (false_calls E a p k F N n refute Read) as Entry.
  destruct refute.
  - specialize (Last eq_refl). subst places.
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
    destruct (system_before_leave E M (S n) a cell ds limits G r St ret K Builder)
      as (v & cl & Move & Object).
    exists [],((a,cl)::M),(S n),(system_ok v). split;[lia|].
    split;[now exists cl|]. split;[exact I|].
    exact (passage_join E [] _ _ [] _ Entry
      (passage_join E [] _ _ [] _ (Yes E F N n VUnit fields Obj) Move)).
  - unfold false_result in Entry.
    set (d := NativeUnrTablePathRepeat.diagnostic_clock E (S n) false_message) in *.
    assert (Later : n <= d).
    { unfold d,NativeUnrTablePathRepeat.diagnostic_clock. destruct (serve _ _ _ _);lia. }
    destruct (serve E (S n) 0 [Text (String.length false_message)]) eqn:Bad.
    + exists (NativeUnrTablePathRepeat.diagnostic_cost (S n) false_message),N,d,(Thrown e).
      split;[exact Later|]. split;[now exists cell|]. split;[exact (serve_kind _ _ _ _ _ Bad)|exact Entry].
    + set (err := NativeKernelSubtractDiagnostic.malformed false_message).
      exists (NativeUnrTablePathRepeat.diagnostic_cost (S n) false_message ++ copy_request err (S d)),
        N,(after err (S d)),(translation_failure E d err).
      split;[unfold after;destruct (owns_storage err);lia|].
      split;[now exists cell|]. split;[apply translation_exit|].
      eapply passage_join;[exact Entry|]. apply No. exists 6%Z,false_message. split;[lia|reflexivity].
Qed.

Definition reject_to E k K M f start :=
  exists price d answer, f <= d /\ truth_rejected answer /\ allocation_exit answer /\
    passage E price start (ends k K (State M d) answer).

Lemma truth_refusal : forall E f err k K M start,
  core_error err ->
  passage E (rejection_cost f err) start
    (ends Return (Caller k::K) (State M (rejection_clock f err)) (rejected_type E f err)) ->
  reject_to E k K M f start.
Proof.
  intros * Error Exit.
  set (d := rejection_clock f err) in *.
  exists (rejection_cost f err),d,(rejected_type E f err).
  split;[unfold d,rejection_clock;destruct (owns_storage err);lia|].
  destruct (rejected_type E f err) as [v|e] eqn:Decision.
  - split.
    + exists err. split;[|exact Error]. unfold rejected_type in Decision.
      destruct (owns_storage err);[destruct (serve E (S f) 0 (copy_needs err))|];congruence.
    + split;[exact I|]. rewrite <- (app_nil_r (rejection_cost f err)). eapply passage_join;[exact Exit|].
      eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|apply resting].
  - split;[exact I|]. split;[exact (rejected_failure _ _ _ _ Decision)|]. rewrite <- (app_nil_r (rejection_cost f err)).
    exact (passage_join _ _ _ _ _ _ Exit (builder_unwind E d e k K M)).
Qed.

From CppL Require NativeCxxHeapLogic NativeKernelLinearMembers.

(* Negation can add any number of truth frames. Only the Builder cell
   changes when the constraint is inserted. An allocation exception
   unwinds the same frames without that update. *)
(* A failed recursive operand may have extended the Builder before
   returning. Only that cell can differ across the caller's frames. *)
Definition changed_builder a (change : option cell) (M : NativeCxxLogic.heap) :=
  match change with None => M | Some cl => update a cl M end.

Lemma changed_above : forall a change p cl M, a < p ->
  changed_builder a change ((p,cl)::M) = (p,cl)::changed_builder a change M.
Proof. intros a [c|] p cl M Early;[unfold changed_builder;now rewrite NativeCxxHeapLogic.update_cons_ne by lia|reflexivity]. Qed.

Definition delayed_refusal E a k K M ret J L :=
  forall change f result, early_value result ->
    reject_to E k K (changed_builder a change M) f
      (ends ret J (State (changed_builder a change L) f) result).

Definition issued_refusal E a k K M ret J L :=
  (delayed_refusal E a k K M ret J L /\ prior_expression a M L) /\
  refusal_site E a k K M ret J L.

Definition truth_release E a ret F L k K M :=
  lookup a L = lookup a M /\
  (forall d e, passage E [] (ends ret F (State L d) (Thrown e)) (ends k K (State M d) (Thrown e))) /\
  forall d cl, passage E [] (ends ret F (State (update a cl L) d) (Normal (accepted VUnit)))
    (ends k K (State (update a cl M) d) (Normal (accepted VUnit))).

(* Between entry and the first call of value, truth only visits
   temporaries. A literal can return directly or impose 1 <= 0. *)
Definition truth_exit_at E a k K M (cl : cell) := reject_to E k K (update a cl M).

Definition truth_pass_at E a k K M cl f source start :=
  below_builder a source M /\
  passage E [] start (ends k K (State (update a cl M) f) (Normal (accepted VUnit))).

Lemma boolean_tail : forall E a p n d Q bit addr k J,
  let M := prim_heap Q n bit addr in
  let K := prim_frames n k J in
  a < n -> n < d -> fetch M (at_cell n) = Some (VBool bit) ->
  take_operand E a (boolean_reply a p n d) (Automatic d::K) (bool_heap M d) (truth_exit_at E a k J Q) (truth_pass_at E a k J Q).
Proof.
  intros E a p n d Q bit addr k J M K Early Later Flag cell c rows z fields R Below Obj.
  unfold R,bool_heap in *. rewrite NativeCxxHeapLogic.update_cons_ne in Below,Obj |- * by lia.
  set (V := update a cell M) in *.
  change (fetch (bool_heap V d) (at_cell a) = Some (VObj C_Builder fields)) in Obj.
  assert (Time : d < c) by (exact (Below d _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _))).
  destruct (expected_assignment E V n a p d c bit rows z fields K) as (ret & Leave & Text).
  - unfold impossible_heap,NativeUnrTableBuildText.held_sub,bool_heap.
    rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
    unfold V,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by (change (n <> a);lia). exact Flag.
  - unfold expected_heap,NativeUnrTableBuildText.held_sub.
    rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell];lia). exact Obj.
  - right. exists bit,ret. split;[exact Leave|]. split;[now exists p,n,d|]. split.
    + intros f err Error. exists [],f,(Normal (rejected err)). split;[lia|].
    split;[exists err;now split|]. split;[exact I|].
      unfold V,M,prim_heap,holds_heap. rewrite !NativeCxxHeapLogic.update_cons_ne by lia.
      cbn [ends]. unfold rejected. rewrite (Leave false err). do 5 apply pass_leave.
      eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|apply resting].
    + split.
      * intros cl f err Error. exists [],f,(Normal (rejected err)). split;[lia|].
        split;[exists err;now split|]. split;[exact I|].
        unfold expected_heap,NativeUnrTableBuildText.held_sub,bool_heap,V,M,prim_heap,holds_heap.
        rewrite !NativeCxxHeapLogic.update_cons_ne by lia. rewrite NativeCxxHeapLogic.update_update.
        cbn [ends]. unfold rejected. rewrite (Leave false err). do 5 apply pass_leave.
        eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|apply resting].
      * split;[|exact Text]. intros cl f fields' Value. unfold truth_pass_at.
        split.
        { intros j Low. unfold expected_heap,NativeUnrTableBuildText.held_sub,bool_heap,V,M,prim_heap,holds_heap.
          rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
          rewrite NativeCxxHeapLogic.lookup_update_other by lia.
          now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
        unfold expected_heap,NativeUnrTableBuildText.held_sub,bool_heap,V,M,prim_heap,holds_heap.
        rewrite !NativeCxxHeapLogic.update_cons_ne by lia. rewrite NativeCxxHeapLogic.update_update.
        cbn [ends]. unfold accepted. rewrite (Leave true VUnit). do 5 apply pass_leave.
        eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|apply resting].
Qed.

Definition truth_prefix E a ds limits G St k K M n start :=
  (exists d, n < d /\ passage E [] start (ends k K (State M d) (Normal (accepted VUnit)))) \/
  (exists ret J L d,
    n < d /\ passage E [] start (Running (impossible_call a ret) J (State L d)) /\
    NativeKernelLinear.builder_at L a ds limits G fuel_bound St /\ truth_release E a ret J L k K M) \/
  (exists p ty x w s ret J L d,
    n < d /\ passage E [] start (Running (builder_value a p ty ret) J (State L d)) /\
    NativeKernelLinear.builder_at L a ds limits G fuel_bound St /\
    fetch L p = Some (enc_of_term x) /\ root p <> a /\ NativeKernelTrees.term_fits x /\
    fetch L ty = Some (type_value w s) /\ root ty <> a /\ fits_width w /\
    issued_refusal E a k K M ret J L /\ take_operand E a ret J L (truth_exit_at E a k K M) (truth_pass_at E a k K M)).

Definition truth_input E a ds limits G St t :=
  forall k K M n p holds,
    let start := Running (ask_truth a p holds k) K (State M n) in
    a < n -> root p < n ->
    NativeKernelLinear.builder_at M a ds limits G fuel_bound St ->
    fetch M p = Some (enc_of_term t) -> root p <> a -> NativeKernelTrees.term_fits t ->
    truth_prefix E a ds limits G St k K M n start.

Lemma suspended_refusal : forall E f err k K M start,
  core_error err ->
  passage E (rejection_cost f err) start
    (ends Return [] (State M (rejection_clock f err)) (rejected_type E f err)) ->
  reject_to E k K M f (NativeUnrTableStack.suspend k K start).
Proof.
  intros * Error Exit.
  apply (truth_refusal E f err k K M _ Error).
  pose proof (passage_stack E _ _ _ k K Exit) as Raised.
  destruct (rejected_type E f err);exact Raised.
Qed.

Lemma fallback_prefix : forall E a ds limits G St t j val,
  enc_of_term t = VObj C_Term [(F_node,VAlt j val)] ->
  has_type (RClass C_Literal) val = false ->
  (has_type (RClass C_Prim) val = false \/
   exists o w s ts, t = Syntax.Prim o w s ts /\
     (Z.eqb (Z.of_nat (op_number o)) 7 && Nat.eqb (List.length ts) 1) = false /\
     compares o ts = false /\ represents o ts = false) ->
  truth_input E a ds limits G St t.
Proof.
  intros * Shape NotLiteral Kind.
  intros k K M n p holds start Early Back Builder Input Away Size.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof Input as Get. unfold fetch in Get.
  destruct (lookup (root p) M) as [cl|] eqn:Found;[|discriminate Get].
  destruct (current p cl) eqn:Live;[|discriminate Get].
  set (addr := if has_type (RClass C_Prim) val then Some (prim_part p cl j) else None).
  set (N := prim_heap M n holds addr).
  destruct (fallback_entry E a p holds k K M n t j val fields cl
    Shape NotLiteral Kind Back Found Live Input Early Obj Size) as (d & Later & Entry).
  assert (Model : NativeKernelLinear.builder_at N a ds limits G fuel_bound St).
  { unfold N,prim_heap,holds_heap. do 2 (apply builder_above;[|lia]). exact Builder. }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fs & This).
  right. right. exists p,(at_cell d),t,1,false,(boolean_reply a p n d),
    (Automatic d::prim_frames n k K),(bool_heap N d),(S d).
  split;[lia|]. split.
  - exact (passage_join _ _ _ _ _ _ Entry (fallback_call E a p N n _ d fs This ltac:(lia))).
  - split;[apply builder_above;[exact Model|lia]|].
    split;[unfold bool_heap,N,prim_heap,holds_heap;do 3 rewrite NativeCxxLogic.fetch_there by lia;exact Input|].
    split;[exact Away|]. split;[exact Size|]. split;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|].
    split;[change (d <> a);lia|]. split;[unfold fits_width;lia|].
    split.
    2: { apply (boolean_tail E a p n d M holds addr k K Early ltac:(lia)).
         unfold N,prim_heap,holds_heap. rewrite NativeCxxLogic.fetch_there by (change (n <> S (S n));lia).
         exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
    split.
    2: { exists k,K,M,p,n,holds. split;[left;exists d,addr;auto|].
         intros;apply resting. }
    split.
    2: { intros i g v l slot flag Other Hit Expr. unfold bool_heap in Hit. cbn [lookup] in Hit.
         destruct (Nat.eqb i d);[injection Hit as _ <-;discriminate Expr|].
         exact (primitive_expression _ _ _ _ _ _ _ _ _ _ _ Other Hit Expr). }
    intros change f result Bad. unfold N,bool_heap,prim_heap,holds_heap.
    rewrite !changed_above by lia. destruct result as [v|e].
    + destruct Bad as (err & -> & Error).
      exact (suspended_refusal E f err k K (changed_builder a change M) _ Error
        (reject_boolean E a p n d (changed_builder a change M) holds addr f err Error)).
    + exists [],f,(Thrown e). split;[lia|]. split;[exact I|]. split;[exact Bad|]. do 3 apply pass_drop. apply builder_unwind.
Qed.

Lemma literal_prefix : forall E a ds limits G St w s z,
  truth_input E a ds limits G St (Syntax.Lit w s z).
Proof.
  intros E a ds limits G St w s z.
  intros k K M n p holds start Early Back Builder Input Away Size.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof Input as Get. unfold fetch in Get.
  destruct (lookup (root p) M) as [cl|] eqn:Found;[|discriminate Get].
  destruct (current p cl) eqn:Live;[|discriminate Get].
  set (N := lit_heap M n holds p cl).
  assert (This : fetch N (at_cell a) = Some (VObj C_Builder fields)).
  { unfold N,lit_heap,eq_memory,holds_heap. do 2 rewrite NativeCxxLogic.fetch_there by (cbn;lia). exact Obj. }
  destruct (lit_enter E a p k K M n w s z holds cl fields Back Found Live Input (proj2 Size) This)
    as (ret & Reply & Entry).
  destruct (Bool.eqb (negb (Z.eqb z 0)) holds).
  - left. exists (S (S (S n))). split;[lia|].
    unfold accepted in Entry. rewrite (Reply true VUnit) in Entry. refine (passage_join _ [] _ _ [] _ Entry _).
    do 2 apply pass_leave.
    eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|apply resting].
  - right. left. exists ret,(lit_frames n k K),N,(S (S (S (S n)))).
    split;[lia|]. split;[exact Entry|].
    split.
    + unfold N,lit_heap,eq_memory,holds_heap. do 2 (apply builder_above;[|lia]). exact Builder.
    + unfold truth_release,N,lit_heap,eq_memory,holds_heap.
      split;[now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia|]. split.
      * intros. do 2 apply pass_drop. apply builder_unwind.
      * intros. rewrite !NativeCxxHeapLogic.update_cons_ne by lia.
        cbn [ends]. unfold accepted. rewrite (Reply true VUnit). do 2 apply pass_leave.
        eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|apply resting].
Qed.

Lemma negation_prefix : forall E a ds limits G St w s x,
  truth_input E a ds limits G St x ->
  truth_input E a ds limits G St (Syntax.Prim Syntax.ONot w s [x]).
Proof.
  intros * IH.
  intros k K M n p holds start Early Back Builder Input Away Size.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof Input as Get. unfold fetch in Get.
  destruct (lookup (root p) M) as [cl|] eqn:Found;[|discriminate Get].
  destruct (current p cl) eqn:Live;[|discriminate Get].
  set (b := primitive_pointer p cl). set (term := value_argument b cl 0).
  set (N := primitive_heap M n holds p cl).
  set (F := [Automatic (S (S n));Automatic n]).
  set (J := F ++ Caller k::K).
  set (d := S (S (S (S (S n))))).
  pose proof (primitive_fields a p cl M n holds Syntax.ONot w s [x] fields Back Found Live Input Early Obj) as Data.
  destruct (negation_call E a p cl M n holds w s x k K Data) as (ret & Exit & Text).
  pose proof (prim_enter E a p k K M n _ holds cl 3 (NativeKernelLinear.enc_prim Syntax.ONot w s [x])
      Back Found Live Input eq_refl eq_refl) as Start.
  pose proof (passage_join _ _ _ _ _ _ Start Text) as Test.
  destruct Data as (Slot & _ & Prim & _).
  assert (Args : fetch N (NativeCxxValue.member b F_arguments) = Some (VVec (RClass C_Term) [enc_of_term x])).
  { eapply NativeCxxLogic.fetch_member;[exact Prim|reflexivity]. }
  assert (Read : fetch N term = Some (enc_of_term x)).
  { eapply NativeCxxLogic.fetch_extend;[exact Slot|exact Args|reflexivity]. }
  assert (Model : NativeKernelLinear.builder_at N a ds limits G fuel_bound St).
  { unfold N,primitive_heap,prim_heap,holds_heap. do 2 (apply builder_above;[|lia]). exact Builder. }
  pose proof Size as (_ & _ & Fits & _).
  destruct (IH ret J N d term (negb holds) ltac:(lia) ltac:(change (root p < d);lia) Model Read Away Fits)
    as [(g & Later & Done)|[(next & frames & L & g & Later & Call & Kept)|
      (q & ty & t & u & sign & next & frames & L & g & Later & Call & Kept & Fetch & Other & Small &
       TypeOf & Off & Width & [[Reply Inherited] Site] & Next)]].
  - left. exists g. split;[lia|].
    refine (passage_join _ [] _ _ [] _ (passage_join _ _ _ _ _ _ Test Done) _).
    cbn [ends]. unfold accepted. rewrite (Exit true VUnit). do 2 apply pass_leave.
    eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|apply resting].
  - right. left. exists next,frames,L,g. split;[lia|].
    destruct Kept as (Active & Same & ThrownAt & BackAt).
    split;[exact (passage_join _ _ _ _ _ _ Test Call)|]. split;[exact Active|].
    split.
    + rewrite Same. unfold N,primitive_heap,prim_heap,holds_heap.
      now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
    + split.
      * intros clock e. refine (passage_join _ [] _ _ [] _ (ThrownAt clock e) _).
        do 2 apply pass_drop. apply builder_unwind.
      * intros clock cell. refine (passage_join _ [] _ _ [] _ (BackAt clock cell) _).
        unfold N,primitive_heap,prim_heap,holds_heap. rewrite !NativeCxxHeapLogic.update_cons_ne by lia.
        cbn [ends]. unfold accepted. rewrite (Exit true VUnit). do 2 apply pass_leave.
        eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|apply resting].
  - right. right. exists q,ty,t,u,sign,next,frames,L,g. split;[lia|].
    split;[exact (passage_join _ _ _ _ _ _ Test Call)|].
    refine (conj Kept (conj Fetch (conj Other (conj Small (conj TypeOf (conj Off (conj Width _))))))).
    assert (Pass : forall change c result, truth_rejected result ->
        passage E [] (ends ret J (State (changed_builder a change N) c) result)
          (ends k K (State (changed_builder a change M) c) result)).
    { intros change c result Error. unfold N,primitive_heap,prim_heap,holds_heap.
      rewrite !changed_above by lia. destruct result as [v|e].
      - destruct Error as (err & -> & _). cbn [ends]. unfold rejected. rewrite (Exit false err). do 2 apply pass_leave.
        eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|apply resting].
      - do 2 apply pass_drop. apply builder_unwind. }
    assert (Lift : forall change f call, reject_to E ret J (changed_builder a change N) f call ->
        reject_to E k K (changed_builder a change M) f call).
    { intros change f call (price & c & result & Time & Error & Only & End).
      exists price,c,result. refine (conj Time (conj Error (conj Only _))).
      rewrite <- (app_nil_r price). exact (passage_join _ _ _ _ _ _ End (Pass change c result Error)). }
    split.
    + split.
      { split;[intros change f prior Bad;exact (Lift change f _ (Reply change f prior Bad))|].
        intros i g0 v loc l flag OtherCell Found0 Expr.
        exact (primitive_expression _ _ _ _ _ _ _ _ _ _ _ OtherCell
          (Inherited _ _ _ _ _ _ OtherCell Found0 Expr) Expr). }
      destruct Site as (callback & stack & Base & arg & stamp & bit & Origin & Through).
      exists callback,stack,Base,arg,stamp,bit. split;[exact Origin|].
      intros clock result Error. refine (passage_join _ [] _ _ [] _ (Through clock result Error) _).
      exact (Pass None clock result Error).
    + refine (take_operand_map _ _ _ _ _ _ _ _ _ Next _ _).
      * intros cell. exact (Lift (Some cell)).
      * intros cell f source call changed_fields Value (Lower & Sent). split.
        { intros j Low. rewrite (Lower j Low). unfold N,primitive_heap,prim_heap,holds_heap.
          now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
        unfold N,primitive_heap,prim_heap,holds_heap in Sent. rewrite !NativeCxxHeapLogic.update_cons_ne in Sent by lia.
        refine (passage_join _ [] _ _ [] _ Sent _).
        cbn [ends]. unfold accepted. rewrite (Exit true VUnit). do 2 apply pass_leave.
        eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|apply resting].
Qed.

Lemma failed_unbounded_prefix_at : forall E a p cl M n holds k K f result pos,
  let N := primitive_heap M n holds p cl in
  let b := primitive_pointer p cl in let ret := fit_exact a p n in
  let F := prim_frames n k K in
  early_value result ->
  reject_to E k K M f (ends (at_value pos (at_cell a) b) (value_frames pos ret F) (State (value_locals pos N) f) result).
Proof.
  intros * Bad. destruct result as [v|e].
  2: { exists [],f,(Thrown e). split;[lia|]. split;[exact I|]. split;[exact Bad|].
       refine (passage_join _ [] _ _ [] _ _ _);[exact (value_unwinds E N f (at_cell a) b pos e ret F)|].
       do 2 apply pass_drop. apply builder_unwind. }
  destruct Bad as (err & -> & Error).
  pose proof (value_rejected E N f (at_cell a) b pos err ret F Error) as Exit.
  set (d := after err (S f)) in *.
  assert (Time : f < d) by (unfold d,after;destruct (owns_storage err);lia).
  unfold forwarded in Exit. destruct (refusal E err (S f)) as [e|] eqn:BadCopy.
  - exists (copy_request err (S f)),d,(Thrown e). split;[lia|]. split;[exact I|].
    split;[exact (copied_failure _ _ _ _ BadCopy)|].
    rewrite <- (app_nil_r (copy_request err (S f))). eapply passage_join;[exact Exit|].
    do 2 apply pass_drop. apply builder_unwind.
  - destruct (suspended_refusal E d err k K M _ Error
      (fit_rejected E M n a p cl holds None d err Error)) as (price & c & r & Later & Failure & Only & Out).
    exists (copy_request err (S f) ++ price),c,r. split;[lia|]. split;[exact Failure|].
    split;[exact Only|].
    exact (passage_join _ _ _ _ _ _ Exit Out).
Qed.

Lemma failed_unbounded_prefix : forall E a p cl M n holds k K f result,
  let N := primitive_heap M n holds p cl in
  let b := primitive_pointer p cl in let ret := fit_exact a p n in
  let F := prim_frames n k K in
  early_value result ->
  reject_to E k K M f (ends (from_lhs (at_cell a) b) (Caller ret::F) (State N f) result).
Proof.
  intros * Bad. exact (failed_unbounded_prefix_at E a p cl M n holds k K f result LeftValue Bad).
Qed.

Lemma paired_prefix : forall E a ds limits G St o w s x y,
  Linear.is_comparison o = true \/ Linear.is_fits o = true ->
  truth_input E a ds limits G St (Syntax.Prim o w s [x;y]).
Proof.
  intros * Op.
  intros k K M n p holds start Early Back Builder Input Away Size.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof Input as Get. unfold fetch in Get.
  destruct (lookup (root p) M) as [cl|] eqn:Found;[|discriminate Get].
  destruct (current p cl) eqn:Live;[|discriminate Get].
  set (b := primitive_pointer p cl). set (N := primitive_heap M n holds p cl).
  set (F := prim_frames n k K). set (d := S (S (S (S (S n))))).
  pose proof Size as (Width & Count & X & Y & _).
  pose proof (primitive_fields a p cl M n holds o w s [x;y] fields Back Found Live Input Early Obj) as Data.
  pose proof (select_truth E a p cl M n holds o w s [x;y] k K Back Found Live Input
    Data Count (andb_false_r _)) as Dispatch.
  unfold selected_command,selected_clock,compares,represents in Dispatch.
  pose proof Data as (Slot & Current & Prim & Flag & fs & This).
  assert (Args : fetch N (NativeCxxValue.member b F_arguments) =
      Some (VVec (RClass C_Term) [enc_of_term x;enc_of_term y])).
  { eapply NativeCxxLogic.fetch_member;[exact Prim|reflexivity]. }
  pose proof (paired_tail E a p n b o w s x y N F cl Early Away
    (NativeCxxLogic.fetch_here _ _ _ [] _) Slot Current Prim Y Width) as [CmpTail FitTail].
  right. right.
  assert (Call : exists ret J c, n < c /\
    passage E [] start (Running (value_call (at_cell a) b cl 0 ret) J (State N c)) /\
    issued_refusal E a k K M ret J N /\ take_operand E a ret J N (truth_exit_at E a k K M) (truth_pass_at E a k K M)).
  { destruct Op as [Cmp|Fits].
    - rewrite Cmp in Dispatch.
      exists (compare_lhs a p n),F,(S d). split;[lia|].
      split;[exact (passage_join _ _ _ _ _ _ Dispatch (compare_first E a p cl M n holds o w s x y F d Data))|].
      split.
      2: { apply (CmpTail holds Flag Cmp). intros cell c rows z f err Error. unfold N,primitive_heap,prim_heap,holds_heap.
           rewrite !NativeCxxHeapLogic.update_cons_ne by lia.
           exact (truth_refusal E f err k K (update a cell M) _ Error
             (reject_comparison E a p n (update a cell M) holds cl (Caller k::K) f err (RightValue c rows z) Error)). }
      split.
      2: { exists k,K,M,p,n,holds. split;[right;exists cl;split;[reflexivity|left;now split]|].
           intros;apply resting. }
      split;[|apply primitive_expression].
      intros change f result Bad. unfold N,primitive_heap,prim_heap,holds_heap.
      rewrite !changed_above by lia. destruct result as [v|e].
      + destruct Bad as (err & -> & Error). exact (truth_refusal E f err k K (changed_builder a change M) _ Error
          (reject_comparison E a p n (changed_builder a change M) holds cl (Caller k::K) f err LeftValue Error)).
      + exists [],f,(Thrown e). split;[lia|]. split;[exact I|]. split;[exact Bad|].
        do 2 apply pass_drop. apply builder_unwind.
    - assert (No : Linear.is_comparison o = false) by (destruct o;discriminate Fits || reflexivity).
      rewrite No,Fits in Dispatch.
      exists (from_lhs (at_cell a) b),(Caller (fit_exact a p n)::F),(S (S d)).
      split;[lia|]. split.
      2: { split.
           - split.
             2: { exists k,K,M,p,n,holds. split;[right;exists cl;split;[reflexivity|right;now split]|].
                  intros;apply resting. }
             split;[|apply primitive_expression].
             intros change f result Bad. unfold N,primitive_heap,prim_heap,holds_heap.
             rewrite !changed_above by lia.
             exact (failed_unbounded_prefix_at E a p cl (changed_builder a change M) n holds k K f result LeftValue Bad).
           - apply FitTail. intros cell c rows z f err Error. unfold N,primitive_heap,prim_heap,holds_heap.
             rewrite !NativeCxxHeapLogic.update_cons_ne by lia.
             exact (failed_unbounded_prefix_at E a p cl (update a cell M) n holds k K f (value_error err)
               (RightValue c rows z) (ex_intro _ err (conj eq_refl Error))). }
      refine (passage_join _ [] _ _ [] _ (passage_join _ _ _ _ _ _ Dispatch
        (exact_called E a p cl M n holds o w s x y F (S d) Data)) _).
      exact (unbounded_first E N (S d) (at_cell a) b o w s x y (fit_exact a p n) F fs cl This Prim Slot Current). }
  destruct Call as (ret & J & c & Later & Text & BackTo).
  exists (value_argument b cl 0),(NativeCxxValue.member b F_type),x,w,s,ret,J,N,c.
  split;[exact Later|]. split;[exact Text|]. split.
  - unfold N,primitive_heap,prim_heap,holds_heap. do 2 (apply builder_above;[|lia]). exact Builder.
  - split;[eapply NativeCxxLogic.fetch_extend;[exact Slot|exact Args|reflexivity]|].
    split;[exact Away|]. split;[exact X|].
    split;[eapply NativeCxxLogic.fetch_member;[exact Prim|reflexivity]|].
    exact (conj Away (conj Width BackTo)).
Qed.

Theorem truth_until_value : forall E a ds limits G St t, truth_input E a ds limits G St t.
Proof.
  intros E a ds limits G St. apply truth_cases.
  - exact (fallback_prefix E a ds limits G St).
  - exact (literal_prefix E a ds limits G St).
  - exact (negation_prefix E a ds limits G St).
  - intros. apply paired_prefix. now left.
  - intros. apply paired_prefix. now right.
Qed.

Lemma truth_declined : forall E a M n q f lhs d rhs j source k K cb env places ret c result,
  let N := truth_store (eq_store M n q 1 false) f lhs d rhs j source in
  let F := truth_stack (Caller k::K) n f d j in
  let leave := fun v => Leave (ret (CReturn v)) in
  truth_return cb -> builder_answer a env places (fun u => Leave (ret u)) k ->
  truth_rejected result ->
  exists price g answer, c <= g /\ (allocation_exit result -> rejected_system answer) /\
    passage E price (ends cb F (State N c) result) (ends leave K (State M g) answer).
Proof.
  intros * Reply (_ & Refuse) Error.
  destruct result as [v|e].
  - destruct Error as (err & -> & Kind).
    exists (copy_request err (S c)),(after err (S c)),(translation_failure E c err).
    split;[unfold after;destruct (owns_storage err);lia|].
    split;[intro;now apply translation_rejected|].
    cbn [ends]. unfold rejected. rewrite (Reply false err). do 5 apply pass_leave.
    eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|].
    exact (Refuse E K M c err Kind).
  - exists [],c,(Thrown e). split;[lia|]. split;[intro H;split;[|intros];exact H|]. do 5 apply pass_drop. apply builder_unwind.
Qed.

Lemma truth_passed : forall E a M n q f lhs d rhs j source k K cb env places ret c fields,
  let N := truth_store (eq_store M n q 1 false) f lhs d rhs j source in
  let F := truth_stack (Caller k::K) n f d j in
  let cmd := request_done a env places (fun u => Leave (ret u)) in
  a < n -> S n < f -> f < d -> d < j ->
  fetch N (at_cell a) = Some (VObj C_Builder fields) ->
  truth_return cb -> builder_answer a env places (fun u => Leave (ret u)) k ->
  passage E [] (ends cb F (State N c) (Normal (accepted VUnit))) (Running cmd K (State M (S c))).
Proof.
  intros * Early Before Later Last Obj Reply (Yes & _).
  assert (This : fetch M (at_cell a) = Some (VObj C_Builder fields)).
  { unfold N,truth_store,eq_store,eq_memory,NativeUnrTableBuildNormalCompare.normalized_pair,
      NativeUnrTableBuildNormalPair.normal_slot in Obj.
    do 5 rewrite NativeCxxLogic.fetch_there in Obj by (cbn;lia). exact Obj. }
  cbn [ends]. unfold accepted. rewrite (Reply true VUnit). do 5 apply pass_leave.
  eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|].
  exact (Yes E K M c VUnit fields This).
Qed.

Definition constraint_resume E a cont J L ret K M env places :=
  lookup a L = lookup a M /\
  (forall c e, passage E [] (ends cont J (State L c) (Thrown e))
    (ends (fun v => Leave (ret (CReturn v))) K (State M c) (Thrown e))) /\
  forall c cl fields, contents cl = VObj C_Builder fields ->
    passage E [] (ends cont J (State (update a cl L) c) (Normal (accepted VUnit)))
      (Running (request_done a env places (fun u => Leave (ret u))) K (State (update a cl M) (S c))).

Lemma truth_to_lookup : forall i tau own h K k cb env places ret a M n q f lhs d rhs j source
    ds limits G St term t holds,
  let N := truth_store (eq_store M n q 1 false) f lhs d rhs j source in
  let F := truth_stack (Caller k::K) n f d j in
  let test := ask_truth a term holds cb in let here := at_host i tau own h test F in
  let entry := (tau,Running test F (State N (S (S j)))) in
  let leave := fun v => Leave (ret (CReturn v)) in
  let next := request_done a env places (fun u => Leave (ret u)) in
  owed i -> fit (environment i) -> client_at i here entry ->
  a < n -> S n < f -> f < d -> d < j ->
  NativeKernelLinear.builder_at N a ds limits G fuel_bound St ->
  fetch N term = Some (enc_of_term t) -> root term <> a -> NativeKernelTrees.term_fits t ->
  truth_return cb -> builder_answer a env places (fun u => Leave (ret u)) k ->
  (exists events picks out L key x w s frames resume,
     let cmd := cache_find a key resume in let call := at_host i picks own out cmd frames in
     host_walk here events call /\ client_at i call (picks,Running cmd frames (State L (S key))) /\
     NativeKernelLinear.builder_at L a ds limits G (Nat.pred fuel_bound) St /\
     NativeKernelLinearValues.key_fits (w,s,x) /\ fetch L (at_cell key) = Some (enc_typed w s x) /\
      issued_operand a key L resume w s x (actual i) frames fuel_bound St ds limits G ret K M /\
      lookup_from k a key L resume w s x (actual i) frames ret K M (Nat.pred fuel_bound) St env places) \/
  (exists events picks out clock answer,
     let final := response_point (actual i) picks own out leave K answer 0 in
     host_walk here events final /\ client_at i final (picks,ends leave K (State M clock) answer) /\
     a < clock /\ allocation_exit answer) \/
  (exists events out clock,
     let call := at_host i tau own out next K in
     host_walk here events call /\ client_at i call (tau,Running next K (State M clock)) /\ j < clock) \/
  (exists events out clock continuation frames L,
     let cmd := impossible_call a continuation in let call := at_host i tau own out cmd frames in
     host_walk here events call /\ client_at i call (tau,Running cmd frames (State L clock)) /\
     NativeKernelLinear.builder_at L a ds limits G fuel_bound St /\ j < clock /\
     constraint_resume (actual i) a continuation frames L ret K M env places).
Proof.
  intros * Ow Fit At Early Before Later Last Model Input Away Size Reply Answer.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Input (running_below _ _ _ _ _ _ _ _ At)) as Back.
  assert (Begin : through_call i entry (table_reply i (turn (actual i))) [] entry).
  { apply keep_course;[constructor|intros [Lost|Lost];discriminate]. }
  destruct (truth_until_value (actual i) a ds limits G St t cb F N (S (S j)) term holds
    ltac:(lia) Back Model Input Away Size)
    as [(g & Time & Success)|[(cont & J & L & g & Time & Impossible & Current & Same & Raised & Resume)|
      (p & ty & x & w & s & cont & J & L & g & Time & Get & Current & Read & Off & Small &
       TypeOf & Other & Width & [[Decline Inherited] Refusal] & Tail)]].
  - destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
    pose proof (truth_passed (actual i) a M n q f lhs d rhs j source k K cb env places ret g fields
      Early Before Later Last Obj Reply Answer) as Done.
    destruct (client_progress i entry [] (turn (actual i)) tau own h test F N (S (S j)) (fun _ => next)
      K (State M (S g)) (Normal (RVal VUnit)) [] Begin At (passage_join _ _ _ _ _ _ Success Done))
      as (steps & events & out & _ & _ & Move & _ & Seen).
    right. right. left. exists events,out,(S g). split;[exact Move|]. split;[exact Seen|lia].
  - destruct (client_progress i entry [] (turn (actual i)) tau own h test F N (S (S j))
      (fun _ => impossible_call a cont) J (State L g) (Normal (RVal VUnit)) [] Begin At Impossible)
      as (steps & events & out & _ & _ & Move & _ & Seen).
    right. right. right. exists events,out,g,cont,J,L.
    split;[exact Move|]. split;[exact Seen|]. split;[exact Current|]. split;[lia|].
    split.
    + rewrite Same. unfold N,truth_store,eq_store,eq_memory,NativeUnrTableBuildNormalCompare.normalized_pair,
        NativeUnrTableBuildNormalPair.normal_slot.
      now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
    + split.
      * intros clock e. refine (passage_join _ [] _ _ [] _ (Raised clock e) _).
        do 5 apply pass_drop. apply builder_unwind.
      * intros clock cl fields Value.
        refine (passage_join _ [] _ _ [] _ (Resume clock cl) _).
        assert (Changed : fetch (update a cl N) (at_cell a) = Some (VObj C_Builder fields)).
        { destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ Model) as [old Found].
          unfold fetch. cbn [root at_cell]. rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Found).
          exact (f_equal (@Some value) Value). }
        unfold N,truth_store,eq_store,eq_memory,NativeUnrTableBuildNormalCompare.normalized_pair,
          NativeUnrTableBuildNormalPair.normal_slot in Changed |- *.
        rewrite !NativeCxxHeapLogic.update_cons_ne in Changed |- * by lia.
        exact (truth_passed (actual i) a (update a cl M) n q f lhs d rhs j source k K cb env places ret clock fields
          Early Before Later Last Changed Reply Answer).
  - destruct (client_progress i entry [] (turn (actual i)) tau own h test F N (S (S j))
      (fun _ => builder_value a p ty cont) J (State L g) (Normal (RVal VUnit)) [] Begin At Get)
      as (steps & events & out & _ & _ & Move & _ & Seen).
    destruct (value_before_table i tau own out cont J L g a p ty ds limits G fuel_bound St
      x w s Ow Fit Seen Current Read Off Small TypeOf Other Width)
      as [(hist & picks & held & c & prior & es & Walk & Run & Linked & TimeAt & _ & Failure)|
          (hist & picks & held & c & y & R & es & Walk & _ & Linked & Fresh & _ & Take & End & Valid & Key & Normalized & Normal & TypeRead & Restore)].
    + destruct (Decline None c prior Failure) as (price & b & r & Large & Error & Only & Old).
      destruct (truth_declined (actual i) a M n q f lhs d rhs j source k K cb env places ret b r Reply Answer Error)
        as (tail & clock & answer & Final & Preserve & Exit).
      destruct (response_progress i _ es (turn (actual i)) picks own held cont J L c prior leave K
        (State M clock) answer (price ++ tail) Run Linked (passage_join _ _ _ _ _ _ Old Exit))
        as (pre & more & saved & _ & _ & Drop & _ & There).
      right. left. exists (events ++ hist ++ more),picks,saved,clock,answer. split;[|split;[exact There|split;[lia|exact (proj1 (Preserve Only))]]].
      eapply walks_together;[exact Move|exact (walks_together _ _ _ Walk _ _ Drop)].
    + left. eexists (events ++ hist),picks,held,_,_,y,w,s,_,_.
      split;[exact (walks_together _ _ _ Move _ _ Walk)|]. split;[exact Linked|].
      split.
      2: { split;[exact Valid|]. split;[exact Key|].
           assert (Finish : forall change g0 start, reject_to (actual i) cb
               (truth_stack (Caller k::K) n f d j) (changed_builder a change N) g0 start ->
             exists price clock answer, g0 <= clock /\ rejected_system answer /\
               passage (actual i) price start (ends leave K (State (changed_builder a change M) clock) answer)).
           { intros change g0 start (price & b & r & Large & Error & Only & Old).
             unfold N,truth_store,eq_store,eq_memory,NativeUnrTableBuildNormalCompare.normalized_pair,
               NativeUnrTableBuildNormalPair.normal_slot in Old.
             rewrite !changed_above in Old by lia.
             destruct (truth_declined (actual i) a (changed_builder a change M) n q f lhs d rhs j source
               k K cb env places ret b r Reply Answer Error) as (tail & clock & answer & Final & Preserve & Exit).
             exists (price ++ tail),clock,answer. split;[lia|]. split;[exact (Preserve Only)|].
             exact (passage_join _ _ _ _ _ _ Old Exit). }
           assert (After : forall change g0 result, early_value result ->
             exists price clock answer, g0 <= clock /\ rejected_system answer /\
               passage (actual i) price (ends cont J (State (changed_builder a change L) g0) result)
                 (ends leave K (State (changed_builder a change M) clock) answer)).
           { intros change g0 result Failed. exact (Finish change g0 _ (Decline change g0 result Failed)). }
           destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Current) as (fields & Obj).
           pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj (running_below _ _ _ _ _ _ _ _ Seen)) as Low.
           split.
           { exists p,ty,x,L,g,cont,J,c,R.
             split;[exact Current|]. split;[reflexivity|]. split;[exact Normalized|]. split;[exact TypeRead|].
             split;[exact Other|]. split;[exact Low|]. split;[exact Fresh|]. split;[exact Restore|].
             split;[exact Normal|]. split;[exact Take|]. split;[reflexivity|]. split;[reflexivity|].
             intros clock answer Error.
             destruct (After None clock answer Error) as (price & final & value & Late & Only & Exit).
             exists price,final,value. exact (conj Late (conj (proj1 Only) Exit)). }
           split.
           2: { split. 2: { split.
                   2: { intros m (f' & w' & s' & t' & k' & J' & M' & _ & _ & Frames & _).
                        unfold prepared_stack,division_stack in Frames. injection Frames. intros.
                        assert (m = g) by congruence. subst m.
                        exists cont,J,L,env,places,n.
                        split;[exact Early|]. split;[lia|]. split;[exact Answer|]. split;[exact Restore|].
                        split.
                        { intros pos gen val loc l bit Away0 Found Expr.
                          pose proof (prepared_expression _ _ _ _ _ _ _ _ _ Take pos gen val loc l bit Away0 Found Expr) as Old.
                          exact (equality_expression a M n q 1 false pos gen val loc l bit Away0
                            (comparison_expression a _ f lhs d rhs j source pos gen val loc l bit Away0
                              (Inherited _ _ _ _ _ _ Away0 Old Expr) Expr) Expr). }
                        right. exists cb,q,f,lhs,d,rhs,j,source. exact (conj Reply Refusal). }
                   eapply take_restored; [exact Take|].
                   refine (take_operand_map _ _ _ _ _ _ _ _ _ Tail _ _).
                   - intros cell. exact (Finish (Some cell)).
                   - intros cl clock original prior new_fields Value (Lower & Sent).
                     split.
                     { intros ix LowIx. rewrite (Lower ix LowIx).
                       unfold N,truth_store,eq_store,eq_memory,NativeUnrTableBuildNormalCompare.normalized_pair,
                         NativeUnrTableBuildNormalPair.normal_slot.
                       now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
                     refine (passage_join _ [] _ _ [] _ Sent _).
                     assert (Changed : fetch (update a cl N) (at_cell a) = Some (VObj C_Builder new_fields)).
                     { destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ Model) as [old Found].
                       unfold fetch. cbn [root at_cell]. rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Found).
                       exact (f_equal (@Some value) Value). }
                     unfold N,truth_store,eq_store,eq_memory,NativeUnrTableBuildNormalCompare.normalized_pair,
                       NativeUnrTableBuildNormalPair.normal_slot in Changed |- *.
                     rewrite !NativeCxxHeapLogic.update_cons_ne in Changed |- * by lia.
                     exact (truth_passed (actual i) a (update a cl M) n q f lhs d rhs j source k K cb env places ret clock new_fields
                       Early Before Later Last Changed Reply Answer). }
                 exact (refused_value (actual i) a g c w s y cont J L R fuel_bound ret K M Low Fresh Take
                  (fun cl => After (Some cl))). }
           do 7 eexists.
           split;[reflexivity|]. split;[exact End|]. split;[exact Normalized|]. split;[exact TypeRead|]. split;[exact Other|].
           split.
           2: { exists c,w,s,y,cont,J,R. exact (conj Low (conj Fresh (conj eq_refl eq_refl))). }
           intros g0 result Failed.
           destruct (After None g0 result Failed) as (price & clock & answer & Large & Only & Exit).
           exists price,clock,answer. split;[exact Large|]. split;[exact Only|].
           exact (passage_join _ [] _ _ _ _ (Restore g0 result) Exit). }
      exact End.
Qed.

Theorem truth_before_table : forall i tau own h K k cb env places ret a M n q f lhs d rhs j source
    ds limits G St term t holds,
  let N := truth_store (eq_store M n q 1 false) f lhs d rhs j source in
  let F := truth_stack (Caller k::K) n f d j in
  let test := ask_truth a term holds cb in let here := at_host i tau own h test F in
  let entry := (tau,Running test F (State N (S (S j)))) in
  let leave := fun v => Leave (ret (CReturn v)) in
  let next := request_done a env places (fun u => Leave (ret u)) in
  owed i -> fit (environment i) -> client_at i here entry ->
  a < n -> S n < f -> f < d -> d < j ->
  NativeKernelLinear.builder_at N a ds limits G fuel_bound St ->
  fetch N (cache_field a) = Some (map_value T_values []) ->
  fetch N term = Some (enc_of_term t) -> root term <> a -> NativeKernelTrees.term_fits t ->
  truth_return cb -> builder_answer a env places (fun u => Leave (ret u)) k ->
  (exists events picks out L key x w s frames resume,
     let cmd := cache_find a key resume in let call := at_host i picks own out cmd frames in
     host_walk here events call /\ client_at i call (picks,Running cmd frames (State L (S key))) /\
     fetch L (cache_field a) = Some (map_value T_values []) /\
     NativeKernelLinearValues.key_fits (w,s,x) /\ fetch L (at_cell key) = Some (enc_typed w s x) /\
      lookup_from k a key L resume w s x (actual i) frames ret K M (Nat.pred fuel_bound) St env places) \/
  (exists events picks out clock answer,
     let final := response_point (actual i) picks own out leave K answer 0 in
     host_walk here events final /\ client_at i final (picks,ends leave K (State M clock) answer) /\
     a < clock /\ allocation_exit answer) \/
  (exists events out clock,
     let call := at_host i tau own out next K in
     host_walk here events call /\ client_at i call (tau,Running next K (State M clock)) /\ j < clock) \/
  (exists events out clock continuation frames L,
     let cmd := impossible_call a continuation in let call := at_host i tau own out cmd frames in
     host_walk here events call /\ client_at i call (tau,Running cmd frames (State L clock)) /\
     NativeKernelLinear.builder_at L a ds limits G fuel_bound St /\ j < clock /\
     constraint_resume (actual i) a continuation frames L ret K M env places).
Proof.
  intros * Ow Fit At Early Before Later Last Model Empty Input Away Size Reply Answer.
  destruct (truth_to_lookup i tau own h K k cb env places ret a M n q f lhs d rhs j source
      ds limits G St term t holds Ow Fit At Early Before Later Last Model Input Away Size Reply Answer)
    as [(events & picks & out & L & key & x & w & s & frames & resume & Walk & Seen & Current & Valid & Key & _ & Keep)|Other];
    [left|now right].
  exists events,picks,out,L,key,x,w,s,frames,resume. split;[exact Walk|]. split;[exact Seen|].
  split;[|exact (conj Valid (conj Key Keep))].
  destruct (builder_tables _ _ _ _ _ _ _ _ _ _ Model Current eq_refl eq_refl eq_refl) as (_ & Same & _).
  now rewrite Same.
Qed.

Definition remaining_facts a M bound env places :=
  List.length places <= bound /\
  exists pc pl ps goal facts Fs P j,
    env = in_builder pc pl ps goal facts a /\
    fetch M goal = Some (enc_of_prop P) /\ root goal < a /\
    NativeKernelTrees.prop_fits P /\ NativeKernelLinearSystem.admitted P /\
    every NativeKernelTrees.prop_fits Fs /\ every NativeKernelLinearSystem.admitted Fs /\
    j + List.length places = List.length Fs /\
    (forall l p Q, nth_error places l = Some p -> nth_error Fs (j+l) = Some Q ->
      root p < a /\ fetch M p = Some (enc_of_prop Q)).

Definition operation_with (keep : list NativeUnrMachine.frame -> NativeCxxLogic.heap -> cell -> Prop -> Prop) i first own a ret K M St (P : links -> list place -> Prop) :=
  (exists events picks out L key x w s frames resume,
     let cmd := cache_find a key resume in let call := at_host i picks own out cmd frames in
     host_walk first events call /\ client_at i call (picks,Running cmd frames (State L (S key))) /\
     fetch L (cache_field a) = Some (map_value T_values []) /\
     NativeKernelLinearValues.key_fits (w,s,x) /\ fetch L (at_cell key) = Some (enc_typed w s x) /\
      (exists cell, keep frames L cell (prepared_lookup a key L resume w s x (actual i) frames ret (Automatic a::K) ((a,cell)::M) (Nat.pred fuel_bound) St))) \/
  (exists events picks out L n frames resume,
    let cmd := impossible_call a resume in let call := at_host i picks own out cmd frames in
    host_walk first events call /\ client_at i call (picks,Running cmd frames (State L n)) /\
    exists ds limits G cell, NativeKernelLinear.builder_at L a ds limits G fuel_bound St /\
      NativeKernelLinear.builder_at ((a,cell)::M) a ds limits G fuel_bound St /\
      builder_links a ((a,cell)::M) 1 0 0 0 2 0 3 0 /\
      fetch ((a,cell)::M) (cache_field a) = Some (map_value T_values []) /\
      exists env places, constraint_resume (actual i) a resume frames L ret (Automatic a::K)
        ((a,cell)::M) env places /\ P env places).

Definition first_operation_for i first own a ret K M St P :=
  operation_with (fun _ _ _ (H : Prop) => H) i first own a ret K M St P.

Definition with_refusals i first own a ret K M St P :=
  operation_with (fun frames L cl (H : Prop) => H /\
    refusal_after (actual i) a frames L ret (Automatic a::K) ((a,cl)::M) (Nat.pred fuel_bound) /\
    exists env places, P env places /\
      next_operand_after (actual i) a frames L (system_exit (actual i) a ret (Automatic a::K) ((a,cl)::M))
        (system_pass (actual i) a ret (Automatic a::K) ((a,cl)::M) env places))
    i first own a ret K M St P.

Definition with_origins entry i first own a ret K M St P :=
  operation_with (fun frames L cl (H : Prop) => H /\
    refusal_after (actual i) a frames L ret (Automatic a::K) ((a,cl)::M) (Nat.pred fuel_bound) /\
    exists env places, P env places /\
      next_operand_after (actual i) a frames L (system_exit (actual i) a ret (Automatic a::K) ((a,cl)::M))
        (system_pass (actual i) a ret (Automatic a::K) ((a,cl)::M) env places) /\
      exists caller, (caller = entry \/ error_source caller) /\
        refusal_origin (actual i) a ret (Automatic a::K) ((a,cl)::M) frames L caller)
    i first own a ret K M St P.

Lemma original_operation : forall entry i first own a ret K M St P,
  with_origins entry i first own a ret K M St P ->
  with_refusals i first own a ret K M St P.
Proof.
  intros * [(events & picks & out & L & key & x & w & s & frames & resume & Walk & Seen & Cache &
    Typed & Val & cl & Prepared & Fail & env & places & Keep & Next & _)|Wait].
  - left. exists events,picks,out,L,key,x,w,s,frames,resume.
    refine (conj Walk (conj Seen (conj Cache (conj Typed (conj Val (ex_intro _ cl _)))))).
    exact (conj Prepared (conj Fail (ex_intro _ env (ex_intro _ places (conj Keep Next))))).
  - now right.
Qed.

Lemma operation_entry : forall i first own a ret K M St P,
  with_refusals i first own a ret K M St P ->
  first_operation_for i first own a ret K M St P.
Proof.
  intros * [(events & picks & out & L & key & x & w & s & frames & resume & Walk & Seen & Cache & Typed & Val & cl & Prepared & _)|Wait].
  - left. exists events,picks,out,L,key,x,w,s,frames,resume.
    exact (conj Walk (conj Seen (conj Cache (conj Typed (conj Val (ex_intro _ cl Prepared)))))).
  - now right.
Qed.

Definition first_operation i first own a ret K M :=
  exists bound, first_operation_for i first own a ret K M Linear.empty (remaining_facts a M bound).

Definition builder_boundary i first own a ret K M St P :=
  let leave := fun v => Leave (ret (CReturn v)) in let F := Automatic a::K in
  (exists events picks out L d answer,
    let final := response_point (actual i) picks own out leave F answer 0 in
    host_walk first events final /\ client_at i final (picks,ends leave F (State L d) answer) /\ a < d /\
    allocation_exit answer /\ exists cl, L = (a,cl)::M) \/
  with_refusals i first own a ret K M St P.

Lemma boundary_prefix : forall i first steps mid own a ret K M St P,
  host_walk first steps mid -> builder_boundary i mid own a ret K M St P ->
  builder_boundary i first own a ret K M St P.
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

Definition issued_boundary entry i first own a ret K M St P :=
  let leave := fun v => Leave (ret (CReturn v)) in let F := Automatic a::K in
  (exists events picks out L d answer,
    let final := response_point (actual i) picks own out leave F answer 0 in
    host_walk first events final /\ client_at i final (picks,ends leave F (State L d) answer) /\ a < d /\
    allocation_exit answer /\ exists cl, L = (a,cl)::M) \/
  with_origins entry i first own a ret K M St P.

Lemma issued_prefix : forall entry i first steps mid own a ret K M St P,
  host_walk first steps mid -> issued_boundary entry i mid own a ret K M St P ->
  issued_boundary entry i first own a ret K M St P.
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

Lemma boundary_projection : forall entry i first own a ret K M St P,
  issued_boundary entry i first own a ret K M St P -> builder_boundary i first own a ret K M St P.
Proof.
  intros * [Exit|Look];[now left|right;exact (original_operation entry _ _ _ _ _ _ _ _ _ Look)].
Qed.

Lemma proposition_issued : forall i tau own h K k refute p a M cell n ds limits G St Q env places ret,
  let N := (a,cell)::M in let F := Automatic a::K in let c := proposition_call refute a p k in
  let first := at_host i tau own h c F in let entry := (tau,Running c F (State N n)) in
  let leave := fun v => Leave (ret (CReturn v)) in
  let next := request_done a env places (fun u => Leave (ret u)) in
  owed i -> fit (environment i) -> client_at i first entry -> a < n ->
  NativeKernelLinear.builder_at N a ds limits G fuel_bound St ->
  builder_links a N 1 0 0 0 2 0 3 0 ->
  fetch N (cache_field a) = Some (map_value T_values []) ->
  fetch N p = Some (enc_of_prop Q) -> root p < a ->
  NativeKernelTrees.prop_fits Q -> NativeKernelLinearSystem.admitted Q ->
  builder_answer a env places (fun u => Leave (ret u)) k ->
  (refute = true -> places = []) ->
  (forall entry, k = entry \/ error_source k -> forall P : links -> list place -> Prop, P env places -> issued_boundary entry i first own a ret K M St P) \/
  exists events picks out d,
    let call := at_host i picks own out next F in
    host_walk first events call /\ client_at i call (picks,Running next F (State N d)) /\ a < d.
Proof.
  intros * leave next Ow Fit At Early Builder Links Empty Read Low Size Allowed Answer Last.
  destruct Q as [T x y| | | | | |];try contradiction.
  - destruct T as [w sign| | |];try contradiction.
    destruct (equation_prefix i tau own h F k refute p a N n ds limits G St w sign x y env places ret
      Ow Fit At Builder Links Answer Read Low Size Early)
      as [[(events & picks & out & d & result & Exit & Seen0 & Time & Only)|
           (events & picks & out & L & key & t & J & cb & Walk & Seen & Current & Valid & Key & Prepared)]|
          (_ & picks & out & q & f & lhs & d & rhs & j & source & term & t & holds & cb &
           start & Head & Seen & _ & Before & Later & End & Current & _ & Arg & Away & Small & Reply)].
    + left. intros k0 Source P Keeps. left. exists events,picks,out,N,d,result.
      exact (conj Exit (conj Seen0 (conj Time (conj Only (ex_intro _ cell eq_refl))))).
    + left. intros k0 Source P Keeps. right. left. exists events,picks,out,L,key,t,w,sign,J,cb.
      split;[exact Walk|]. split;[exact Seen|]. split.
      2: { split;[exact Valid|]. split;[exact Key|]. exists cell.
           destruct Prepared as (Ready & Fail & Next & Origin). split;[exact Ready|]. split;[exact Fail|].
           exists env,places. split;[exact Keeps|]. split;[exact Next|]. exists k. now split. }
      destruct (builder_tables _ _ _ _ _ _ _ _ _ _ Builder Current eq_refl eq_refl eq_refl) as (_ & Same & _).
      now rewrite Same.
    + destruct (builder_tables _ _ _ _ _ _ _ _ _ _ Builder Current eq_refl eq_refl eq_refl) as (_ & Same & _).
      destruct (truth_before_table i picks own out F k cb env places ret a N n q f lhs d rhs j source
        ds limits G St term t holds Ow Fit Seen Early Before Later End Current
        (eq_trans Same Empty) Arg Away Small Reply Answer)
        as [Find|[(history & rho & last & clock & answer & Exit & Seen0 & Time & Only)|
            [(history & last & clock & Walk & Here & Time)|
             (history & last & clock & continuation & frames & L & Walk & Here & Model & _ & Return)]]].
      * left. intros k0 Source P Keeps. refine (issued_prefix k0 _ _ _ _ _ _ _ _ _ _ P Head _). right. left.
        destruct Find as (fs & rho & last & L & key & x0 & width & sign0 & J & resume & Run & Link & Cache & Typed & Val & Lookup).
        exists fs,rho,last,L,key,x0,width,sign0,J,resume. split;[exact Run|]. split;[exact Link|].
        split;[exact Cache|]. split;[exact Typed|]. split;[exact Val|]. exists cell.
        destruct Lookup as (Ready & Fail & Next & Origin). split;[exact Ready|]. split;[exact Fail|].
        exists env,places. split;[exact Keeps|]. split;[exact Next|]. exists k. now split.
      * left. intros k0 Source P Keeps. refine (issued_prefix k0 _ _ _ _ _ _ _ _ _ _ P Head _). left.
        exists history,rho,last,N,clock,answer.
        exact (conj Exit (conj Seen0 (conj Time (conj Only (ex_intro _ cell eq_refl))))).
      * right. exists (start ++ history),picks,last,clock.
        split;[exact (walks_together _ _ _ Head _ _ Walk)|]. split;[exact Here|lia].
      * left. intros k0 Source P Keeps. right. right. exists (start ++ history),picks,last,L,clock,frames,continuation.
        split;[exact (walks_together _ _ _ Head _ _ Walk)|]. split;[exact Here|].
        exists ds,limits,G,cell. split;[exact Model|]. split;[exact Builder|].
        split;[exact Links|]. split;[exact Empty|]. exists env,places. exact (conj Return Keeps).
  - destruct (false_leaves (actual i) refute p a M cell n K k env places ret ds limits G fuel_bound
      St Builder Answer Last Read) as (price & L & d & answer & Time & Head & Only & Exit).
    destruct (client_progress i entry [] (turn (actual i)) tau own h c F N n leave F (State L d) answer price
      ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) At Exit)
      as (steps & events & out & _ & _ & Move & _ & Seen).
    left. intros k0 Source P Keeps. left. exists events,tau,out,L,d,answer. split;[exact Move|].
    split;[exact Seen|]. split;[lia|exact (conj Only Head)].
Qed.

Lemma proposition_boundary : forall i tau own h K k refute p a M cell n ds limits G St Q env places ret,
  let N := (a,cell)::M in let F := Automatic a::K in let c := proposition_call refute a p k in
  let first := at_host i tau own h c F in let entry := (tau,Running c F (State N n)) in
  let leave := fun v => Leave (ret (CReturn v)) in
  let next := request_done a env places (fun u => Leave (ret u)) in
  owed i -> fit (environment i) -> client_at i first entry -> a < n ->
  NativeKernelLinear.builder_at N a ds limits G fuel_bound St ->
  builder_links a N 1 0 0 0 2 0 3 0 ->
  fetch N (cache_field a) = Some (map_value T_values []) ->
  fetch N p = Some (enc_of_prop Q) -> root p < a ->
  NativeKernelTrees.prop_fits Q -> NativeKernelLinearSystem.admitted Q ->
  builder_answer a env places (fun u => Leave (ret u)) k ->
  (refute = true -> places = []) ->
  (forall P : links -> list place -> Prop, P env places -> builder_boundary i first own a ret K M St P) \/
  exists events picks out d,
    let call := at_host i picks own out next F in
    host_walk first events call /\ client_at i call (picks,Running next F (State N d)) /\ a < d.
Proof.
  intros * leave next Ow Fit At Early Builder Links Empty Read Low Size Allowed Answer Last.
  destruct (proposition_issued i tau own h K k refute p a M cell n ds limits G St Q env places ret
    Ow Fit At Early Builder Links Empty Read Low Size Allowed Answer Last) as [Done|Next];[left|now right].
  intros P Keep. exact (boundary_projection k _ _ _ _ _ _ _ _ _ (Done k (or_introl eq_refl) P Keep)).
Qed.

(* Successful literal tests consume a fact without accessing a table.
   The same Builder, including its empty cache, is passed to the next fact. *)
Theorem facts_with_origin : forall i own ret K M a pc pl ps goal facts ds limits G St Fs P cell bound,
  let N := (a,cell)::M in let F := Automatic a::K in let env := in_builder pc pl ps goal facts a in
  let leave := fun u => Leave (ret u) in
  owed i -> fit (environment i) ->
  fetch M goal = Some (enc_of_prop P) -> root goal < a ->
  NativeKernelTrees.prop_fits P -> NativeKernelLinearSystem.admitted P ->
  every NativeKernelTrees.prop_fits Fs -> every NativeKernelLinearSystem.admitted Fs ->
  NativeKernelLinear.builder_at N a ds limits G fuel_bound St ->
  builder_links a N 1 0 0 0 2 0 3 0 ->
  fetch N (cache_field a) = Some (map_value T_values []) ->
  forall places j tau h k n,
    let cmd := builder_request a goal places k in let first := at_host i tau own h cmd F in
    List.length places <= bound -> j + List.length places = List.length Fs ->
    (forall l p Q, nth_error places l = Some p -> nth_error Fs (j+l) = Some Q ->
      root p < a /\ fetch M p = Some (enc_of_prop Q)) ->
    a < n -> builder_answer a env places leave k ->
    client_at i first (tau,Running cmd F (State N n)) ->
    forall entry, k = entry \/ error_source k ->
      issued_boundary entry i first own a ret K M St (remaining_facts a M bound).
Proof.
  intros i own ret K M a pc pl ps goal facts ds limits G St Fs P cell bound N F env leave Ow Fit Goal Earlier
    Fits Admit Sizes Valid Builder Links Empty places.
  induction places as [|p tail IH];intros j tau h k n cmd first Short Len Points Old Reply At entry0 Source.
  all: destruct (builder_choice M a goal Fs P _ j k Goal Earlier Fits Admit Sizes Valid Len Points)
    as (refute & q & Q & Eq & Read & Off & Size & Ok & Which).
  all: assert (Now : fetch ((a,cell)::M) q = Some (enc_of_prop Q))
    by (rewrite NativeCxxLogic.fetch_there by lia;exact Read).
  all: unfold first,cmd in At |- *;rewrite Eq in At |- *.
  all: destruct (proposition_issued i tau own h K k refute q a M cell n ds limits G St Q env _ ret
      Ow Fit At Old Builder Links Empty Now Off Size Ok Reply
      ltac:(destruct Which as [(Equal & _)|(rem & _ & Nope & _)];congruence))
    as [Done|(events & picks & held & d & Walk & Seen & Time)];[apply (Done entry0 Source);split;[exact Short|];
      exists pc,pl,ps,goal,facts,Fs,P,j;exact (conj eq_refl (conj Goal (conj Earlier (conj Fits
        (conj Admit (conj Sizes (conj Valid (conj Len Points))))))))|].
  - destruct (system_before_leave (actual i) M d a cell ds limits G fuel_bound St ret K Builder)
      as (v & cl & Move & Object).
    set (c := final_value a leave).
    set (entry := (picks,Running c F (State N d))).
    destruct (client_progress i entry [] (turn (actual i)) picks own held c F N d
      (fun z => Leave (ret (CReturn z))) F (State ((a,cl)::M) d) (system_ok v) []
      ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) Seen Move)
      as (steps & out & live & _ & _ & Pass & _ & AtEnd).
    left. exists (events ++ out),picks,live,((a,cl)::M),d,(system_ok v).
    split;[exact (walks_together _ _ _ Walk _ _ Pass)|exact (conj AtEnd (conj Time (conj I (ex_intro _ cl eq_refl))))].
  - destruct (fact_tail a M cell j p tail Fs Len Points) as (LaterPoints & Typed).
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
    destruct (reporting_turn (actual i) pc pl ps goal facts a tail leave F N d fields Obj Typed)
      as (cb & Text & Reply' & Reported).
    set (c := visit_facts arithmetic_kind env tail leave).
    set (entry := (picks,Running c F (State N d))).
    set (next := builder_request a goal tail cb).
    destruct (client_progress i entry [] (turn (actual i)) picks own held c F N d
      (fun _ => next) F (State N d) (Normal (RVal VUnit)) []
      ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) Seen Text)
      as (steps & out & live & _ & _ & Pass & _ & Here).
    exact (issued_prefix entry0 _ _ _ _ _ _ _ _ _ _ _ (walks_together _ _ _ Walk _ _ Pass)
      (IH (S j) picks live cb d ltac:(cbn [List.length] in Short;lia) ltac:(cbn [List.length] in Len;lia) LaterPoints Time Reply' Here entry0 (or_intror Reported))).
Qed.

Theorem facts_before_member : forall i own ret K M a pc pl ps goal facts ds limits G St Fs P cell bound,
  let N := (a,cell)::M in let F := Automatic a::K in let env := in_builder pc pl ps goal facts a in
  let leave := fun u => Leave (ret u) in
  owed i -> fit (environment i) ->
  fetch M goal = Some (enc_of_prop P) -> root goal < a ->
  NativeKernelTrees.prop_fits P -> NativeKernelLinearSystem.admitted P ->
  every NativeKernelTrees.prop_fits Fs -> every NativeKernelLinearSystem.admitted Fs ->
  NativeKernelLinear.builder_at N a ds limits G fuel_bound St ->
  builder_links a N 1 0 0 0 2 0 3 0 ->
  fetch N (cache_field a) = Some (map_value T_values []) ->
  forall places j tau h k n,
    let cmd := builder_request a goal places k in let first := at_host i tau own h cmd F in
    List.length places <= bound -> j + List.length places = List.length Fs ->
    (forall l p Q, nth_error places l = Some p -> nth_error Fs (j+l) = Some Q ->
      root p < a /\ fetch M p = Some (enc_of_prop Q)) ->
    a < n -> builder_answer a env places leave k ->
    client_at i first (tau,Running cmd F (State N n)) ->
    builder_boundary i first own a ret K M St (remaining_facts a M bound).
Proof.
  intros i own ret K M a pc pl ps goal facts ds limits G St Fs P cell bound N F env leave Ow Fit Goal Earlier
    Fits Admit Sizes Valid Builder Links Empty places j tau h k n cmd first Short Len Points Old Reply At.
  exact (boundary_projection k _ _ _ _ _ _ _ _ _
    (facts_with_origin i own ret K M a pc pl ps goal facts ds limits G St Fs P cell bound
      Ow Fit Goal Earlier Fits Admit Sizes Valid Builder Links Empty places j tau h k n
      Short Len Points Old Reply At k (or_introl eq_refl))).
Qed.
