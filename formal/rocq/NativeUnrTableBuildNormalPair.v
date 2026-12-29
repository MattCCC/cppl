From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableLogic NativeUnrTableSearch
  NativeUnrTablePicks NativeUnrTablePickedHost NativeUnrTableRangeSteps NativeUnrTableBuilder NativeUnrTableBirth
  NativeUnrTableArguments NativeUnrTableClientPath NativeUnrTableRegistrationConstrain
  NativeUnrTablePathStep NativeUnrTableBuildPrefix.
From CppL Require NativeUnrSource NativeUnrRun NativeUnrMarks NativeUnrBufferEndpoint NativeUnrBufferHost
  NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees Linear.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.

From CppL Require Import NativeUnrTableBuildProposition NativeUnrTableBuildEqualityInputs
  NativeUnrTableBuildValue NativeUnrTableBuildLinks NativeUnrTableBuildOperand NativeUnrTableBuildRunFinish
  NativeUnrTableBuildEmpty NativeUnrTableBuildText NativeUnrTableSubtractText NativeUnrTableValueLookup
  NativeUnrTableRegistrationNext NativeUnrTablePathRanges NativeUnrTablePathCoverage NativeUnrTablePathRepeat
  NativeUnrTableBuildPrefixFlow NativeUnrTableRegistrationInput.
From CppL Require NativeUnrTableStack NativeKernelLinearMembers Syntax.
Local Abbreviation charged := NativeUnrTableStack.charged.
From CppL Require Import NativeUnrTableBuildFactOperands NativeUnrTableBuildFactReturn
  NativeUnrTableBuildEntry NativeUnrTableBuildRemainder NativeUnrTablePathConvertText NativeUnrTableRegistrationBound.

Definition boolean_code (refute : bool) :=
  match (if refute then refute_tail else integer_tail) with
  | SSeq (SIf _ _ _ (SBlock code) _) _ => code | _ => SSkip end.
Definition boolean_exit refute a p n c :=
  then_ (done c) (done CNext)
    (fun u => then_ (done u)
      (run_statement division_kind None (equality_env refute a p n) (eq_values refute) (fun _ => done CNext))
      NativeUnrTableBuildProposition.equality_exit).
Definition boolean_lhs refute a p n :=
  operand_local (equality_env refute a p n) (boolean_code refute) "lhs" (boolean_exit refute a p n).
Definition boolean_rhs refute a p n f :=
  let env := equality_env refute a p n in
  let '(init,body) := match boolean_code refute with
  | SSeq (SDecl _ _ i) (SSeq _ b) => (i,b)
  | _ => (IEq EThis,SSkip) end in
  let ty := declared_type kernel_names kernel_global kernel_tables division_scope
       (NativeUnrSource.declared env) RAny init in
  operand_local (("lhs",LObj ty (at_cell f))::env) body "rhs" (fun u => Leave (boolean_exit refute a p n u)).
Definition normalized rs := VExp (RClass C_Term) (RClass C_CoreError) true (enc_of_term rs).
Definition normal_slot (f : nat) rs M := (f,Cell 0 (normalized rs))::M.

Lemma boolean_first : forall E refute a p n M q K c fields,
  let N := eq_store M n q 1 false in
  fetch N (at_cell a) = Some (VObj C_Builder fields) ->
  passage E [] (Running (typed_equality refute a p n) K (State N c))
    (Running (Invoke 438 [RLoc (at_cell a); RLoc (NativeCxxValue.member q F_lhs)]
       (boolean_lhs refute a p n)) K (State N c)).
Proof.
  intros * Obj.
  assert (EqObj : fetch N (at_cell n) = Some (VPtr (Some q))).
  { unfold N, eq_store. rewrite NativeCxxLogic.fetch_there by (cbn;lia).
    apply (NativeCxxLogic.fetch_here _ _ _ [] _). }
  destruct refute;expose_source.
  all: eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  all: do 2 (eapply pass_load;[exact EqObj|reflexivity|reflexivity|expose_source]).
  all: eapply pass_peek;[exact Obj|reflexivity|expose_source];apply resting.
Qed.
Lemma boolean_second : forall E refute a p n M q K f lhs fields,
  let N := eq_store M n q 1 false in let L := normal_slot f lhs N in
  fetch N (at_cell a) = Some (VObj C_Builder fields) -> a < f -> n < f ->
  passage E [] (Running (boolean_lhs refute a p n (RVal (normalized lhs))) K (State N f))
    (Running (Invoke 438 [RLoc (at_cell a); RLoc (NativeCxxValue.member q F_rhs)]
      (boolean_rhs refute a p n f)) (Automatic f :: K) (State L (S f))).
Proof.
  intros * Obj Earlier Later.
  assert (EqObj : fetch L (at_cell n) = Some (VPtr (Some q))).
  { unfold L,normal_slot,N,eq_store. rewrite !NativeCxxLogic.fetch_there by (cbn;lia).
    apply (NativeCxxLogic.fetch_here _ _ _ [] _). }
  assert (Builder : fetch L (at_cell a) = Some (VObj C_Builder fields)).
  { unfold L,normal_slot. rewrite NativeCxxLogic.fetch_there by (cbn;lia). exact Obj. }
  destruct refute;expose_source;apply pass_begin;expose_source.
  all: eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  all: do 2 (eapply pass_load;[exact EqObj|reflexivity|reflexivity|expose_source]).
  all: eapply pass_peek;[exact Builder|reflexivity|expose_source];apply resting.
Qed.

From CppL Require Import NativeUnrTableClientCalls NativeUnrTableRegistrationHost NativeUnrTablePathReturn NativeUnrTablePathGuard.
From CppL Require NativeKernelLinearTranslation NativeKernelCheckRefinement NativeUnrBufferStack.
Local Abbreviation actual_plan i := (turn (actual i)).

Lemma normal_operand : forall i origin first pre sigma own h k K M c a term ds limits G r St x,
  let cmd := Invoke 438 [RLoc (at_cell a);RLoc term] k in
  let site := (sigma,Running cmd K (State M c)) in
  let pi := table_reply i (actual_plan i) in
  owed i -> fit (environment i) -> followed first pre (at_host i sigma own h cmd K) ->
  through_call i origin pi pre site -> client_at i (at_host i sigma own h cmd K) site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M term = Some (enc_of_term x) -> NativeKernelTrees.term_fits x ->
  exists history tau held f result,
    let target := (tau,ends k K (State M f) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    followed first history final /\ through_call i origin pi history target /\ client_at i final target /\
    c <= f /\ match result with
    | Normal v => normal_reply ds limits x v
    | Thrown e => NativeCxxLogic.only_allocation e
    end.
Proof.
  intros * Ow Ready Prefix Before At Model Read Fit.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Obj].
  pose proof (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Model) as Same.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Earlier.
  set (E := replying (environment i) pi).
  pose proof (NativeKernelLinearTranslation.normal_at ds limits G M c a r St (RLoc term) x
    (NativeUnrRun.choosing_as E) NativeKernelCheckRefinement.normalizer Low Earlier Model Read Fit) as Method.
  destruct Method as ([[N f] v|[N f] e| |] & (depth & Stop) & Post); try contradiction.
  all: destruct Post as (Eq & Later & Good); change (N = M) in Eq; subst N.
  all: first [set (result := @Normal rv v) | set (result := @Thrown rv e)].
  all: pose proof (evaluated_report E 438 [RLoc (at_cell a);RLoc term] depth (State M c)
       (State M f) result (Stop depth (le_n depth))) as Report.
  all: destruct (project_local i pi sigma own h 438 _ k K M c _ a _ _ M f _
       At Obj Same Later (conj eq_refl eq_refl) (normal_entry a term) Report)
      as (es & tau & cl & _ & Run & Back & Moves).
  all: exists (pre ++ es),tau,(replaced a cl f h),f,result.
  all: split;[eapply follow_part;[exact Prefix|exact (physical_client _ _ _ (Moves Ow Ready eq_refl))|reflexivity]|].
  all: split;[|exact (conj Back (conj Later Good))].
  all: apply keep_course;[eapply course_app;[exact (proj1 Before)|exact (proj1 Run)]|intros [Lost|Lost];discriminate Lost].
Qed.

Definition normal_cont refute a p n loc :=
  match loc with
  | None => boolean_lhs refute a p n
  | Some f => boolean_rhs refute a p n f
  end.
Definition normal_locals loc M :=
  match loc with None => M | Some (f,t) => normal_slot f t M end.
Definition normal_frames loc F :=
  match loc with None => F | Some f => Automatic f :: F end.
Lemma reject_normal : forall refute E a p n M q K f err (loc : option (nat * Syntax.term)),
  let where_ := option_map fst loc in
  core_error err ->
  passage E (rejection_cost f err)
    (Running (normal_cont refute a p n where_ (RVal (VExp (RClass C_Term) (RClass C_CoreError) false err)))
      (normal_frames where_ (equality_frame n K))
      (State (normal_locals loc (eq_store M n q 1 false)) f))
    (ends Return K (State M (rejection_clock f err)) (rejected_type E f err)).
Proof.
  intros [] E a p n M q K f err [[d t]|];cbn [normal_cont normal_frames normal_locals option_map];revert err.
  1,3: reject_operand "rhs" 4.
  all: reject_operand "lhs" 3.
Qed.
