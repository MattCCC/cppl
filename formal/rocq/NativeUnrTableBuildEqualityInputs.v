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

From CppL Require Import NativeUnrTableRegistrationBound NativeUnrTableRegistrationInput
  NativeUnrTablePathConvertText.
From CppL Require Syntax.
Local Opaque NativeCxxInteger.convert.

From CppL Require Import NativeUnrTableBuildProposition.

Definition eq_values (refute : bool) := match (if refute then refute_tail else integer_tail) with
  | SSeq _ tail => tail | _ => SSkip end.
Definition eq_command refute a p n :=
  run_statement division_kind None (equality_env refute a p n) (eq_values refute)
    (fun _ => done CNext) equality_exit.
Definition eq_store M n q w s :=
  (S n,Cell 0 (type_value w s)) :: eq_memory M n q.
From CppL Require NativeKernelValues.
Lemma boolean_test : forall w s,
  same_value (type_value w s) (type_value 1 false) = Some ((w =? 1) && negb s).
Proof.
  intros w s. unfold type_value.
  destruct (NativeKernelValues.int_compares w (sign_number s) 1 (sign_number false)) as (b & -> & Eq).
  f_equal. apply eq_true_iff_eq. rewrite Eq, andb_true_iff, Nat.eqb_eq, negb_true_iff.
  destruct s; simpl; intuition discriminate.
Qed.

Definition operand_local (env : links) body name (ret : control -> command) result :=
  let '(init,tail) := match body with
  | SSeq (SDecl _ _ init) tail => (init,tail)
  | _ => (IEq (EId "" []),SSkip) end in
  let ty := declared_type kernel_names kernel_global kernel_tables division_scope
       (NativeUnrSource.declared env) RAny init in
  NativeUnrLibrary.into kernel_layout RAny result (fun v =>
    NativeUnrSource.with_object kernel_tables NativeUnrRun.kernel_marks None RAny v
      (fun a => run_statement division_kind None ((name,LObj ty a)::env) tail (fun _ => done CNext))
      ret).
Definition proposition_lhs refute a p n :=
  operand_local (equality_env refute a p n) (eq_values refute) "lhs" equality_exit.
Definition lhs_slot refute a p n f :=
  let env := equality_env refute a p n in
  let init := match eq_values refute with
  | SSeq (SDecl _ _ init) _ => init | _ => IEq EThis end in
  let ty := declared_type kernel_names kernel_global kernel_tables division_scope
       (NativeUnrSource.declared env) RAny init in
  ("lhs",LObj ty (at_cell f))::env.
Definition rhs_body refute := match eq_values refute with
  | SSeq _ (SSeq _ body) => body | _ => SSkip end.
Definition proposition_rhs refute a p n f :=
  operand_local (lhs_slot refute a p n f) (rhs_body refute) "rhs" (fun u => Leave (equality_exit u)).

Lemma go_values : forall E refute a p n M q w s K c,
  (Nat.eqb w 1 && negb s) = false ->
  passage E [] (Running (typed_equality refute a p n) K (State (eq_store M n q w s) c))
    (Running (eq_command refute a p n) K (State (eq_store M n q w s) c)).
Proof.
  intros * Bit.
  destruct refute; expose_source.
  all: eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  all: lazymatch goal with |- context[same_value _ ?v] => change v with (type_value 1 false) end.
  all: rewrite boolean_test, Bit.
  all: apply resting.
Qed.

Lemma first_operand : forall E refute a p n M q w s K c fields,
  let N := eq_store M n q w s in
  fetch N (at_cell a) = Some (VObj C_Builder fields) ->
  passage E [] (Running (eq_command refute a p n) K (State N c))
    (Running (Invoke 440 [RLoc (at_cell a); RLoc (NativeCxxValue.member q F_lhs); RLoc (at_cell (S n))]
      (proposition_lhs refute a p n)) K (State N (S c))).
Proof.
  intros * Obj.
  assert (EqObj : fetch N (at_cell n) = Some (VPtr (Some q))).
  { unfold N, eq_store. rewrite NativeCxxLogic.fetch_there by (cbn;lia).
    apply (NativeCxxLogic.fetch_here _ _ _ [] _). }
  destruct refute; expose_source;apply pass_order;intro digit;cbv beta;binary_arguments;expose_source.
  all: do 2 (eapply pass_load;[exact EqObj|reflexivity|reflexivity|expose_source]).
  all: eapply pass_peek;[exact Obj|reflexivity|expose_source];apply resting.
Qed.

From CppL Require Import NativeUnrTableBuildText NativeUnrTableSubtractText.

Lemma second_operand : forall E refute a p n N q K f fields lhs z,
  fetch N (at_cell a) = Some (VObj C_Builder fields) ->
  fetch N (at_cell n) = Some (VPtr (Some q)) -> n < f -> a < f ->
  passage E [] (Running (proposition_lhs refute a p n (successful lhs z)) K (State N f))
    (Running (Invoke 440 [RLoc (at_cell a); RLoc (NativeCxxValue.member q F_rhs); RLoc (at_cell (S n))]
      (proposition_rhs refute a p n f)) (Automatic f :: K) (State (held_sub f lhs z N) (S (S f)))).
Proof.
  intros * Obj Ptr Earlier Back.
  assert (EqObj : fetch (held_sub f lhs z N) (at_cell n) = Some (VPtr (Some q))).
  { unfold held_sub. rewrite NativeCxxLogic.fetch_there by (cbn;lia). exact Ptr. }
  assert (Builder : fetch (held_sub f lhs z N) (at_cell a) = Some (VObj C_Builder fields)).
  { unfold held_sub. rewrite NativeCxxLogic.fetch_there by (cbn;lia). exact Obj. }
  destruct refute; expose_source;apply pass_begin;expose_source.
  all: eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  all: apply pass_order;intro digit;cbv beta;binary_arguments;expose_source.
  all: do 2 (eapply pass_load;[exact EqObj|reflexivity|reflexivity|expose_source]).
  all: eapply pass_peek;[exact Builder|reflexivity|expose_source];apply resting.
Qed.
