From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder KernelEntry NativeKernelCallSites NativeKernelLogic NativeKernelInterface NativeKernelIndexSyntax NativeKernelObjects NativeKernelEncoding
  NativeKernelBinaryParameterOrder NativeKernelSlotExchange NativeKernelIndexClient NativeKernelIndexOrderAgreement NativeKernelIndexOperands
  NativeKernelValues NativeKernelSizes NativeKernelBoxes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).

Definition produces_two (us : list operand) s a b :=
  exists x y, us = [x;y] /\
    (forall d, act x d s = Some (Returned s a)) /\
    (forall d, act y d s = Some (Returned s b)).

Theorem arrange_two : forall us s a b, produces_two us s a b ->
  forall order run, arranged rv us order run ->
  forall k d, run k d s = k [a;b] d s.
Proof.
  intros * [x [y [-> [A B]]]] order run Plan k d.
  assert (Observe : Forall (inspection d s) [x;y]).
  { constructor; [left; eauto|]. constructor; [left; eauto|constructor]. }
  rewrite (inspect_order _ _ _ _ Plan _ _ Observe).
  cbn [in_turn]. unfold chain. rewrite A. now rewrite B.
Qed.

Definition offset_ready env M p q u i n :=
  (exists t, assoc "variable" env = Some (BObj t p)) /\
  (exists t, assoc "amount" env = Some (BObj t u)) /\
  fetch M p = Some (VPtr (Some q)) /\ fetch M (index_path q) = Some (V_index i) /\
  fetch M u = Some (V_index n) /\ fits_index i /\ fits_index n.

Definition binder_ready env M x p i :=
  String.eqb x "std::is_same_v" = false /\
  (exists t, assoc x env = Some (BObj t p)) /\
  fetch M p = Some (V_index i) /\ fits_index i.

Section Uses.
Variable E : platform.
Variable call : positive -> list rv -> exec rv.
Variable sc : scope.
Variable env : environment.

Lemma offset_values : forall M p q u i n, offset_ready env M p q u i n ->
  forall m, produces_two (index_operands E call sc env offset_args) (State M m)
    (RLoc (index_path q)) (RLoc u).
Proof.
  intros * [[t Named] [[r Amount] [Load _]]] m.
  rewrite (offset_operands E call sc env r u Amount).
  eexists; eexists. split; [reflexivity|]. split.
  - intro d. exact (index_read E call sc env t p q d (State M m) Named Load).
  - intro d. cbn [index_operand operand_of act]. unfold index_expr.
    rewrite (object_local _ _ _ _ _ _ _ "amount" env r u eq_refl Amount). reflexivity.
Qed.

Lemma binder_values : forall M x p i, binder_ready env M x p i ->
  forall m, produces_two (index_operands E call sc env (binder_args x)) (State M m)
    (RLoc p) (RVal (VInt (KI 32) 1)).
Proof.
  intros * [Plain [[t Named] _]] m. rewrite (binder_operands E call sc env x t p Named).
  eexists; eexists. split; [reflexivity|]. split.
  - intro d. cbn [index_operand operand_of act]. unfold index_expr.
    rewrite (object_local _ _ _ _ _ _ _ x env t p Plain Named). reflexivity.
  - intro d. reflexivity.
Qed.
End Uses.

Lemma offset_arguments : forall env M p q u i n, offset_ready env M p q u i n ->
  index_arguments M (RLoc (index_path q)) (RLoc u) i n.
Proof.
  intros * [_ [_ [_ [A [B Bounds]]]]]. split; [exact A|].
  split; [exists (KU 32); split; [now left|exact B]|exact Bounds].
Qed.

Lemma binder_arguments : forall env M x p i, binder_ready env M x p i ->
  index_arguments M (RLoc p) (RVal (VInt (KI 32) 1)) i 1.
Proof.
  intros * [_ [_ [A Bound]]]. split; [exact A|]. split.
  - exists (KI 32). split; [now right|reflexivity].
  - split; [exact Bound|unfold fits_index; lia].
Qed.
