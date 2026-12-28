From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder KernelEntry NativeKernelCallSites NativeKernelLogic NativeKernelInterface NativeKernelIndexSyntax NativeKernelObjects NativeKernelEncoding
  NativeKernelBinaryParameterOrder NativeKernelSlotExchange NativeKernelIndexClient NativeKernelIndexOrderAgreement.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).

Definition index_path q := member (member q F_index) F_value.

Section Uses.
Variable E : platform.
Variable call : positive -> list rv -> exec rv.
Variable sc : scope.
Variable env : environment.

Definition index_expr := eval kernel_names kernel_global kernel_layout E kernel_tables call sc env.
Definition index_operand e :=
  operand_of kernel_names kernel_global kernel_tables sc env e (index_expr e).
Definition index_operands := roles_in (drops_self env) index_operand.

Lemma index_function : forall args,
  index_expr (ECall (EFunction index_id) args) =
  argument_units E kernel_layout
    (modes_for (param_kinds kernel_tables) index_id (filter (fun e => negb (drops_self env e)) args))
    (index_operands args) (call index_id).
Proof. intros. apply eval_function. Qed.

Theorem offset_operands : forall t p,
  assoc "amount" env = Some (BObj t p) ->
  index_operands offset_args =
    [index_operand (EMember (EArrow (EId "variable" []) "index") "value");
     index_operand (EId "amount" [])].
Proof. intros * Arg. cbn [index_operands roles_in drops_self offset_args]. now rewrite Arg. Qed.

Theorem binder_operands : forall x t p,
  assoc x env = Some (BObj t p) ->
  index_operands (binder_args x) = [index_operand (EId x []);index_operand (EInt 1 SufNone)].
Proof. intros * Arg. cbn [index_operands roles_in drops_self binder_args]. now rewrite Arg. Qed.

Lemma operator_pointer : forall p q d s,
  fetch (memory s) p = Some (VPtr (Some q)) ->
  arrow call (arrows kernel_tables) (RLoc p) d s = Some (Returned s (RLoc q)).
Proof.
  intros * Hit. pose proof (loaded_at (VPtr (Some q)) s p d eq_refl Hit) as Load.
  unfold arrow,pointee,chain. cbn [read]. now rewrite !Load.
Qed.

Lemma index_read : forall t p q d s,
  assoc "variable" env = Some (BObj t p) ->
  fetch (memory s) p = Some (VPtr (Some q)) ->
  index_expr (EMember (EArrow (EId "variable" []) "index") "value") d s =
    Some (Returned s (RLoc (index_path q))).
Proof.
  intros * Var Hit. unfold index_expr. rewrite eval_member,eval_arrow.
  rewrite (object_local kernel_names kernel_global kernel_layout E kernel_tables call sc "variable" env t p eq_refl Var).
  unfold chain. cbn [NativeCxxMachine.ret]. rewrite (operator_pointer _ _ _ _ Hit).
  reflexivity.
Qed.

Lemma literal_one : forall d s,
  act (index_operand (EInt 1 SufNone)) d s = Some (Returned s (RVal (VInt (KI 32) 1))).
Proof. reflexivity. Qed.
End Uses.
