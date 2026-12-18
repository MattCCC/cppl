From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelGuardBindingOrder
  NativeCxxParser NativeCxxEquations NativeCxxSimpleCalls NativeKernelEntryOrder KernelEntry NativeKernelInterleavedGuards.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* At depth d the argument expressions belong to the caller. The
   continuation inside the called guard uses the smaller call depth. *)
Definition evaluate_validation E pick types ctx l p k lim : exec rv :=
  fun d => match d with
  | 0 => diverge 0
  | S j => initialize_guard E pick (validation_parameters E (kernel_at E j) ctx l p lim)
       (guard_arguments E (kernel_at E (S j)) (validation_names types ctx l p k lim) 0) (S j)
  end.

Definition evaluate_evidence E pick types ctx l h p k lim : exec rv :=
  fun d => match d with
  | 0 => diverge 0
  | S j => initialize_guard E pick (evidence_parameters E (kernel_at E j) ctx l h p k lim)
       (guard_arguments E (kernel_at E (S j)) (evidence_names types ctx l h p k lim) 1) (S j)
  end.

Lemma validation_combined : forall E pick types ctx l p k lim d s,
  evaluate_validation E pick types ctx l p k lim d s =
    ordered_validation E pick ctx l p lim d s.
Proof. intros. destruct d; reflexivity. Qed.

Lemma evidence_combined : forall E pick types ctx l h p k lim d s,
  evaluate_evidence E pick types ctx l h p k lim d s =
    ordered_evidence E pick ctx l h p k lim d s.
Proof. intros. destruct d; reflexivity. Qed.

Theorem interleaved_validation : forall E a b c d s o,
  below (next s) (memory s) -> o <> Undefined ->
  ends (kernel E (check_function "validate_proposition" 0)
    [RLoc a; RLoc b; RLoc c; RLoc d; RVal (VInt (KI 32) 0)]) s o ->
  forall pick types k, ends (evaluate_validation E pick types a b c k d) s o.
Proof.
  intros E a b c d s o Bound Defined Run pick types k.
  destruct (validation_bindings E a b c d s o Bound Defined Run pick) as [j End].
  exists j. intros depth Enough. rewrite validation_combined. auto.
Qed.

Theorem interleaved_evidence : forall E a b c d e f s o,
  below (next s) (memory s) -> o <> Undefined ->
  ends (kernel E (check_function "check_under" 0)
    [RLoc a; RLoc b; RLoc c; RLoc d; RLoc e; RLoc f; RVal (VInt (KI 32) 0)]) s o ->
  forall pick types, ends (evaluate_evidence E pick types a b c d e f) s o.
Proof.
  intros E a b c d e f s o Bound Defined Run pick types.
  destruct (evidence_bindings E a b c d e f s o Bound Defined Run pick) as [j End].
  exists j. intros depth Enough. rewrite evidence_combined. auto.
Qed.
