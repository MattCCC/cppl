(* Replay either public guard with a permutation of its initializers.
   After the binding phase the same source, depth and store are used. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition ordered_bindings E pick (p : (positive -> list rv -> exec rv) -> signature) : exec rv :=
  fun d => match d with
  | 0 => diverge 0
  | S j => selected_bindings E pick (p (kernel_at E j)) (S j)
  end.

Lemma bindings_end : forall E i args p,
  (forall call, kernel_body E call i args = source_bindings E (p call)) ->
  forall s o, below (next s) (memory s) -> o <> Undefined ->
  ends (kernel E i args) s o -> forall pick, ends (ordered_bindings E pick p) s o.
Proof.
  intros E i args p Source s o Bound Defined [d Run] pick.
  exists (S d). intros [|j] Enough; [lia|].
  specialize (Run (S j) ltac:(lia)).
  change (kernel_body E (kernel_at E j) i args (S j) s = Some o) in Run.
  rewrite Source in Run. unfold source_bindings in Run.
  cbn [ordered_bindings]. unfold selected_bindings.
  rewrite parameter_order; [exact Run |exact Bound|congruence].
Qed.

Definition ordered_validation E pick a b c d :=
  ordered_bindings E pick (fun call => validation_parameters E call a b c d).

Definition ordered_evidence E pick a b c d e f :=
  ordered_bindings E pick (fun call => evidence_parameters E call a b c d e f).

Theorem validation_bindings : forall E a b c d s o,
  below (next s) (memory s) -> o <> Undefined ->
  ends (kernel E (check_function "validate_proposition" 0)
    [RLoc a; RLoc b; RLoc c; RLoc d; RVal (VInt (KI 32) 0)]) s o ->
  forall pick, ends (ordered_validation E pick a b c d) s o.
Proof.
  intros E a b c d. exact (bindings_end E _ _ (fun call => validation_parameters E call a b c d)
    (fun call => validation_source E call a b c d)).
Qed.

Theorem evidence_bindings : forall E a b c d e f s o,
  below (next s) (memory s) -> o <> Undefined ->
  ends (kernel E (check_function "check_under" 0)
    [RLoc a; RLoc b; RLoc c; RLoc d; RLoc e; RLoc f; RVal (VInt (KI 32) 0)]) s o ->
  forall pick, ends (ordered_evidence E pick a b c d e f) s o.
Proof.
  intros E a b c d e f. exact (bindings_end E _ _ (fun call => evidence_parameters E call a b c d e f)
    (fun call => evidence_source E call a b c d e f)).
Qed.
