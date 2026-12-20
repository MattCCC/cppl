From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelGroupedFunctions NativeKernelValueCut NativeKernelCrossDispatch NativeKernelValueScan NativeKernelEnabledCrossing NativeKernelAutomaticCrossing.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Parts.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.

Lemma parameters_pointwise : forall ps args env (k h : environment -> exec rv),
  (forall e d s, k e d s = h e d s) ->
  forall d s,
    bind_params N layout E sc ps args env k d s = bind_params N layout E sc ps args env h d s.
Proof.
  induction ps as [|p ps IH]; intros [|r args] env k h Same d s;
    cbn [bind_params]; try reflexivity; try apply Same.
  apply declare_pointwise. intros. now apply IH.
Qed.

(* Never discard extra arguments or parameters. If a proposed length
   exceeds either list, leave the mismatch for the final binder. *)
Definition common_prefix n (ps : list param) (args : list rv) :=
  Nat.min n (Nat.min (length ps) (length args)).

Lemma split_count : forall n ps args,
  let m := common_prefix n ps args in
  length (firstn m ps) = length (firstn m args).
Proof. intros. unfold m, common_prefix. rewrite !length_firstn. lia. Qed.

Theorem bind_prefix : forall n ps args env (k : environment -> exec rv) d s,
  let m := common_prefix n ps args in
  bind_params N layout E sc (firstn m ps) (firstn m args) env
    (fun e => bind_params N layout E sc (skipn m ps) (skipn m args) e k) d s =
    bind_params N layout E sc ps args env k d s.
Proof.
  intros. rewrite <- split_parameters by apply split_count.
  now rewrite !firstn_skipn.
Qed.

(* Every next group runs in the continuation of the previous one.
   Thus the guard observes the current heap, and a failure unwinds
   initialized objects in reverse order. *)
Fixpoint bind_groups (groups : list (nat * after_defaults)) (last : after_defaults)
    ps args env (k : environment -> exec rv) : exec rv :=
  match groups with
  | [] => dynamic_params N layout E last sc ps args env k
  | (n,select)::more =>
    let m := common_prefix n ps args in
    dynamic_params N layout E select sc (firstn m ps) (firstn m args) env
      (fun e => bind_groups more last (skipn m ps) (skipn m args) e k)
  end.

Theorem groups_exact : forall groups last ps args env k d s,
  bind_groups groups last ps args env k d s = bind_params N layout E sc ps args env k d s.
Proof.
  induction groups as [|[n select] more IH]; intros last ps args env k d s.
  - apply dynamic_exact.
  - cbn [bind_groups]. rewrite dynamic_exact.
    transitivity (bind_params N layout E sc (firstn (common_prefix n ps args) ps)
      (firstn (common_prefix n ps args) args) env
      (fun e => bind_params N layout E sc (skipn (common_prefix n ps args) ps)
        (skipn (common_prefix n ps args) args) e k) d s).
    + apply parameters_pointwise. intros. apply IH.
    + apply bind_prefix.
Qed.

Theorem regroup : forall groups last other final ps args env k d s,
  bind_groups groups last ps args env k d s = bind_groups other final ps args env k d s.
Proof. intros. now rewrite !groups_exact. Qed.
End Parts.
