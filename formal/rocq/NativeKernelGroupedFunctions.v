From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Functions.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.

Lemma binder_preserves : forall (bind : binder_type),
  (forall sc ps rs env k d s, bind sc ps rs env k d s = bind_params N layout E sc ps rs env k d s) ->
  forall f args d s,
    with_binder N global layout E T call f args bind d s = run_function N global layout E T call f args d s.
Proof.
  intros bind Exact f args d s. rewrite <- original_binder.
  unfold with_binder.
  destruct (fn_body f) as [body|], (kind_of N (scope_of f) (fn_return f)) as [kind|];
    try reflexivity.
  enough (Same : forall m n : exec rv,
    (forall d s, m d s = n d s) ->
    (if fn_noexcept f then quiet m else m) d s =
    (if fn_noexcept f then quiet n else n) d s).
  - apply Same. intros d' s'.
    destruct (String.eqb (fn_class f) "" || fn_static f) eqn:Class.
    + apply complete_pointwise. intros. apply Exact.
    + destruct (String.eqb (fn_name f) (String.append (fn_class f) "::constructor")).
      * destruct (intern N (fn_class f)); [|reflexivity].
        apply complete_pointwise. intros rs j t. unfold with_cell.
        now rewrite Exact.
      * destruct args as [|[v|p|p] args]; cbn [located]; try reflexivity;
          try (apply receiver_pointwise; intros);
          apply complete_pointwise; intros; apply Exact.
  - intros m n Eq. destruct (fn_noexcept f); [unfold quiet; now rewrite Eq|apply Eq].
Qed.

Definition segmented_function choose f args :=
  with_binder N global layout E T call f args (grouped_params N layout E choose).

Theorem segmented_function_exact : forall choose f args d s,
  segmented_function choose f args d s = run_function N global layout E T call f args d s.
Proof. intros. apply binder_preserves. intros. apply grouped_params_exact. Qed.
End Functions.
