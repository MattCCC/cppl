From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelGroupedFunctions NativeKernelValueCut NativeKernelCrossDispatch NativeKernelValueScan NativeKernelEnabledCrossing NativeKernelAutomaticCrossing NativeKernelParameterGroups.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition division := (list (nat * after_defaults) * after_defaults)%type.
Definition divide_parameters := scope -> list param -> list rv -> environment -> nat -> state -> division.

Definition divided N layout E (choose : divide_parameters) : binder_type :=
  fun sc ps args env k d s =>
    let '(groups,last) := choose sc ps args env d s in
    bind_groups N layout E sc groups last ps args env k d s.

Lemma divided_exact : forall N layout E choose sc ps args env k d s,
  divided N layout E choose sc ps args env k d s =
    bind_params N layout E sc ps args env k d s.
Proof. intros. unfold divided. destruct (choose sc ps args env d s). apply groups_exact. Qed.

(* Any function can use its own split policy. The recursive result
   is independent of every split, not merely of a fixed assignment
   made at the top level. *)
Definition division_policy :=
  nat -> nat -> positive -> func -> list rv -> state -> divide_parameters.

Definition divided_body E call (pick : division_policy) j i args : exec rv :=
  match kernel_function i with
  | None => undefined
  | Some f => fun d s => with_binder kernel_names kernel_global kernel_layout E kernel_tables
    call f args (divided kernel_names kernel_layout E (pick j d i f args s)) d s
  end.

Lemma divided_step : forall E pick j d call other,
  same_at d call other -> same_at d (divided_body E call pick j) (kernel_body E other).
Proof.
  intros * Same i args s.
  transitivity (kernel_body E call i args d s).
  - unfold divided_body,kernel_body. destruct (kernel_function i); [|reflexivity].
    apply binder_preserves. intros. apply divided_exact.
  - exact (body_congruence E _ _ _ Same i args s).
Qed.

Fixpoint divided_at (pick : division_policy) E depth i args : exec rv :=
  match depth with
  | O => diverge
  | S j => divided_body E (divided_at pick E j) pick j i args
  end.

Theorem divided_depth : forall pick E depth d,
  same_at d (divided_at pick E depth) (kernel_at E depth).
Proof.
  intros pick E depth. induction depth as [|j IH]; intros d i args s; [reflexivity|].
  exact (divided_step E pick j d _ _ (IH d) i args s).
Qed.

Definition divided_kernel pick E i args : exec rv := fun d => divided_at pick E d i args d.

Theorem divided_kernel_exact : forall pick E i args d s,
  divided_kernel pick E i args d s = kernel E i args d s.
Proof. intros. exact (divided_depth pick E d d i args s). Qed.

Theorem divided_reschedule : forall pick E i args d s o,
  divided_kernel pick E i args d s = Some o ->
  forall other j, d <= j -> divided_kernel other E i args j s = Some o.
Proof.
  intros * Run other j Le. rewrite divided_kernel_exact in *.
  eapply kernel_deeper; eassumption.
Qed.
