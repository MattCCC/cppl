From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelGroupedFunctions NativeKernelValueCut.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The caller can choose per function invocation, the interpreter can
   choose again after evaluation of the default arguments. *)
Record binding_request := BindingRequest {
  value_index : nat;
  place_value : cut_choice;
  within_groups : segment_policy
}.

Definition after_defaults :=
  scope -> list param -> list rv -> environment -> nat -> state -> binding_request.

Definition dynamic_params N layout E (select : after_defaults) : binder_type :=
  fun sc ps args env k d s =>
    let q := select sc ps args env d s in
    cut_params N layout E sc (place_value q) (within_groups q) (value_index q) ps args env k d s.

Lemma dynamic_exact : forall N layout E select sc ps args env k d s,
  dynamic_params N layout E select sc ps args env k d s =
    bind_params N layout E sc ps args env k d s.
Proof. intros. apply cut_params_exact. Qed.

Definition dynamic_function N global layout E T call select f args :=
  with_binder N global layout E T call f args (dynamic_params N layout E select).

Theorem dynamic_function_exact : forall N global layout E T call select f args d s,
  dynamic_function N global layout E T call select f args d s =
    run_function N global layout E T call f args d s.
Proof. intros. apply binder_preserves. intros. apply dynamic_exact. Qed.

Definition cross_policy := nat -> nat -> positive -> list rv -> state -> after_defaults.

Definition crossed_body E call pick i args : exec rv :=
  match kernel_function i with
  | Some f => dynamic_function kernel_names kernel_global kernel_layout E kernel_tables call pick f args
  | None => undefined
  end.

Lemma crossed_body_exact : forall E call pick i args d s,
  crossed_body E call pick i args d s = kernel_body E call i args d s.
Proof.
  intros. unfold crossed_body, kernel_body. destruct (kernel_function i);
    [apply dynamic_function_exact|reflexivity].
Qed.

Fixpoint crossed_at (pick : cross_policy) E depth i args : exec rv :=
  match depth with
  | O => diverge
  | S j => fun d s => crossed_body E (crossed_at pick E j) (pick j d i args s) i args d s
  end.

Theorem crossed_depth : forall pick E depth d,
  same_at d (crossed_at pick E depth) (kernel_at E depth).
Proof.
  intros pick E depth. induction depth as [|j IH]; intros d i args s; [reflexivity|].
  cbn [crossed_at kernel_at]. rewrite crossed_body_exact.
  exact (body_congruence E _ _ _ (IH d) i args s).
Qed.

Definition crossed_kernel pick E i args : exec rv :=
  fun d => crossed_at pick E d i args d.

Theorem crossed_exact : forall pick E i args d s,
  crossed_kernel pick E i args d s = kernel E i args d s.
Proof. intros. exact (crossed_depth pick E d d i args s). Qed.

Theorem crossed_ends : forall pick E i args s o,
  ends (crossed_kernel pick E i args) s o <-> ends (kernel E i args) s o.
Proof.
  intros. split; intros [d Run]; exists d; intros j Le; specialize (Run j Le).
  - now rewrite crossed_exact in Run.
  - now rewrite crossed_exact.
Qed.

Theorem crossed_reschedule : forall pick other E i args s d j o, d <= j ->
  crossed_kernel pick E i args d s = Some o -> crossed_kernel other E i args j s = Some o.
Proof. intros * Le Run. rewrite crossed_exact in *. eapply kernel_deeper; eassumption. Qed.
