From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeKernelGroupedFunctions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Select fresh orders at every dispatch and each group, including calls
   made during evaluation of defaults and construction. *)
Definition dispatch_policy := nat -> nat -> positive -> list rv -> state -> segment_policy.

Definition grouped_body E call pick i args : exec rv :=
  match kernel_function i with
  | Some f => segmented_function kernel_names kernel_global kernel_layout E kernel_tables call pick f args
  | None => undefined
  end.

Lemma grouped_body_exact : forall E call pick i args d s,
  grouped_body E call pick i args d s = kernel_body E call i args d s.
Proof.
  intros. unfold grouped_body, kernel_body. destruct (kernel_function i);
    [apply segmented_function_exact|reflexivity].
Qed.

Fixpoint grouped_at (pick : dispatch_policy) E depth i args : exec rv :=
  match depth with
  | O => diverge
  | S j => fun d s => grouped_body E (grouped_at pick E j) (pick j d i args s) i args d s
  end.

Theorem grouped_depth : forall pick E depth d,
  same_at d (grouped_at pick E depth) (kernel_at E depth).
Proof.
  intros pick E depth. induction depth as [|j IH]; intros d i args s; [reflexivity|].
  cbn [grouped_at kernel_at]. rewrite grouped_body_exact.
  exact (body_congruence E _ _ _ (IH d) i args s).
Qed.

Definition grouped_kernel pick E i args : exec rv :=
  fun d => grouped_at pick E d i args d.

Theorem grouped_exact : forall pick E i args d s,
  grouped_kernel pick E i args d s = kernel E i args d s.
Proof. intros. exact (grouped_depth pick E d d i args s). Qed.

Theorem grouped_ends : forall pick E i args s o,
  ends (grouped_kernel pick E i args) s o <-> ends (kernel E i args) s o.
Proof.
  intros. split; intros [d Run]; exists d; intros j Le; specialize (Run j Le).
  - now rewrite grouped_exact in Run.
  - now rewrite grouped_exact.
Qed.

Theorem grouped_reschedule : forall pick other E i args s d j o, d <= j ->
  grouped_kernel pick E i args d s = Some o -> grouped_kernel other E i args j s = Some o.
Proof. intros * Le Run. rewrite grouped_exact in *. eapply kernel_deeper; eassumption. Qed.
