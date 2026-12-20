From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The choice can depend on the caller's store and both fuel counters.
   All recursive calls receive the same policy, evaluated afresh. *)
Definition binding_policy := nat -> nat -> positive -> list rv -> state -> selection.

Definition rebound_body E call pick i args : exec rv :=
  match kernel_function i with
  | Some f => ordered_function kernel_names kernel_global kernel_layout E kernel_tables call pick f args
  | None => undefined
  end.

Lemma rebound_body_exact : forall E call pick i args d s,
  rebound_body E call pick i args d s = kernel_body E call i args d s.
Proof.
  intros. unfold rebound_body, kernel_body. destruct (kernel_function i);
    [apply ordered_function_exact|reflexivity].
Qed.

Definition same_at d (call other : positive -> list rv -> exec rv) :=
  forall i args s, call i args d s = other i args d s.

Lemma same_at_follows : forall d call other, same_at d call other ->
  forall i args, follows (fun _ => True) d d (call i args) (other i args).
Proof.
  intros d call other Same i args s. rewrite <- (Same i args s).
  destruct (call i args d s) as [[| | |]|]; auto.
Qed.

Lemma body_congruence : forall E d call other,
  same_at d call other -> same_at d (kernel_body E call) (kernel_body E other).
Proof.
  intros E d call other Same i args s.
  assert (Reverse : same_at d other call) by (intros j xs t; symmetry; apply Same).
  pose proof (kernel_body_follows E (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I)
    d d call other i args (le_n _) (same_at_follows _ _ _ Same) s) as Forward.
  pose proof (kernel_body_follows E (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I)
    d d other call i args (le_n _) (same_at_follows _ _ _ Reverse) s) as Back.
  destruct (kernel_body E call i args d s) as [[| | |]|];
    destruct (kernel_body E other i args d s) as [[| | |]|]; intuition congruence.
Qed.

Fixpoint rebound_at (pick : binding_policy) E depth i args : exec rv :=
  match depth with
  | O => diverge
  | S j => fun d s => rebound_body E (rebound_at pick E j) (pick j d i args s) i args d s
  end.

Theorem rebound_depth : forall pick E depth d,
  same_at d (rebound_at pick E depth) (kernel_at E depth).
Proof.
  intros pick E depth. induction depth as [|j IH]; intros d i args s; [reflexivity|].
  cbn [rebound_at kernel_at]. rewrite rebound_body_exact.
  exact (body_congruence E _ _ _ (IH d) i args s).
Qed.

Definition rebound_kernel pick E i args : exec rv :=
  fun d => rebound_at pick E d i args d.

Theorem rebound_exact : forall pick E i args d s,
  rebound_kernel pick E i args d s = kernel E i args d s.
Proof. intros. exact (rebound_depth pick E d d i args s). Qed.

Theorem rebound_ends : forall pick E i args s o,
  ends (rebound_kernel pick E i args) s o <-> ends (kernel E i args) s o.
Proof.
  intros. split; intros [d Run]; exists d; intros j Le; specialize (Run j Le).
  - now rewrite rebound_exact in Run.
  - now rewrite rebound_exact.
Qed.

Theorem rebound_deeper : forall pick other E i args s d j o, d <= j ->
  rebound_kernel pick E i args d s = Some o -> rebound_kernel other E i args j s = Some o.
Proof. intros * Le Run. rewrite rebound_exact in *. eapply kernel_deeper; eassumption. Qed.
