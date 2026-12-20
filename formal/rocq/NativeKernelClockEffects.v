From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* A computation can consult the allocation clock, throw, advance it
   or fail to produce an outcome. Its behavior must not depend on the
   ambient heap, which is returned unchanged on either kind of exit. *)
Definition framed {A} (M : heap) (o : outcome nat A) : outcome state A :=
  match o with
  | Returned n x => Returned (State M n) x
  | Raised n e => Raised (State M n) e
  | Terminated => Terminated
  | Undefined => Undefined
  end.

Definition heap_blind {A} (m : exec A) :=
  forall d n, exists o, forall M, m d (State M n) = option_map (framed M) o.

Lemma blind_return : forall A (x : A), heap_blind (NativeCxxMachine.ret x).
Proof. intros A x d n. exists (Some (Returned n x)). reflexivity. Qed.

Lemma blind_raise : forall A e, heap_blind (@raise A e).
Proof. intros A e d n. exists (Some (Raised n e)). reflexivity. Qed.

Lemma blind_bad : forall A, heap_blind (@undefined A).
Proof. intros A d n. exists (Some Undefined). reflexivity. Qed.

Lemma blind_optional : forall A (v : option A), heap_blind (of_option v).
Proof. intros A [v|]; [apply blind_return|apply blind_bad]. Qed.

Lemma blind_acquire : forall E ds, heap_blind (acquire E ds).
Proof.
  intros E ds d n. unfold acquire. cbn [next memory].
  destruct (serve E n 0 ds) as [e|].
  - exists (Some (Raised (S n) e)). reflexivity.
  - exists (Some (Returned (S n) tt)). reflexivity.
Qed.

Lemma blind_chain : forall A B (m : exec A) (k : A -> exec B),
  heap_blind m -> (forall x, heap_blind (k x)) -> heap_blind (chain m k).
Proof.
  intros A B m k M K d n. destruct (M d n) as [[[j x|j e| |]|] Run].
  - destruct (K x d j) as [o Step]. exists o. intros mem. unfold chain.
    rewrite Run. apply Step.
  - exists (Some (Raised j e)). intros mem. unfold chain. now rewrite Run.
  - exists (Some Undefined). intros mem. unfold chain. now rewrite Run.
  - exists (Some Terminated). intros mem. unfold chain. now rewrite Run.
  - exists None. intros mem. unfold chain. now rewrite Run.
Qed.

Lemma blind_quiet : forall A (m : exec A), heap_blind m -> heap_blind (quiet m).
Proof.
  intros A m M d n. destruct (M d n) as [o Run].
  exists (match o with Some (Raised _ _) => Some Terminated | _ => o end).
  intros mem. unfold quiet. rewrite Run. now destruct o as [[| | |]|].
Qed.

Theorem blind_frame : forall A (m : exec A), heap_blind m ->
  forall d n M M', exists o,
    m d (State M n) = option_map (framed M) o /\
    m d (State M' n) = option_map (framed M') o.
Proof. intros * B d n M M'. destruct (B d n) as [o Step]. exists o. split; apply Step. Qed.
