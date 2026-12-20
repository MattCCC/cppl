From Stdlib Require Import Permutation List ZArith Bool Lia.
From CppL Require Import Syntax NativeExecution NativeCxxPlatform NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideFrame.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferSource NativeKernelProgram.
From CppL Require Import NativeKernelBufferRange NativeKernelBufferHeader.
From CppL Require Import NativeKernelBufferResident.
From CppL Require Import NativeKernelBufferAccess NativeKernelFrameBufferShared.
From CppL Require Import NativeKernelBufferMapped.
From CppL Require Import NativeKernelBufferLedger NativeKernelFrameBufferContext NativeKernelObjects NativeKernelEncoding NativeKernelChecker.
From CppL Require Import NativeKernelTrees NativeKernelInterface NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend.
From CppL Require Import NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence.
From CppL Require Import NativeKernelFrameBufferCopy NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers.
From CppL Require Import NativeKernelFrameBufferDescent.
From CppL Require Import NativeKernelBufferStacks NativeKernelFrameBufferReturn NativeKernelBufferStackAccess NativeKernelBufferProjection.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition same_backing M N :=
  array_number N 0 = array_number M 0 /\ array_number N 2 = array_number M 2.

Theorem backing_chain : forall M N O, same_backing M N -> same_backing N O ->
  same_backing M O.
Proof.
  intros * [L R] [P Q]. exact (conj (eq_trans P L) (eq_trans Q R)).
Qed.

Theorem stored_backing : forall t w M a d xs cap ys,
  holds t w M a d xs cap ->
  array_number (stored t M a d ys cap) a = array_number M a.
Proof.
  intros * H. rewrite (array_number_exact _ _ _ _ _ _ _ H).
  destruct (holds_object _ _ _ _ _ _ _ H) as [g Obj].
  pose proof (holds_storage _ _ _ _ _ _ _ H) as Storage.
  unfold array_number, stored. destruct d as [b|].
  - destruct Storage as [Ne _]. rewrite lookup_put_other by auto.
    rewrite (lookup_put_same _ _ _ _ _ Obj). reflexivity.
  - rewrite (lookup_put_same _ _ _ _ _ Obj). reflexivity.
Qed.

Theorem stored_other_header : forall t w M a d xs cap ys j k width f zs room,
  holds t w M a d xs cap -> holds k width M j f zs room -> j <> a ->
  lookup j (stored t M a d ys cap) = lookup j M.
Proof.
  intros * H Other Diff. unfold stored. destruct d as [b|];[|apply lookup_put_other;exact Diff].
  destruct (holds_object _ _ _ _ _ _ _ Other) as [g Header].
  destruct (holds_storage _ _ _ _ _ _ _ H) as [_ [i Payload]].
  assert (NotData : j <> b).
  { intros ->. rewrite Header in Payload. discriminate Payload. }
  rewrite !lookup_put_other by assumption. reflexivity.
Qed.

Theorem local_rewrite : forall E M n t pl pa G H cl ca d ys,
  stacks_at E (State M n) t pl pa G H cl ca ->
  holds binders (object_size E binders) M 0 d (types_of G) cl ->
  same_backing M (stored binders M 0 d ys cl).
Proof.
  intros * Both Locals. split;[exact (stored_backing _ _ _ _ _ _ _ _ Locals)|].
  destruct (proj1 Both 2 (Buffer pa hypotheses (assumptions_of H) ca) eq_refl) as [_ [[f Other] _]].
  change (holds hypotheses (object_size E hypotheses) M 2 f (assumptions_of H) ca) in Other.
  unfold array_number. rewrite (stored_other_header _ _ _ _ _ _ _ ys _ _ _ _ _ _ Locals Other
    ltac:(discriminate)). reflexivity.
Qed.
