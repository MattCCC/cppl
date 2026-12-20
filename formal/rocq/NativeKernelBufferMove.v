From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelBufferIndex NativeKernelProgram.
From CppL Require Import NativeKernelBufferSource NativeKernelFrameBufferGrowth.
From CppL Require Import NativeKernelBufferRetire NativeKernelBufferShrink.
From CppL Require Import NativeKernelBufferAppend NativeKernelCallerStackEffect.
Import ListNotations.
Local Open Scope Z_scope.

Theorem unique_taken : forall q x M M1,
  unique M -> taken (RMove q) x M M1 -> unique M1.
Proof.
  intros * U [_ A]. destruct (is_scalar x) eqn:S;[now subst M1|].
  unfold unique. rewrite (assign_roots _ _ _ _ _ A). exact U.
Qed.

Theorem moved_buffer : forall E t M a b xs cap q x M1,
  holds t (object_size E t) M a (Some b) xs cap ->
  taken (RMove q) x M M1 -> keeps (RMove q) a (Some b) ->
  holds t (object_size E t) M1 a (Some b) xs cap.
Proof.
  intros * H T K. destruct (taken_keeps _ _ _ _ _ _ T K) as [Obj Slots].
  exact (holds_moved _ _ _ _ _ _ _ _ H Obj Slots).
Qed.

Local Opaque frame_run.
Theorem move_push_lifetime : forall E t M n a b xs cap q x M1,
  holds t (object_size E t) M a (Some b) xs cap -> unique M -> below n M ->
  taken (RMove q) x M M1 -> settled kernel_layout t x -> keeps (RMove q) a (Some b) ->
  wp (frame_run E t (object_size E t) fb_push_move [RLoc (at_cell a);RMove q])
    (fun s r => r = RVal VUnit /\ (n <= next s)%nat /\ appended_array E t M1 a b xs cap x n s)
    (fun s e => (n <= next s)%nat /\ memory s = M /\ only_allocation e)
    (State M n).
Proof.
  intros * H U B Take Live Keeps.
  pose proof (moved_buffer E t M a b xs cap q x M1 H Take Keeps) as After.
  eapply wp_mono;[exact (frame_push_move_spec _ _ _ _ _ _ _ _ _ _ _ _ (element_width E t)
    H B Take Live Keeps)| |].
  - intros s r [V [Next Change]]. exact (conj V (conj Next
      (push_transition E t M1 n a b xs cap x s After (unique_taken q x _ _ U Take)
        (taken_below _ _ _ _ _ Take B) Live Change))).
  - intros s e X. exact X.
Qed.

Theorem alias_copy_lifetime : forall E t M n a b xs cap i x,
  holds t (object_size E t) M a (Some b) xs cap -> unique M -> below n M ->
  nth_error xs i = Some x -> copying x <> CopyMoved ->
  wp (frame_run E t (object_size E t) fb_push_copy [RLoc (at_cell a);RLoc (slot b i)])
    (fun s r => r = RVal VUnit /\ (n <= next s)%nat /\ appended_array E t M a b xs cap x n s)
    (fun s e => (n <= next s)%nat /\ memory s = M /\ throws (RLoc (slot b i)) x e)
    (State M n).
Proof.
  intros * H U B Item C.
  assert (I : (i < length xs)%nat) by (apply nth_error_Some;rewrite Item;discriminate).
  destruct (live_slot_read E t M a b xs cap 0 i H I) as (v & V & Fetch & Typed).
  rewrite read_at_slot, Item in V. injection V as <-.
  exact (copy_push_lifetime _ _ _ _ _ _ _ _ _ _ H U B Fetch C Typed).
Qed.
