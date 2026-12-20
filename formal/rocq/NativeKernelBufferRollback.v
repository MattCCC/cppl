From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferRange NativeKernelNodeSearch NativeKernelNodePacking.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferShrink.
From CppL Require Import NativeKernelBufferGrant NativeKernelFrameBufferAppend NativeKernelFrameBufferGrowth.
From CppL Require Import NativeKernelBufferSlotsPolicy NativeKernelBufferSource NativeKernelBufferRetire NativeKernelBufferAppend NativeKernelBufferMove NativeKernelProgram.
From CppL Require Import NativeKernelBufferReserveRun.
From CppL Require Import NativeKernelBufferPushRun.
From CppL Require Import NativeKernelBufferShortage.
Import ListNotations.
Local Open Scope Z_scope.

Local Opaque frame_run.
Theorem copy_shortage_error : forall E t M n a data xs q x bs,
  holds t (object_size E t) M a data xs (length xs) -> below n M ->
  fetch M q = Some x -> copying x <> CopyMoved -> settled kernel_layout t x ->
  pick_array E t (S (length xs)) bs = None ->
  wp (frame_run (slots_policy E t (length xs) (S (length xs)) bs)
      t (object_size E t) fb_push_copy [RLoc (at_cell a);RLoc q])
    (fun _ _ => False)
    (fun s e => memory s = M /\ e = storage_error E t (S (length xs))) (State M n).
Proof.
  intros * H B Fetch Copy Live No.
  eapply wp_mono;[exact (frame_push_copy_indexed _ _ _ _ _ _ _ _ _ _ _ (element_width E t)
    H B Fetch Copy Live)| |].
  - intros s v [Window _].
    pose proof (shortage_append _ _ _ _ _ _ _ _ _ _ (Nat.lt_succ_diag_r _) No Window) as Eq.
    discriminate Eq.
  - intros s e (Window & _ & Same & X).
    pose proof (shortage_append _ _ _ _ _ _ _ _ _ _ (Nat.lt_succ_diag_r _) No Window) as Eq.
    injection Eq as Eq. exact (conj Same Eq).
Qed.

Theorem move_shortage_error : forall E t M n a data xs q x M1 bs,
  holds t (object_size E t) M a data xs (length xs) -> below n M ->
  taken (RMove q) x M M1 -> settled kernel_layout t x -> keeps (RMove q) a data ->
  pick_array E t (S (length xs)) bs = None ->
  wp (frame_run (slots_policy E t (length xs) (S (length xs)) bs)
      t (object_size E t) fb_push_move [RLoc (at_cell a);RMove q])
    (fun _ _ => False)
    (fun s e => memory s = M /\ e = storage_error E t (S (length xs))) (State M n).
Proof.
  intros * H B Take Live Keeps No.
  eapply wp_mono;[exact (frame_push_move_indexed _ _ _ _ _ _ _ _ _ _ _ _ (element_width E t)
    H B Take Live Keeps)| |].
  - intros s v [Window _].
    pose proof (shortage_append _ _ _ _ _ _ _ _ _ _ (Nat.lt_succ_diag_r _) No Window) as Eq.
    discriminate Eq.
  - intros s e (Window & _ & Same & X).
    pose proof (shortage_append _ _ _ _ _ _ _ _ _ _ (Nat.lt_succ_diag_r _) No Window) as Eq.
    injection Eq as Eq. exact (conj Same Eq).
Qed.

Theorem exhausted_alias_unchanged : forall E t M n a b xs q x bs,
  holds t (object_size E t) M a (Some b) xs (length xs) -> below n M ->
  nth_error xs q = Some x -> copying x <> CopyMoved ->
  pick_array E t (S (length xs)) bs = None ->
  wp (frame_run (slots_policy E t (length xs) (S (length xs)) bs)
      t (object_size E t) fb_push_copy [RLoc (at_cell a);RLoc (slot b q)])
    (fun _ _ => False)
    (fun s e => memory s = M /\ e = storage_error E t (S (length xs)) /\
       fetch (memory s) (slot b q) = Some x) (State M n).
Proof.
  intros * H B Item C No.
  assert (I : (q < length xs)%nat) by (apply nth_error_Some;rewrite Item;discriminate).
  destruct (live_slot_read E t M a b _ _ 0 q H I) as (v & V & Fetch & Typed).
  rewrite read_at_slot, Item in V. injection V as <-.
  eapply wp_mono;[exact (copy_shortage_error _ _ _ _ _ _ _ _ _ _ H B Fetch C Typed No)| |].
  - intros s r X. exact X.
  - intros s e [Same Err]. rewrite Same. exact (conj eq_refl (conj Err Fetch)).
Qed.
