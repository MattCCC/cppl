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
Import ListNotations.
Local Open Scope Z_scope.

(* max_size(), the allocator's distance bound and absence of an aligned
   interval are three distinct causes. Preserve the source diagnostic. The
   first is the buffer's own std::bad_array_new_length; the other two are
   std::bad_alloc, the second with the bytes that no object can have. *)
Definition storage_error E t k :=
  if max_frame (object_size E t) <? Z.of_nat k then ArrayLengthFailure None
  else if difference_max <? stride E t k
       then StorageFailure (stride E t k,difference_max)
       else AllocationFailure.

Theorem shortage_slots : forall E t cap k bs start stop result,
  (cap < k)%nat -> pick_array E t k bs = None ->
  slots_window (slots_policy E t cap k bs) t (object_size E t) k start stop result ->
  result = Some (storage_error E t k).
Proof.
  intros * G Empty. unfold storage_error, slots_window.
  destruct (max_frame _ <? _) eqn:Limit;[exact (fun H => H)|].
  intros (i & Range & Serve). apply Z.ltb_ge in Limit.
  unfold slots_policy in Serve. rewrite (proj2 (Nat.leb_gt _ _) G), Empty in Serve.
  pose (Denied := allocation_policy E (fun _ _ _ => true)).
  change (serve Denied i 0 [Slots t (object_size Denied t) (Z.of_nat k)] = result) in Serve.
  rewrite (slots_served Denied t i k Limit) in Serve.
  subst result. unfold stride. destruct (difference_max <? Z.of_nat k * object_size E t) eqn:B;
    change (object_size E t) with (object_size Denied t) in B; rewrite B;reflexivity.
Qed.

Theorem shortage_reserve : forall E t cap k bs start stop result,
  (cap < k)%nat -> pick_array E t k bs = None ->
  reserve_window (slots_policy E t cap k bs) t (object_size E t) cap k start stop result ->
  result = Some (storage_error E t k).
Proof.
  intros * G Empty Window. unfold reserve_window in Window.
  rewrite (proj2 (Z.leb_gt (Z.of_nat k) (Z.of_nat cap)) ltac:(lia)) in Window.
  exact (shortage_slots _ _ _ _ _ _ _ _ G Empty Window).
Qed.

Theorem shortage_append : forall E t cap k bs r x start stop result,
  (cap < k)%nat -> pick_array E t k bs = None ->
  append_window (slots_policy E t cap k bs) t (object_size E t) cap k r x start stop result ->
  result = Some (storage_error E t k).
Proof.
  intros * G Empty (j & out & Begin & End & Slots & Copy).
  pose proof (shortage_reserve E t cap k bs start j out G Empty Slots) as Failure.
  rewrite Failure in Copy. exact Copy.
Qed.

Local Opaque frame_run.
Theorem reserve_shortage_error : forall E t M n a data xs cap r k bs,
  holds t (object_size E t) M a data xs cap -> below n M ->
  gives M r (VSize k) -> NativeCxxHeapLogic.word k ->
  (cap < k)%nat -> pick_array E t k bs = None ->
  wp (frame_run (slots_policy E t cap k bs) t (object_size E t) fb_reserve [RLoc (at_cell a);r])
    (fun _ _ => False)
    (fun s e => memory s = M /\ e = storage_error E t k) (State M n).
Proof.
  intros * H B G W More No. eapply wp_mono;
    [exact (frame_reserve_indexed _ _ _ _ _ _ _ _ _ _ _ (element_width E t) H B G W)| |].
  - intros s v [Window _]. exact (full_window_failure _ _ _ _ _ _ _ More No Window).
  - intros s e (Window & _ & Same & X).
    pose proof (shortage_reserve _ _ _ _ _ _ _ _ More No Window) as Eq.
    injection Eq as Eq. exact (conj Same Eq).
Qed.
