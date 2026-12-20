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
Import ListNotations.
Local Open Scope Z_scope.

Definition reserving E t cap k p bs :=
  slots_policy E t cap k (array_region E t p cap :: bs).

Definition grown_region E t p cap k bs xs s a b n :=
  retired (memory s) b /\
  exists fresh q, (n <= fresh < next s)%nat /\
  holds t (object_size E t) (memory s) a (Some fresh) xs k /\
  pick_array E t k (array_region E t p cap :: bs) = Some q /\
  relocated_array E t p cap q k bs xs xs.

Local Opaque frame_run.
Theorem reserve_native : forall E t M n a b xs cap r k p bs,
  holds t (object_size E t) M a (Some b) xs cap -> unique M -> below n M ->
  gives M r (VSize k) -> NativeCxxHeapLogic.word k ->
  disjoint (array_region E t p cap :: bs) ->
  wp (frame_run (reserving E t cap k p bs) t (object_size E t)
        fb_reserve [RLoc (at_cell a);r])
    (fun s v => v = RVal VUnit /\ (n < next s)%nat /\
      ((k <= cap)%nat /\ memory s = M \/
       (cap < k)%nat /\ reserve_window E t (object_size E t) cap k n (next s) None /\
       grown_region E t p cap k bs xs s a b n))
    (fun s e => (n < next s)%nat /\ memory s = M /\ only_allocation e /\
       reserve_window (reserving E t cap k p bs) t (object_size E t) cap k n (next s) (Some e))
    (State M n).
Proof.
  intros * H U B G W Blocks.
  eapply wp_mono;[exact (frame_reserve_indexed _ _ _ _ _ _ _ _ _ _ _ (element_width E t)
    H B G W)| |].
  - intros s v (Window & V & N & Change). split;[exact V|]. split;[exact N|].
    destruct Change as [Keep|(Greater & Max & fresh & Range & Eq)];[left;exact Keep|].
    unfold reserving in Window.
    destruct (reserve_has_room _ _ _ _ _ _ _ Greater Window) as (q & Pick & Orig).
    right. split;[exact Greater|]. split;[exact Orig|].
    unfold grown_region. split.
    + rewrite Eq. exact (moved_retires _ _ _ _ _ _ _ _ _ _ _ H U B (proj1 Range)).
    + exists fresh,q. split;[exact Range|]. split.
      * rewrite Eq. pose proof (holds_size _ _ _ _ _ _ _ H).
        exact (moved_to_holds t (object_size E t) M n a (Some b) xs cap fresh xs k H B
          (proj1 Range) ltac:(lia) Max (holds_elements _ _ _ _ _ _ _ H)).
      * exact (conj Pick (relocated_reserve _ _ _ _ _ _ _ _ Blocks Pick
          (conj (holds_size _ _ _ _ _ _ _ H) Greater))).
  - intros s e (Window & Next & Same & X). exact (conj Next (conj Same (conj X Window))).
Qed.

Theorem reserve_exhausted : forall E t M n a b xs cap r k p bs,
  holds t (object_size E t) M a (Some b) xs cap -> unique M -> below n M ->
  gives M r (VSize k) -> NativeCxxHeapLogic.word k ->
  disjoint (array_region E t p cap :: bs) -> (cap < k)%nat ->
  (~exists q, live_array E t q k /\ disjoint (array_region E t q k :: array_region E t p cap :: bs)) ->
  wp (frame_run (reserving E t cap k p bs) t (object_size E t)
        fb_reserve [RLoc (at_cell a);r])
    (fun _ _ => False)
    (fun s e => (n < next s)%nat /\ memory s = M /\ only_allocation e)
    (State M n).
Proof.
  intros * H U B G W Blocks More No.
  pose proof (proj2 (pick_exhausted E t k _ Blocks) No) as NoneLeft.
  eapply wp_mono;[exact (reserve_native _ _ _ _ _ _ _ _ _ _ _ _ H U B G W Blocks)| |].
  - intros s v (_ & _ & [[Keep _]|[_ [_ [_ (fresh & q & _ & _ & Pick & _)]]]]);[lia|congruence].
  - intros s e (Next & Same & X & _). exact (conj Next (conj Same X)).
Qed.
