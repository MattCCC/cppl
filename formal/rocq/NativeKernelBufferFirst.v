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

Theorem empty_unallocated : forall t w M a xs cap,
  holds t w M a None xs cap -> xs = [] /\ cap = 0%nat.
Proof.
  intros * H. pose proof (holds_storage _ _ _ _ _ _ _ H) as Empty.
  pose proof (holds_size _ _ _ _ _ _ _ H) as Bound.
  change (cap = 0%nat) in Empty. split;[destruct xs;[reflexivity|cbn in Bound;lia]|exact Empty].
Qed.

Local Opaque frame_run.
Theorem first_reserve : forall E t M n a r k bs,
  holds t (object_size E t) M a None [] 0 -> below n M ->
  gives M r (VSize k) -> NativeCxxHeapLogic.word k -> disjoint bs ->
  wp (frame_run (slots_policy E t 0 k bs) t (object_size E t) fb_reserve [RLoc (at_cell a);r])
    (fun s v => v = RVal VUnit /\
       (k = 0%nat /\ memory s = M \/ (0 < k)%nat /\ exists b p,
        (n <= b < next s)%nat /\ holds t (object_size E t) (memory s) a (Some b) [] k /\
        pick_array E t k bs = Some p /\ live_array E t p k /\ disjoint (array_region E t p k :: bs)))
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros * H B G W Blocks. eapply wp_mono;
    [exact (frame_reserve_indexed _ _ _ _ _ _ _ _ _ _ _ (element_width E t) H B G W)| |].
  - intros s v (Window & V & _ & Change). split;[exact V|].
    destruct Change as [[Small Same]|(More & Max & b & Range & Eq)].
    + left. split;[lia|exact Same].
    + right. split;[exact More|].
      destruct (reserve_has_room _ _ _ _ _ _ _ More Window) as (p & Pick & Orig).
      exists b,p. split;[exact Range|]. split.
      * rewrite Eq. exact (moved_to_holds t _ M n a None [] 0 b [] k H B (proj1 Range)
          (Nat.le_0_l _) Max (Forall_nil _)).
      * exact (conj Pick (proj1 (array_check_exact _ _ _ _ _) (pick_valid _ _ _ _ _ Blocks Pick))).
  - intros s e (_ & _ & Same & X). exact (conj Same X).
Qed.

Theorem first_copy : forall E t M n a q x bs,
  holds t (object_size E t) M a None [] 0 -> below n M ->
  fetch M q = Some x -> copying x <> CopyMoved -> settled kernel_layout t x -> disjoint bs ->
  wp (frame_run (slots_policy E t 0 1 bs) t (object_size E t)
        fb_push_copy [RLoc (at_cell a);RLoc q])
    (fun s v => v = RVal VUnit /\ exists b p,
       (n <= b < next s)%nat /\ holds t (object_size E t) (memory s) a (Some b) [x] 1 /\
       pick_array E t 1 bs = Some p /\ live_array E t p 1 /\ disjoint (array_region E t p 1 :: bs) /\
       fetch (memory s) (slot b 0) = Some x /\ read_live E t p [x] p = Some x)
    (fun s e => memory s = M /\ throws (RLoc q) x e) (State M n).
Proof.
  intros * H B Fetch C Live Blocks. eapply wp_mono;
    [exact (frame_push_copy_indexed _ _ _ _ _ _ _ _ _ _ _ (element_width E t) H B Fetch C Live)| |].
  - intros s v (Window & V & _ & Change). split;[exact V|].
    destruct Change as [[Small _]|(_ & Max & b & Range & Eq)];[inversion Small|].
    destruct (append_has_room E t 0 1 bs _ _ _ _ (Nat.lt_0_succ _) Window) as (p & Pick & Orig).
    exists b,p. split;[exact Range|].
    assert (New : holds t (object_size E t) (memory s) a (Some b) [x] 1).
    { rewrite (grown_moved_to t M a None b [] x) in Eq. rewrite Eq.
      exact (moved_to_holds t _ M n a None [] 0 b [x] 1 H B (proj1 Range) (Nat.le_refl 1%nat)
        Max (Forall_cons x Live (Forall_nil _))). }
    destruct (proj1 (array_check_exact _ _ _ _ _) (pick_valid _ _ _ _ _ Blocks Pick)) as [Arr Dis].
    destruct (live_slot_read E t _ _ _ _ _ p 0 New (Nat.lt_0_succ 0)) as (y & Y & Item & _).
    assert (Head : element_at E t p 0 = p) by (unfold element_at, stride;cbn;lia).
    pose proof Y as EqY. rewrite read_at_slot in EqY. cbn in EqY. injection EqY as <-.
    rewrite Head in Y. exact (conj New (conj Pick (conj Arr (conj Dis (conj Item Y))))).
  - intros s e (_ & _ & Same & X). exact (conj Same X).
Qed.
