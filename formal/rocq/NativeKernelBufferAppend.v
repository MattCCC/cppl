From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelBufferIndex NativeKernelProgram.
From CppL Require Import NativeKernelBufferSource NativeKernelFrameBufferGrowth.
From CppL Require Import NativeKernelBufferRetire NativeKernelBufferShrink.
Import ListNotations.
Local Open Scope Z_scope.

Definition appended_array E t M a b xs cap x n s :=
  ((length xs < cap)%nat /\
   holds t (object_size E t) (memory s) a (Some b) (xs ++ [x]) cap /\
   fetch (memory s) (slot b (length xs)) = Some x /\
   forall i, (i < length xs)%nat ->
     fetch (memory s) (slot b i) = fetch M (slot b i)) \/
  ((length xs = cap) /\ retired (memory s) b /\
   exists fresh, (n <= fresh < next s)%nat /\
   holds t (object_size E t) (memory s) a (Some fresh) (xs ++ [x]) (S cap) /\
   fetch (memory s) (slot fresh cap) = Some x /\
   forall i, (i < cap)%nat ->
     fetch (memory s) (slot fresh i) = fetch M (slot b i)).

Theorem prefix_after_push : forall E t M a b xs cap N b' x k,
  holds t (object_size E t) M a (Some b) xs cap ->
  holds t (object_size E t) N a (Some b') (xs ++ [x]) k ->
  fetch N (slot b' (length xs)) = Some x /\
  forall i, (i < length xs)%nat -> fetch N (slot b' i) = fetch M (slot b i).
Proof.
  intros * H New.
  destruct (live_slot_read E t N a b' _ k 0 (length xs) New ltac:(rewrite length_app;cbn;lia))
    as (v & V & Now & _).
  rewrite last_read in V. split;[exact (eq_trans Now (eq_sym V))|].
  intros i I.
  destruct (live_slot_read E t M a b _ cap 0 i H I) as (u & U & Old & _).
  destruct (live_slot_read E t N a b' _ k 0 i New ltac:(rewrite length_app;lia)) as (w & W & Slot & _).
  rewrite (live_prefix _ _ _ _ _ _ I), U in W. exact (eq_trans Slot (eq_trans (eq_sym W) (eq_sym Old))).
Qed.

Theorem push_transition : forall E t M n a b xs cap x s,
  holds t (object_size E t) M a (Some b) xs cap -> unique M -> below n M ->
  settled kernel_layout t x ->
  ((length xs < cap)%nat /\ memory s = stored t M a (Some b) (xs ++ [x]) cap \/
    length xs = cap /\ Z.of_nat (S (length xs)) <= max_frame (object_size E t) /\
    exists fresh, (n <= fresh < next s)%nat /\ memory s = grown t M a (Some b) fresh (xs ++ [x])) ->
  appended_array E t M a b xs cap x n s.
Proof.
  intros * H U B Live Change.
  assert (Typed : Forall (settled kernel_layout t) (xs ++ [x])).
  { apply Forall_app. split;[exact (holds_elements _ _ _ _ _ _ _ H)|].
    constructor;[exact Live|constructor]. }
  destruct Change as [[Space Eq]|(Full & Bound & fresh & Range & Eq)].
  - left. split;[exact Space|].
    assert (New : holds t (object_size E t) (memory s) a (Some b) (xs ++ [x]) cap).
    { rewrite Eq. apply (stored_holds _ _ _ _ _ _ _ _ H);[rewrite length_app;cbn;lia|exact Typed]. }
    exact (conj New (prefix_after_push _ _ _ _ _ _ _ _ _ _ _ H New)).
  - subst cap. rewrite grown_moved_to in Eq.
    right. split;[reflexivity|]. split.
    + rewrite Eq. exact (moved_retires _ _ _ _ _ _ _ _ _ _ _ H U B (proj1 Range)).
    + exists fresh. split;[exact Range|].
      assert (New : holds t (object_size E t) (memory s) a (Some fresh) (xs ++ [x]) (S (length xs))).
      { rewrite Eq. apply (moved_to_holds _ _ _ _ _ _ _ _ fresh _ _ H B (proj1 Range));
          [rewrite length_app;cbn;lia|exact Bound|exact Typed]. }
      exact (conj New (prefix_after_push _ _ _ _ _ _ _ _ _ _ _ H New)).
Qed.

Local Opaque frame_run.
Theorem copy_push_lifetime : forall E t M n a b xs cap q x,
  holds t (object_size E t) M a (Some b) xs cap -> unique M -> below n M ->
  fetch M q = Some x -> copying x <> CopyMoved -> settled kernel_layout t x ->
  wp (frame_run E t (object_size E t) fb_push_copy [RLoc (at_cell a);RLoc q])
    (fun s r => r = RVal VUnit /\ (n <= next s)%nat /\ appended_array E t M a b xs cap x n s)
    (fun s e => (n <= next s)%nat /\ memory s = M /\ throws (RLoc q) x e)
    (State M n).
Proof.
  intros * H U B Read C Live.
  eapply wp_mono;[exact (frame_push_copy_spec _ _ _ _ _ _ _ _ _ _ _ (element_width E t)
    H B Read C Live)| |].
  - intros s r [V [Next Change]]. exact (conj V (conj Next
      (push_transition _ _ _ _ _ _ _ _ _ _ H U B Live Change))).
  - intros s e X. exact X.
Qed.
