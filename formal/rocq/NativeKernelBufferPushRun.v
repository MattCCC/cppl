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
Import ListNotations.
Local Open Scope Z_scope.

Definition push_policy E t cap p bs xs :=
  reserving E t cap (S (length (xs : list value))) p bs.

Definition append_native E t p cap bs xs x :=
  length xs = cap ->
  exists q, pick_array E t (S cap) (array_region E t p cap :: bs) = Some q /\
     relocated_array E t p cap q (S cap) bs xs (xs ++ [x]) /\
     read_live E t q (xs ++ [x]) (element_at E t q cap) = Some x.

Theorem push_has_room : forall E t p cap bs xs x source n stop,
  disjoint (array_region E t p cap :: bs) -> (length xs <= cap)%nat ->
  append_window (push_policy E t cap p bs xs) t (object_size E t)
    cap (S (length xs)) source x n stop None ->
  append_window E t (object_size E t) cap (S (length xs)) source x n stop None /\
  append_native E t p cap bs xs x.
Proof.
  intros * Blocks Size Window. unfold push_policy, reserving in Window.
  destruct (Nat.eq_dec (length xs) cap) as [Eq|Ne].
  - subst cap. destruct (append_has_room _ _ _ _ _ _ _ _ _ (Nat.lt_succ_diag_r _) Window)
      as (q & Pick & Orig).
    split;[exact Orig|]. intros _. exists q. split;[exact Pick|].
    exact (relocated_push _ _ _ _ _ _ x Blocks Pick).
  - rewrite within_capacity in Window by lia. split;[exact Window|].
    intro Eq. contradiction.
Qed.

Local Opaque frame_run.
Theorem native_copy_push : forall E t M n a b xs cap q x p bs,
  holds t (object_size E t) M a (Some b) xs cap -> unique M -> below n M ->
  fetch M q = Some x -> copying x <> CopyMoved -> settled kernel_layout t x ->
  disjoint (array_region E t p cap :: bs) ->
  wp (frame_run (push_policy E t cap p bs xs) t (object_size E t)
        fb_push_copy [RLoc (at_cell a);RLoc q])
    (fun s r => r = RVal VUnit /\ (n <= next s)%nat /\
       appended_array E t M a b xs cap x n s /\ append_native E t p cap bs xs x /\
       append_window E t (object_size E t) cap (S (length xs)) (RLoc q) x n (next s) None)
    (fun s e => (n <= next s)%nat /\ memory s = M /\ throws (RLoc q) x e /\
       append_window (push_policy E t cap p bs xs) t (object_size E t)
         cap (S (length xs)) (RLoc q) x n (next s) (Some e))
    (State M n).
Proof.
  intros * H U B Fetch C Live Blocks.
  eapply wp_mono;[exact (frame_push_copy_indexed _ _ _ _ _ _ _ _ _ _ _ (element_width E t)
    H B Fetch C Live)| |].
  - intros s r (Window & R & Next & Change).
    destruct (push_has_room E t p cap bs xs x (RLoc q) n (next s) Blocks
      (holds_size _ _ _ _ _ _ _ H) Window) as [Orig Physical].
    exact (conj R (conj Next (conj (push_transition _ _ _ _ _ _ _ _ _ _ H U B Live Change)
      (conj Physical Orig)))).
  - intros s e (Window & Next & Same & X). exact (conj Next (conj Same (conj X Window))).
Qed.

Theorem native_move_push : forall E t M n a b xs cap q x M1 p bs,
  holds t (object_size E t) M a (Some b) xs cap -> unique M -> below n M ->
  taken (RMove q) x M M1 -> settled kernel_layout t x -> keeps (RMove q) a (Some b) ->
  disjoint (array_region E t p cap :: bs) ->
  wp (frame_run (push_policy E t cap p bs xs) t (object_size E t)
        fb_push_move [RLoc (at_cell a);RMove q])
    (fun s r => r = RVal VUnit /\ (n <= next s)%nat /\
       appended_array E t M1 a b xs cap x n s /\ append_native E t p cap bs xs x /\
       append_window E t (object_size E t) cap (S (length xs)) (RMove q) x n (next s) None)
    (fun s e => (n <= next s)%nat /\ memory s = M /\ only_allocation e /\
       append_window (push_policy E t cap p bs xs) t (object_size E t)
         cap (S (length xs)) (RMove q) x n (next s) (Some e))
    (State M n).
Proof.
  intros * H U B Take Live Keeps Blocks.
  eapply wp_mono;[exact (frame_push_move_indexed _ _ _ _ _ _ _ _ _ _ _ _ (element_width E t)
    H B Take Live Keeps)| |].
  - intros s r (Window & R & Next & Change).
    destruct (push_has_room E t p cap bs xs x (RMove q) n (next s) Blocks
      (holds_size _ _ _ _ _ _ _ H) Window) as [Orig Physical].
    pose proof (moved_buffer E t M a b xs cap q x M1 H Take Keeps) as After.
    exact (conj R (conj Next (conj (push_transition E t M1 n a b xs cap x s After
      (unique_taken q x _ _ U Take) (taken_below _ _ _ _ _ Take B) Live Change)
      (conj Physical Orig)))).
  - intros s e (Window & Next & Same & X). exact (conj Next (conj Same (conj X Window))).
Qed.
