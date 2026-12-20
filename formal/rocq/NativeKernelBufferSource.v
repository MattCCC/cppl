From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelBufferIndex NativeKernelProgram.
Import ListNotations.
Local Open Scope Z_scope.

Theorem live_slot_read : forall E t M a b xs cap p i,
  holds t (object_size E t) M a (Some b) xs cap ->
  (i < length xs)%nat ->
  exists v, read_live E t p xs (element_at E t p i) = Some v /\
    fetch M (slot b i) = Some v /\ settled kernel_layout t v.
Proof.
  intros * [_ Size _ Typed Storage] I.
  destruct Storage as [_ [g L]]. unfold slots in L.
  rewrite (fetch_slot _ _ _ _ _ _ L), nth_error_app1 by exact I.
  rewrite read_at_slot. destruct (nth_error xs i) as [v|] eqn:N.
  - exists v. split;[reflexivity|]. split;[reflexivity|].
    exact (proj1 (Forall_forall _ _) Typed v (nth_error_In _ _ N)).
  - apply nth_error_None in N. lia.
Qed.

Theorem vacant_slot_read : forall E t M a b xs cap p i,
  holds t (object_size E t) M a (Some b) xs cap ->
  (length xs <= i < cap)%nat ->
  fetch M (slot b i) = Some vacant /\ read_live E t p xs (element_at E t p i) = None.
Proof.
  intros * [_ Size _ _ Storage] [L U].
  destruct Storage as [_ [g At]]. unfold slots in At.
  rewrite (fetch_slot _ _ _ _ _ _ At), nth_error_app2 by exact L.
  split.
  - apply nth_error_repeat. lia.
  - rewrite read_at_slot. apply nth_error_None. exact L.
Qed.

Theorem live_index_address : forall E t M a b xs cap p i,
  holds t (object_size E t) M a (Some b) xs cap ->
  live_array E t p cap -> (i < length xs)%nat ->
  word (element_at E t p i) /\
  (object_alignment E t | element_at E t p i) /\
  element_at E t p i + object_size E t <= element_at E t p cap /\
  exists v, read_live E t p xs (element_at E t p i) = Some v /\
    fetch M (slot b i) = Some v /\ settled kernel_layout t v.
Proof.
  intros * H A I. pose proof H as [_ L _ _ _].
  assert (B : (i < cap)%nat) by lia.
  destruct (element_span _ _ _ _ A i B) as (_ & End & Aligned).
  exact (conj (proj1 (pointer_bounds _ _ _ _ A i ltac:(lia)))
    (conj Aligned (conj End (live_slot_read _ _ _ _ _ _ _ _ _ H I)))).
Qed.

Local Opaque frame_run.
Theorem source_index_address : forall E t M n a b xs cap p i,
  holds t (object_size E t) M a (Some b) xs cap ->
  live_array E t p cap -> below n M -> NativeCxxHeapLogic.word i ->
  wp (frame_run E t (object_size E t) fb_index [RLoc (at_cell a); RVal (VSize i)])
     (fun s r => s = State M (S n) /\ r = RLoc (slot b i) /\ (i < length xs)%nat /\
       word (element_at E t p i) /\ (object_alignment E t | element_at E t p i) /\
       element_at E t p i + object_size E t <= element_at E t p cap /\
       exists v, read_live E t p xs (element_at E t p i) = Some v /\
         fetch M (slot b i) = Some v /\ settled kernel_layout t v)
     (fun s e => s = State M (S n) /\ e = OtherException /\ (length xs <= i)%nat /\
       read_live E t p xs (element_at E t p i) = None)
     (State M n).
Proof.
  intros * H A B W.
  eapply wp_mono;[exact (frame_index_counted _ _ _ _ _ _ _ _ _ _ (element_width E t) H B W)| |].
  - intros s r [StateEq (j & Data & I & R)]. injection Data as <-.
    exact (conj StateEq (conj R (conj I (live_index_address _ _ _ _ _ _ _ _ _ H A I)))).
  - intros s e (StateEq & Ex & I). split;[exact StateEq|]. split;[exact Ex|]. split;[exact I|].
    rewrite read_at_slot. apply nth_error_None. exact I.
Qed.
