From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract.
Import ListNotations.
Local Open Scope Z_scope.

Definition stride E t (i : nat) := Z.of_nat i * object_size E t.
Definition element_at E t p i := p + stride E t i.
Definition live_array E t p cap :=
  0 < p /\ (object_alignment E t | p) /\
  stride E t cap <= difference_max /\ element_at E t p cap <= size_max.

Theorem stride_nonnegative : forall E t i, 0 <= stride E t i.
Proof. unfold stride. intros. apply Z.mul_nonneg_nonneg;[lia|pose proof (object_positive E t);lia]. Qed.

Theorem stride_index : forall E t i j, stride E t i <= stride E t j <-> (i <= j)%nat.
Proof.
  unfold stride. intros. rewrite Nat2Z.inj_le. split; intro H.
  - pose proof (object_positive E t). nia.
  - apply Z.mul_le_mono_nonneg_r;[pose proof (object_positive E t);lia|exact H].
Qed.

Theorem slot_successor : forall E t p i,
  element_at E t p (S i) = element_at E t p i + object_size E t.
Proof. unfold element_at, stride. intros. rewrite Nat2Z.inj_succ. ring. Qed.

Theorem slot_aligned : forall E t p cap, live_array E t p cap ->
  forall i, (object_alignment E t | element_at E t p i).
Proof.
  intros * (_ & A & _) i. unfold element_at, stride. apply Z.divide_add_r;[exact A|].
  destruct (object_multiple E t) as [k M]. exists (Z.of_nat i * k). rewrite M. ring.
Qed.

(* This includes the one-past pointer.  Its validity as an address
   supplies no right to read an element there. *)
Theorem pointer_bounds : forall E t p cap, live_array E t p cap ->
  forall i, (i <= cap)%nat ->
  word (element_at E t p i) /\ 0 <= element_at E t p i - p <= difference_max.
Proof.
  intros * (P & _ & Diff & Last) i I.
  pose proof (proj2 (stride_index E t i cap) I).
  pose proof (stride_nonnegative E t i). unfold element_at in *.
  unfold NativeWideSubtract.word, radix, size_max, size_bits in *. lia.
Qed.

Theorem element_span : forall E t p cap, live_array E t p cap ->
  forall i, (i < cap)%nat ->
  p <= element_at E t p i /\
  element_at E t p i + object_size E t <= element_at E t p cap /\
  (object_alignment E t | element_at E t p i).
Proof.
  intros * A i I. split;[unfold element_at;pose proof (stride_nonnegative E t i);lia|].
  split;[rewrite <- slot_successor;unfold element_at;pose proof (proj2 (stride_index E t (S i) cap) I);lia|].
  exact (slot_aligned _ _ _ _ A i).
Qed.

Theorem stride_disjoint : forall E t p i j, (i < j)%nat ->
  element_at E t p i + object_size E t <= element_at E t p j.
Proof.
  intros * H. rewrite <- slot_successor. unfold element_at.
  pose proof (proj2 (stride_index E t (S i) j) H). lia.
Qed.

Theorem pointer_distance : forall E t p cap, live_array E t p cap ->
  forall i j, (i <= cap)%nat -> (j <= cap)%nat ->
  -difference_max <= element_at E t p i - element_at E t p j <= difference_max /\
  (element_at E t p i - element_at E t p j) / object_size E t = Z.of_nat i - Z.of_nat j.
Proof.
  intros * A i j I J. split.
  - destruct (pointer_bounds _ _ _ _ A _ I) as [_ B].
    destruct (pointer_bounds _ _ _ _ A _ J) as [_ C]. lia.
  - unfold element_at, stride.
    replace (p + Z.of_nat i * object_size E t - (p + Z.of_nat j * object_size E t))
      with ((Z.of_nat i - Z.of_nat j) * object_size E t) by ring.
    apply Z.div_mul. pose proof (object_positive E t). lia.
Qed.
