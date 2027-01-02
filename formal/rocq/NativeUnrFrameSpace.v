(* A capacity test independent of the allocator's earlier address
   choices. Charge at most one alignment gap per free interval. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeCxxPlatform NativeCxxRepresentation
  NativeKernelAllocationCoverage NativeKernelBufferPointers NativeKernelBufferRange
  NativeKernelBufferCeiling.
Import ListNotations.
Local Open Scope Z_scope.

Definition allowance E t n := object_alignment E t + stride E t n.
Definition budget E t n bs :=
  total bs + (Z.of_nat (length bs) + 1) * allowance E t n.

Lemma positive : forall E t n, 0 < allowance E t n.
Proof.
  intros *; unfold allowance. destruct (object_aligned E t) as (k & Le & Eq).
  rewrite Eq. pose proof (stride_nonnegative E t n). pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Le). lia.
Qed.

Local Lemma slack : forall E t lo, 0 <= lo ->
  start_after E t lo <= lo + object_alignment E t.
Proof.
  intros * Low. destruct (object_aligned E t) as (k & Le & Eq).
  assert (Pos : 0 < object_alignment E t) by (rewrite Eq; apply Z.pow_pos_nonneg; lia).
  unfold start_after,align_up. pose proof (Z.mul_div_le (Z.max 1 lo + object_alignment E t - 1)
    (object_alignment E t) Pos). nia.
Qed.

Local Lemma nonnegative : forall bs lo, laid lo bs -> 0 <= total bs.
Proof.
  induction bs as [|b bs IH]; intros lo Clear; [exact (Z.le_refl _)|].
  destruct Clear as (_ & Width & Tail). specialize (IH _ Tail).
  change (0 <= extent b + total bs). lia.
Qed.

Local Lemma gaps : forall E t cap bs lo, 0 <= lo -> laid lo bs ->
  stride E t cap <= difference_max -> lo + budget E t cap bs <= size_max ->
  exists p cs, live_array E t p cap /\ Permutation (array_region E t p cap :: bs) cs /\ laid lo cs.
Proof.
  intros E t cap bs. induction bs as [|b bs IH]; intros lo Low Clear Limit Size.
  all: destruct (start_limits E t lo) as (Pos & Above & Aligned);
    pose proof (slack E t lo Low) as Gap; pose proof (stride_nonnegative E t cap) as Bytes.
  all: assert (End : end_after E t lo cap <= size_max) by
    (pose proof (positive E t cap); pose proof (nonnegative _ _ Clear);
     unfold budget in Size; unfold end_after,allowance in *; nia).
  - exists (start_after E t lo), [array_region E t (start_after E t lo) cap].
    split; [exact (conj Pos (conj Aligned (conj Limit End)))|]. unfold end_after in End.
    split; [reflexivity|]. cbn [laid array_region base extent]. lia.
  - destruct Clear as (From & Width & Tail).
    destruct (Z_le_gt_dec (end_after E t lo cap) (base b)) as [Room|Small].
    + exists (start_after E t lo), (array_region E t (start_after E t lo) cap :: b :: bs).
      split; [exact (conj Pos (conj Aligned (conj Limit End)))|]. split; [reflexivity|].
      exact (conj Above (conj (conj Bytes Limit) (conj Room (conj Width Tail)))).
    + destruct (IH (base b + extent b) ltac:(lia) Tail Limit) as (p & cs & Valid & Same & Later).
      { unfold budget in *. change (total (b :: bs)) with (extent b + total bs) in Size.
        cbn [length] in Size. rewrite Nat2Z.inj_succ in Size. unfold end_after in Small. unfold allowance in *. nia. }
      exists p,(b :: cs). split; [exact Valid|]. split.
      * eapply Permutation_trans; [apply perm_swap|apply perm_skip; exact Same].
      * exact (conj From (conj Width Later)).
Qed.

Lemma sufficient : forall E t cap bs, disjoint bs -> stride E t cap <= difference_max ->
  budget E t cap bs <= size_max ->
  exists p, live_array E t p cap /\ disjoint (array_region E t p cap :: bs).
Proof.
  intros * (cs & Same & Laid) Diff Size.
  unfold budget in Size. rewrite (total_permutation _ _ Same),(Permutation_length Same) in Size.
  destruct (gaps E t cap cs 0 (Z.le_refl _) Laid Diff) as (p & more & Live & Places & Good).
  { now rewrite Z.add_0_l. }
  exists p. split; [exact Live|]. exists more. split; [|exact Good].
  eapply Permutation_trans; [apply perm_skip; exact Same|exact Places].
Qed.
