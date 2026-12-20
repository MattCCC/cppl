From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
Import ListNotations.
Local Open Scope Z_scope.

Definition array_region E t p cap := Block p (stride E t cap).

(* The allocation has to fit with the other live blocks at the instant
   of allocation. During growth this still includes the old array. *)
Definition array_check E t p cap bs :=
  (0 <? p) && (p mod object_alignment E t =? 0) &&
  (element_at E t p cap <=? size_max) && scan_blocks (array_region E t p cap :: bs).

Theorem array_check_exact : forall E t p cap bs,
  array_check E t p cap bs = true <->
  live_array E t p cap /\ disjoint (array_region E t p cap :: bs).
Proof.
  intros. destruct (object_aligned E t) as [k [N A]].
  assert (W : 0 < object_alignment E t) by (rewrite A; apply Z.pow_pos_nonneg;lia).
  unfold array_check. rewrite !andb_true_iff, Z.ltb_lt, Z.eqb_eq, Z.mod_divide,
    Z.leb_le, scan_exact by lia.
  split.
  - intros [[[P D] L] Valid]. split;[|exact Valid].
    apply scan_exact in Valid. cbn [scan_blocks] in Valid.
    apply andb_true_iff in Valid as [Room _]. unfold room_between in Room.
    rewrite !andb_true_iff, !Z.leb_le in Room.
    destruct Room as [[[[Lo B] Diff] Hi] Distinct].
    exact (conj P (conj D (conj Diff L))).
  - unfold live_array. tauto.
Qed.

Theorem array_check_away : forall E t p cap bs b,
  array_check E t p cap bs = true -> In b bs ->
  element_at E t p cap <= base b \/ base b + extent b <= p.
Proof.
  intros * Check I. unfold array_check in Check.
  apply andb_true_iff in Check as [_ Scan]. cbn [scan_blocks] in Scan.
  apply andb_true_iff in Scan as [Room _]. unfold room_between in Room.
  apply andb_true_iff in Room as [_ Sep].
  pose proof (proj1 (forallb_forall _ _) Sep b I) as G.
  unfold separate in G. rewrite orb_true_iff, !Z.leb_le in G. exact G.
Qed.

Theorem array_byte_ownership : forall E t p cap bs b i addr,
  array_check E t p cap bs = true -> In b bs -> (i < cap)%nat ->
  element_at E t p i <= addr < element_at E t p i + object_size E t ->
  addr < base b \/ base b + extent b <= addr.
Proof.
  intros * Check Live I B.
  pose proof (array_check_away _ _ _ _ _ _ Check Live).
  destruct (element_span _ _ _ _ (proj1 (proj1 (array_check_exact _ _ _ _ _) Check)) _ I)
    as (L & High & _). lia.
Qed.

Theorem fresh_address_distinct : forall E t p cap q k bs,
  array_check E t q k (array_region E t p cap :: bs) = true ->
  forall i j, (i < cap)%nat -> (j < k)%nat ->
    element_at E t p i + object_size E t <= element_at E t q j \/
    element_at E t q j + object_size E t <= element_at E t p i.
Proof.
  intros * Check i j I J.
  pose proof (array_check_away _ _ _ _ _ (array_region E t p cap) Check (or_introl eq_refl)) as Sep.
  cbn [array_region base extent] in Sep.
  pose proof (stride_disjoint E t p i cap I).
  pose proof (stride_disjoint E t q j k J).
  pose proof (stride_nonnegative E t i). pose proof (stride_nonnegative E t j).
  unfold element_at in *. lia.
Qed.

Theorem old_address_unreadable : forall E t p cap q k bs (xs : list value),
  array_check E t q k (array_region E t p cap :: bs) = true ->
  (length xs <= k)%nat ->
  forall i, (i < cap)%nat -> read_live E t q xs (element_at E t p i) = None.
Proof.
  intros * Check L i I. destruct (read_live E t q xs (element_at E t p i)) as [v|] eqn:Read;
    [|reflexivity].
  apply read_live_exact in Read as (j & A & N).
  assert (J : (j < length xs)%nat) by (apply nth_error_Some;rewrite N;discriminate).
  pose proof (fresh_address_distinct _ _ _ _ _ _ _ Check i j I ltac:(lia)).
  pose proof (object_positive E t). lia.
Qed.
