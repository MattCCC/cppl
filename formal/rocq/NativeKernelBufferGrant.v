From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferRange NativeKernelNodeSearch NativeKernelNodePacking.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferShrink.
Import ListNotations.
Local Open Scope Z_scope.

Definition prefix_copied E t p q (xs ys : list value) :=
  forall i, (i < length xs)%nat ->
    read_live E t q ys (element_at E t q i) = read_live E t p xs (element_at E t p i).

Definition relocated_array E t p cap q k bs xs ys :=
  live_array E t q k /\ disjoint (array_region E t q k :: array_region E t p cap :: bs) /\
  prefix_copied E t p q xs ys /\
  (forall i, (i < cap)%nat -> read_live E t q ys (element_at E t p i) = None) /\
  (forall j, (j < k)%nat -> read_live E t p xs (element_at E t q j) = None).

Theorem fresh_address_unreadable : forall E t p cap q k bs xs,
  array_check E t q k (array_region E t p cap :: bs) = true ->
  (length xs <= cap)%nat -> forall j, (j < k)%nat ->
  read_live E t p xs (element_at E t q j) = None.
Proof.
  intros * Check L j J. destruct (read_live E t p xs (element_at E t q j)) as [v|] eqn:Read;
    [|reflexivity].
  apply read_live_exact in Read as (i & A & N).
  assert (I : (i < length xs)%nat) by (apply nth_error_Some;rewrite N;discriminate).
  pose proof (fresh_address_distinct _ _ _ _ _ _ _ Check i j ltac:(lia) J).
  pose proof (object_positive E t). lia.
Qed.

Theorem relocated_prefix : forall E t p cap q k bs xs extra,
  disjoint (array_region E t p cap :: bs) ->
  pick_array E t k (array_region E t p cap :: bs) = Some q ->
  (length xs <= cap)%nat -> (length xs + length extra <= k)%nat ->
  relocated_array E t p cap q k bs xs (xs ++ extra).
Proof.
  intros * D Pick Size Space. pose proof (pick_valid _ _ _ _ _ D Pick) as A.
  destruct (proj1 (array_check_exact _ _ _ _ _) A) as [Live Blocks].
  split;[exact Live|]. split;[exact Blocks|]. split.
  - intros i I. rewrite (live_prefix _ _ _ _ _ _ I), !read_at_slot. reflexivity.
  - split.
    + exact (old_address_unreadable _ _ _ _ _ _ _ (xs ++ extra) A ltac:(rewrite length_app;exact Space)).
    + exact (fresh_address_unreadable _ _ _ _ _ _ _ _ A Size).
Qed.

Theorem relocated_reserve : forall E t p cap q k bs xs,
  disjoint (array_region E t p cap :: bs) ->
  pick_array E t k (array_region E t p cap :: bs) = Some q ->
  (length xs <= cap < k)%nat -> relocated_array E t p cap q k bs xs xs.
Proof.
  intros * D P Size.
  pose proof (relocated_prefix _ _ _ _ _ _ _ xs [] D P (proj1 Size) ltac:(cbn;lia)) as R.
  now rewrite app_nil_r in R.
Qed.

Theorem relocated_push : forall E t p q bs xs x,
  disjoint (array_region E t p (length xs) :: bs) ->
  pick_array E t (S (length xs)) (array_region E t p (length xs) :: bs) = Some q ->
  relocated_array E t p (length xs) q (S (length xs)) bs xs (xs ++ [x]) /\
  read_live E t q (xs ++ [x]) (element_at E t q (length xs)) = Some x.
Proof.
  intros * D P. split;[apply (relocated_prefix _ _ _ _ _ _ _ _ _ D P);cbn;lia|apply last_read].
Qed.

Theorem over_distance_limit : forall E t k bs, disjoint bs ->
  difference_max < stride E t k -> pick_array E t k bs = None.
Proof.
  intros * D Bad. apply (proj2 (pick_exhausted _ _ _ _ D)).
  intros [p [(_ & _ & Diff & _) _]]. lia.
Qed.
