From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferRange NativeKernelNodeSearch NativeKernelNodePacking.
From CppL Require Import NativeKernelBufferSearch NativeKernelNodeCapacity.
Import ListNotations.
Local Open Scope Z_scope.

Definition start_after E t bound := align_up (Z.max 1 bound) (object_alignment E t).
Definition end_after E t bound cap := start_after E t bound + stride E t cap.

Theorem start_limits : forall E t bound, 0 < start_after E t bound /\
  bound <= start_after E t bound /\ (object_alignment E t | start_after E t bound).
Proof.
  intros. destruct (object_aligned E t) as [k [N A]].
  assert (W : 0 < object_alignment E t) by (rewrite A;apply Z.pow_pos_nonneg;lia).
  destruct (align_up_spec (Z.max 1 bound) _ W) as [H D]. unfold start_after.
  split;[lia|split;[lia|exact D]].
Qed.

Theorem array_suffix : forall E t cap bs bound,
  high_water bs <= bound -> stride E t cap <= difference_max ->
  end_after E t bound cap <= size_max ->
  candidate_ok E t cap bs (start_after E t bound) = true.
Proof.
  intros * B Diff Last. destruct (start_limits E t bound) as (P & L & A).
  pose proof (stride_nonnegative E t cap).
  destruct (object_aligned E t) as [k [N Eq]].
  assert (W : 0 < object_alignment E t) by (rewrite Eq;apply Z.pow_pos_nonneg;lia).
  unfold candidate_ok, room_between, element_at. cbn [array_region base extent].
  unfold end_after in Last.
  rewrite !andb_true_iff, Z.ltb_lt, Z.eqb_eq, !Z.leb_le, Z.mod_divide by lia.
  split;[split;[split;[exact P|exact A]|exact Last]|].
  split;[repeat split;lia|]. apply forallb_forall. intros b I.
  pose proof (proj2 (watermark_bounds bs) b I) as End.
  unfold separate. apply orb_true_iff. right. apply Z.leb_le.
  cbn [array_region base]. unfold block_end in End. lia.
Qed.

Theorem allocation_fits : forall E t cap bs bound, disjoint bs ->
  high_water bs <= bound -> stride E t cap <= difference_max ->
  end_after E t bound cap <= size_max ->
  exists p, pick_array E t cap bs = Some p.
Proof.
  intros * D B Diff Last. destruct (pick_array E t cap bs) as [p|] eqn:Pick.
  - exists p. reflexivity.
  - exfalso. apply (proj1 (pick_exhausted _ _ _ _ D) Pick). exists (start_after E t bound).
    apply array_check_exact. apply candidate_check. split;[|exact D].
    exact (array_suffix _ _ _ _ _ B Diff Last).
Qed.

Theorem picked_below : forall E t cap bs bound p,
  high_water bs <= bound -> pick_array E t cap bs = Some p ->
  p <= start_after E t bound.
Proof.
  intros * B Pick. unfold pick_array in Pick. apply find_some in Pick as [I _].
  unfold array_starts in I. apply in_map_iff in I as [x [<- X]].
  destruct (start_limits E t bound) as (P & L & A).
  apply least_alignment;[| |exact A].
  - destruct (object_aligned E t) as [k [N Eq]]. rewrite Eq. apply Z.pow_pos_nonneg;lia.
  - destruct X as [<-|[<-|X]];[lia|change (1 <= start_after E t bound);lia|].
    apply in_map_iff in X as [b [<- I]]. pose proof (proj2 (watermark_bounds bs) b I). lia.
Qed.

Theorem allocation_watermark : forall E t cap bs bound p,
  high_water bs <= bound -> pick_array E t cap bs = Some p ->
  high_water (array_region E t p cap :: bs) <= end_after E t bound cap.
Proof.
  intros * B Pick. pose proof (picked_below _ _ _ _ _ _ B Pick).
  pose proof (stride_nonnegative E t cap). destruct (start_limits E t bound) as (_ & L & _).
  change (Z.max (p + stride E t cap) (high_water bs) <= end_after E t bound cap).
  unfold end_after. lia.
Qed.
