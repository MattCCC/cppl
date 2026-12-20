From Stdlib Require Import Permutation List ZArith Bool Lia.
From CppL Require Import Syntax NativeExecution NativeCxxPlatform NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideFrame.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferSource NativeKernelProgram.
From CppL Require Import NativeKernelBufferRange NativeKernelBufferHeader.
From CppL Require Import NativeKernelBufferResident.
From CppL Require Import NativeKernelBufferAccess NativeKernelFrameBufferShared.
From CppL Require Import NativeKernelBufferMapped.
From CppL Require Import NativeKernelBufferLedger NativeKernelFrameBufferContext NativeKernelObjects NativeKernelEncoding NativeKernelChecker.
From CppL Require Import NativeKernelBufferStacks.
From CppL Require Import NativeKernelBufferCeiling NativeKernelNodeSearch NativeKernelNodeCapacity.
Import ListNotations.
Local Open Scope Z_scope.

Theorem floor_to_end : forall E t bound cap, bound <= end_after E t bound cap.
Proof.
  intros. destruct (start_limits E t bound) as (_ & B & _).
  pose proof (stride_nonnegative E t cap). unfold end_after. lia.
Qed.

Theorem placeable_buffer : forall E t a c s u xs cap h bs bound,
  buffer_rep E t a c s u xs cap -> disjoint (header_region h :: bs) ->
  high_water (header_region h :: bs) <= bound ->
  end_after E t bound cap <= size_max ->
  exists d p blocks,
    place_buffer E t (memory s) a h cap bs = Some (d,p,blocks) /\
    blocks = stored_blocks E t h d cap bs p /\ disjoint blocks /\
    high_water blocks <= end_after E t bound cap.
Proof.
  intros * [Size [[d H] Vector]] D B Last. unfold place_buffer.
  rewrite (array_number_exact _ _ _ _ _ _ _ H).
  destruct d as [i|].
  - destruct (allocation_fits E t cap _ bound D B Size Last) as [p Pick].
    exists (Some i),p,(array_region E t p cap :: header_region h :: bs).
    cbn [place_array]. rewrite Pick. split;[reflexivity|]. split;[reflexivity|].
    exact (conj (proj2 (proj1 (array_check_exact _ _ _ _ _) (pick_valid _ _ _ _ _ D Pick)))
      (allocation_watermark _ _ _ _ _ _ B Pick)).
  - exists None,0,(header_region h :: bs). split;[reflexivity|]. split;[reflexivity|].
    exact (conj D (Z.le_trans _ _ _ B (floor_to_end E t bound cap))).
Qed.

Theorem swap_watermark : forall E t h d cap bs p g,
  high_water (header_region g :: stored_blocks E t h d cap bs p) =
  high_water (stored_blocks E t h d cap (header_region g :: bs) p).
Proof.
  intros. destruct d;cbn [stored_blocks high_water fold_right];lia.
Qed.

Definition stack_bound E h g bs cl ca :=
  end_after E hypotheses
    (end_after E binders (high_water (header_region h :: header_region g :: bs)) cl) ca.

Theorem stacks_fit : forall E s u pl pa G H cl ca h g bs m,
  together E s u (stacks pl pa G H cl ca) ->
  disjoint (header_region h :: header_region g :: bs) ->
  stack_bound E h g bs cl ca <= size_max ->
  exists image, project_stacks E (memory s) G H cl ca h g bs m = Some image /\
    high_water (stack_blocks image) <= stack_bound E h g bs cl ca.
Proof.
  intros * [Together Unique] D Last. unfold stack_bound in Last.
  pose proof (Together 0%nat (Buffer pl binders (types_of G) cl) eq_refl) as L.
  pose proof (Together 2%nat (Buffer pa hypotheses (assumptions_of H) ca) eq_refl) as R.
  pose proof (Z.le_trans _ _ _ (floor_to_end E hypotheses _ ca) Last) as First.
  destruct (placeable_buffer E binders 0 pl s u (types_of G) cl h (header_region g :: bs)
    _ L D (Z.le_refl _) First) as (d & p & blocks & Pick & Eq & Valid & Early).
  rewrite Eq in Valid, Early.
  pose proof (reserve_second_header _ _ _ _ _ _ _ _ Valid) as Dis.
  rewrite <- swap_watermark in Early.
  destruct (placeable_buffer E hypotheses 2 pa s u (assumptions_of H) ca g _ _ R Dis Early Last)
    as (f & q & all & Chosen & Used & Good & High).
  unfold project_stacks. rewrite Pick, Chosen. eexists. split;[reflexivity|exact High].
Qed.
