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
From CppL Require Import NativeKernelTrees NativeKernelInterface NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend.
From CppL Require Import NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence.
From CppL Require Import NativeKernelFrameBufferCopy NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers.
From CppL Require Import NativeKernelFrameBufferDescent.
From CppL Require Import NativeKernelBufferStacks NativeKernelFrameBufferReturn NativeKernelBufferStackAccess NativeKernelBufferProjection.
From CppL Require Import NativeKernelStackBacking.
From CppL Require Import NativeKernelStackImage NativeKernelBufferStackRoom NativeKernelBufferLedger NativeKernelBufferStackAccess.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition retained_buffers E s v G G' H cl ca :=
  forall h g bs m,
    header_fits h -> header_fits g -> disjoint (header_region h :: header_region g :: bs) ->
    data_words m -> (stack_bound E h g bs cl ca <= size_max)%Z ->
    exists old new,
      project_stacks E (memory s) G H cl ca h g bs m = Some old /\
      project_stacks E (memory v) G' H cl ca h g bs m = Some new /\
      stable_image h old new /\
      stacks_resident E (memory s) G H cl ca h g bs old /\
      stacks_resident E (memory v) G' H cl ca h g bs new /\
      stack_access E (memory s) G H cl ca h g bs old /\
      stack_access E (memory v) G' H cl ca h g bs new.

Theorem preserve_placement : forall E s u v w pl pa G G' H cl ca,
  stacks_at E s u pl pa G H cl ca -> stacks_at E v w pl pa G' H cl ca ->
  same_backing (memory s) (memory v) -> retained_buffers E s v G G' H cl ca.
Proof.
  intros * Before After Same h g bs m FH FG D W Last.
  destruct (capacity_result E s u pl pa G H cl ca Before h g bs m FH FG D W Last)
    as (old & Build & High & First & Headers & Access).
  destruct (projection_stable E _ _ G G' H cl ca h g bs m old Same Build) as (new & Next & Kept).
  destruct (checked_projection E v w pl pa G' H cl ca After h g bs m new FH FG D W Next)
    as [Second Rights].
  exists old,new. exact (conj Build (conj Next (conj Kept
    (conj First (conj Second (conj Access Rights)))))).
Qed.

Theorem retained_local_size : forall E M N G G' H cl ca h g bs old new,
  stacks_resident E M G H cl ca h g bs old ->
  stacks_resident E N G' H cl ca h g bs new ->
  stack_words old (offset h 16) = Z.of_nat (length G) /\
  stack_words new (offset h 16) = Z.of_nat (length G').
Proof.
  intros * [[_ [_ [_ [_ [_ [S _]]]]]] _] [[_ [_ [_ [_ [_ [T _]]]]]] _].
  unfold types_of in S,T. rewrite length_map, length_rev in S,T. exact (conj S T).
Qed.

Theorem read_after_pop : forall E M G H cl ca h g bs im i,
  stacks_resident E M G H cl ca h g bs im ->
  length G <= i ->
  checked_slot E binders (stack_words im) h i = None /\
  read_live E binders (local_start im) (types_of G)
    (element_at E binders (local_start im) i) = None.
Proof.
  intros * [R _] B. assert (L : length (types_of G) <= i).
  { unfold types_of. now rewrite length_map, length_rev. }
  split;[exact (proj2 (checked_slot_invalid _ _ _ _ _ _ _ _ _ _ _ i R) L)|].
  rewrite read_at_slot. apply nth_error_None. exact L.
Qed.
