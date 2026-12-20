From Stdlib Require Import Permutation List ZArith Bool Lia.
From CppL Require Import Syntax NativeExecution NativeCxxPlatform NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract NativeX86Containers NativeX86Wide NativeX86Linear NativeWideFrame.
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
From CppL Require Import NativeKernelBufferStackRoom NativeKernelBufferStackAccess NativeKernelContainerOffsets.
Import ListNotations.
Local Open Scope Z_scope.

Definition captured_stacks G H cl ca h g image :=
  header_fields (stack_words image) h binder_fields =
    Some (local_start image, Z.of_nat (length (types_of G)), Z.of_nat cl) /\
  header_fields (stack_words image) g assumption_fields =
    Some (premise_start image, Z.of_nat (length (assumptions_of H)), Z.of_nat ca).

Theorem read_headers : forall E M G H cl ca h g bs image,
  stacks_resident E M G H cl ca h g bs image ->
  captured_stacks G H cl ca h g image.
Proof.
  intros * [(_ & _ & _ & _ & L) [(_ & _ & _ & _ & R) _]]. split.
  - apply (proj2 (header_layout_exact binder_fields _ _ _ _ _ (or_introl eq_refl))). exact L.
  - apply (proj2 (header_layout_exact assumption_fields _ _ _ _ _ (or_intror (or_introl eq_refl)))). exact R.
Qed.

Definition stack_capacity_result E M G H cl ca :=
  forall h g bs m,
    header_fits h -> header_fits g -> disjoint (header_region h :: header_region g :: bs) ->
    data_words m -> stack_bound E h g bs cl ca <= size_max ->
    exists image, project_stacks E M G H cl ca h g bs m = Some image /\
      high_water (stack_blocks image) <= stack_bound E h g bs cl ca /\
      stacks_resident E M G H cl ca h g bs image /\
      captured_stacks G H cl ca h g image /\ stack_access E M G H cl ca h g bs image.

Theorem capacity_result : forall E s u pl pa G H cl ca,
  together E s u (stacks pl pa G H cl ca) ->
  stack_capacity_result E (memory s) G H cl ca.
Proof.
  intros * Together h g bs m FH FG D W Last.
  destruct (stacks_fit _ _ _ _ _ _ _ _ _ _ _ _ m Together D Last) as (image & Build & High).
  destruct (checked_projection _ _ _ _ _ _ _ _ _ Together h g bs m image FH FG D W Build)
    as [Both Access].
  exists image. exact (conj Build (conj High (conj Both
    (conj (read_headers _ _ _ _ _ _ _ _ _ _ Both) Access)))).
Qed.

Theorem initial_capacity : forall E ds L G H pc pd pl pa V next,
  proof_state ds L G H pc pd pl pa V next ->
  fits_storage E binders (length G) -> fits_storage E hypotheses (length H) ->
  stack_capacity_result E (stack_heap G H) G H (length G) (length H).
Proof.
  intros * ProofState LG LH.
  exact (capacity_result E _ _ pl pa G H (length G) (length H)
    (stack_representation E ds L G H pc pd pl pa V next ProofState LG LH)).
Qed.
