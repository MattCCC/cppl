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
From CppL Require Import NativeKernelBufferProjection NativeKernelTableLiveBlocks.
Import ListNotations.
Local Open Scope Z_scope.

Definition revised_words im w :=
  StacksImage (local_data im) (local_start im) (premise_data im) (premise_start im)
    (stack_blocks im) w.

Definition keeps_blocks (m n : bank) bs :=
  forall b, In b bs -> forall a, contains_byte b a -> n a = m a.

Theorem resident_frame : forall E t M a data xs cap h p bs m n,
  resident_buffer E t M a data xs cap h p bs m -> data_words n ->
  (forall addr, contains_byte (header_region h) addr -> n addr = m addr) ->
  resident_buffer E t M a data xs cap h p bs n.
Proof.
  intros * (H & Head & Array & W & View) Words Keep.
  split;[exact H|]. split;[exact Head|]. split;[exact Array|]. split;[exact Words|].
  destruct (header_offsets _ Head) as (P & S & C & _).
  unfold contains_byte in Keep. cbn [header_region NativeCxxRepresentation.base extent] in Keep.
  unfold header_image in *. rewrite P,S,C in View |- *.
  rewrite (Keep (h+8) ltac:(lia)), (Keep (h+16) ltac:(lia)), (Keep (h+24) ltac:(lia)).
  exact View.
Qed.

Theorem stack_members : forall E M G H cl ca h g bs im,
  stacks_resident E M G H cl ca h g bs im ->
  In (header_region h) (stack_blocks im) /\ In (header_region g) (stack_blocks im) /\
  (forall b, In b bs -> In b (stack_blocks im)) /\
  (forall i, local_data im = Some i ->
    In (array_region E binders (local_start im) cl) (stack_blocks im)) /\
  (forall i, premise_data im = Some i ->
    In (array_region E hypotheses (premise_start im) ca) (stack_blocks im)).
Proof.
  intros * (_ & _ & Ledger & _). rewrite Ledger.
  destruct (ledger_contains E hypotheses g (premise_data im) ca
    (stored_blocks E binders h (local_data im) cl bs (local_start im)) (premise_start im))
    as (GIn & Second & RA).
  destruct (ledger_contains E binders h (local_data im) cl bs (local_start im))
    as (HIn & First & LA).
  split;[exact (Second _ HIn)|]. split;[exact GIn|].
  split;[intros b I;exact (Second _ (First b I))|].
  split;[intros i Eq;exact (Second _ (LA i Eq))|exact RA].
Qed.

Theorem stack_memory_frame : forall E M G H cl ca h g bs im n,
  stacks_resident E M G H cl ca h g bs im ->
  data_words n -> keeps_blocks (stack_words im) n (stack_blocks im) ->
  stacks_resident E M G H cl ca h g bs (revised_words im n).
Proof.
  intros * Live W Keep.
  destruct (stack_members _ _ _ _ _ _ _ _ _ _ Live) as (L & R & _).
  destruct Live as (Left & Right & Rest). split.
  - exact (resident_frame _ _ _ _ _ _ _ _ _ _ _ _ Left W (Keep _ L)).
  - exact (conj (resident_frame _ _ _ _ _ _ _ _ _ _ _ _ Right W (Keep _ R)) Rest).
Qed.

Theorem stack_contents_frame : forall E M G H cl ca h g bs im n,
  stacks_resident E M G H cl ca h g bs im ->
  keeps_blocks (stack_words im) n (stack_blocks im) ->
  (forall b, local_data im = Some b ->
    forall a, local_start im <= a < element_at E binders (local_start im) cl ->
      n a = stack_words im a) /\
  (forall b, premise_data im = Some b ->
    forall a, premise_start im <= a < element_at E hypotheses (premise_start im) ca ->
      n a = stack_words im a).
Proof.
  intros * Live Keep. destruct (stack_members _ _ _ _ _ _ _ _ _ _ Live) as (_ & _ & _ & L & R).
  split;intros b Eq addr Bound;[exact (Keep _ (L b Eq) addr Bound)|exact (Keep _ (R b Eq) addr Bound)].
Qed.
