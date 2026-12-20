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
Import ListNotations.
Local Open Scope Z_scope.

Definition physical_access E t M (a : nat) data xs cap h p bs m :=
  forall i, NativeCxxHeapLogic.word i ->
    ((i < length xs)%nat -> exists b addr, safe_slot E t M data xs cap h p bs m i b addr) /\
    (checked_slot E t m h i = None <-> (length xs <= i)%nat) /\
    forall n, below n M ->
    wp (frame_run E t (object_size E t) fb_index [RLoc (at_cell a);RVal (VSize i)])
      (fun s r => s = State M (S n) /\ exists b addr, r = RLoc (slot b i) /\
         safe_slot E t M data xs cap h p bs m i b addr)
      (fun s e => s = State M (S n) /\ e = OtherException /\ checked_slot E t m h i = None)
      (State M n).

Theorem access_all : forall E t M a data xs cap h p bs m,
  resident_buffer E t M a data xs cap h p bs m ->
  physical_access E t M a data xs cap h p bs m.
Proof.
  intros * Resident i W. split;[exact (resident_access _ _ _ _ _ _ _ _ _ _ _ i Resident)|].
  split;[exact (checked_slot_invalid _ _ _ _ _ _ _ _ _ _ _ i Resident)|].
  intros n Below. exact (resident_index _ _ _ _ _ _ _ _ _ _ _ _ _ Resident Below W).
Qed.

Definition stack_access E M G H cl ca h g bs image :=
  let d := local_data image in let p := local_start image in
  let f := premise_data image in let q := premise_start image in
  let w := stack_words image in let live := stored_blocks E binders h d cl bs p in
  physical_access E binders M 0 d (types_of G) cl h p (header_region g :: bs) w /\
  physical_access E hypotheses M 2 f (assumptions_of H) ca g q live w.

Theorem both_stacks_safe : forall E M G H cl ca h g bs image,
  stacks_resident E M G H cl ca h g bs image -> stack_access E M G H cl ca h g bs image.
Proof.
  intros * [L [R _]].
  exact (conj (access_all _ _ _ _ _ _ _ _ _ _ _ L) (access_all _ _ _ _ _ _ _ _ _ _ _ R)).
Qed.

Definition stack_projection E M G H cl ca :=
  forall h g bs m image,
    header_fits h -> header_fits g -> disjoint (header_region h :: header_region g :: bs) ->
    data_words m -> project_stacks E M G H cl ca h g bs m = Some image ->
    stacks_resident E M G H cl ca h g bs image /\ stack_access E M G H cl ca h g bs image.

Theorem checked_projection : forall E s u pl pa G H cl ca,
  together E s u (stacks pl pa G H cl ca) ->
  stack_projection E (memory s) G H cl ca.
Proof.
  intros * Together h g bs m image FH FG D W Build.
  destruct (projected_stacks _ _ _ _ _ _ _ _ _ _ _ _ _ _ Together FH FG D W Build) as [R _].
  exact (conj R (both_stacks_safe _ _ _ _ _ _ _ _ _ _ R)).
Qed.
