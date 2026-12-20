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
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Both the storage identity in the heap and its native address remain
   fixed. Only the count of live locals may change. *)
Definition stable_image h old new :=
  local_data new = local_data old /\ local_start new = local_start old /\
  premise_data new = premise_data old /\ premise_start new = premise_start old /\
  stack_blocks new = stack_blocks old /\
  forall a, a <> (h+16)%Z -> stack_words new a = stack_words old a.

Theorem count_only : forall m h p size size' cap a,
  a <> (h+16)%Z -> header_set m h p size' cap a = header_set m h p size cap a.
Proof.
  intros * Ne. unfold header_set, NativeX86Wide.put.
  destruct (Z.eqb_spec a (h+16)%Z);[contradiction|reflexivity].
Qed.

Theorem other_header : forall (m n : bank) h p len cap a,
  m a = n a -> header_set m h p len cap a = header_set n h p len cap a.
Proof. intros * Same. unfold header_set, NativeX86Wide.put. now rewrite Same. Qed.

Theorem projection_stable : forall E M N G G' H cl ca h g bs m image,
  same_backing M N -> project_stacks E M G H cl ca h g bs m = Some image ->
  exists next_image, project_stacks E N G' H cl ca h g bs m = Some next_image /\
    stable_image h image next_image.
Proof.
  intros * [L R] Build. unfold project_stacks, place_buffer in *.
  rewrite L,R.
  destruct (array_number M 0) as [d|];[|discriminate Build].
  destruct (place_array E binders h d _ _) as [p|];[|discriminate Build].
  destruct (array_number M 2) as [f|];[|discriminate Build].
  cbn [option_map] in Build |- *.
  destruct (place_array E hypotheses g f _ _) as [q|];[|discriminate Build].
  injection Build as <-. eexists. split;[reflexivity|].
  repeat split. intros a Ne. apply other_header. now apply count_only.
Qed.

Theorem stable_headers : forall h g old new,
  header_fits h -> header_fits g -> headers_apart h g -> stable_image h old new ->
  stack_words new (offset h 8) = stack_words old (offset h 8) /\
  stack_words new (offset h 24) = stack_words old (offset h 24) /\
  (forall i, (0 <= i < 32)%Z -> stack_words new (g+i)%Z = stack_words old (g+i)%Z).
Proof.
  intros * Head Other Apart (_ & _ & _ & _ & _ & Same).
  destruct (header_offsets _ Head) as (P & S & C & _). rewrite P,C.
  unfold headers_apart in Apart. split;[apply Same;lia|].
  split;[apply Same;lia|intros i I;apply Same;lia].
Qed.
