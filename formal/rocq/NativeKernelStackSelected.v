From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Semantics Typing Certificate Checker Linear KernelFuel NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxFrames NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent
  NativeKernelFrameBufferReturn NativeKernelFrameBufferCheck NativeKernelEvidence
  NativeKernelPropositions NativeKernelCheckRefinement NativeKernelFrameBufferNested NativeKernelFrameBufferStart
  NativeKernelFrameBufferValidation NativeKernelFrameBufferPrefix NativeKernelRepresentation
  NativeKernelDepth KernelEntry NativeObligations NativeKernelSoundness NativeKernelAcceptance
  NativeKernelFrameBufferPublication NativeKernelFrameBufferPasses NativeKernelFrameBufferReuse NativeKernelFrameBufferSecond
  NativeKernelFrameBufferJoined NativeKernelAllocationAgreement NativeKernelFrameBufferChoice NativeKernelFrameBufferPolicy
  NativeKernelLogic NativeKernelValidation NativeKernelValidationSpace NativeKernelValidationPeak
  NativeKernelPublicBindings NativeKernelPublicTrace NativeKernelPublicExecution NativeKernelPublicSpace NativeKernelPublicFrames NativeCxxAllocationAgreement
  NativeKernelPublicReuse.
From CppL Require Import NativeKernelBufferPointers NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferSource NativeKernelBufferRange NativeKernelBufferHeader.
From CppL Require Import NativeKernelBufferResident NativeKernelBufferAccess NativeKernelBufferMapped NativeKernelBufferLedger.
From CppL Require Import NativeKernelBufferStacks NativeKernelBufferStackAccess NativeKernelBufferProjection NativeKernelStackBacking.
From CppL Require Import NativeKernelStackImage NativeKernelBufferStackRoom.
From CppL Require Import NativeKernelStackRetention NativeKernelStackUnwind NativeKernelPublicCapacity.
From CppL Require Import NativeKernelStackCheckpoint NativeKernelStackReturn.
From CppL Require Import NativeKernelStackNested.
From CppL Require Import NativeKernelStackSecond NativeKernelStackValidation NativeKernelStackReused NativeKernelStackPolicy.
From CppL Require Import NativeKernelStackPublication NativeKernelAllocationReplay NativeKernelUniversalPublication NativeKernelArgumentOwners NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelLivePublication NativeKernelMemoryEntry.
From CppL Require Import NativeCxxRepresentation.
From CppL Require Import NativeKernelStackGuards NativeKernelStackTruth NativeKernelMemoryImage NativeKernelImageStorage NativeKernelObservedInputs NativeKernelPublicStack.
From CppL Require Import NativeKernelLiveEntry NativeKernelInitializedQueries NativeKernelCombinedEntry NativeKernelStackFamily.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.



(* Recover the depth bound as well as the replayed certificate. The
   weaker public verdict alone does not carry the former. *)
Theorem selected_inputs : forall c linear pick tables traversal choices queries inner validate bind types t r v,
  supplied c ->
  ends (system_check linear pick tables traversal choices queries inner validate bind types c)
    (before c) (Returned t r) -> verdict_of r = Publishes v ->
  acceptance_inputs c v.
Proof.
  intros * (B & A & G & K & D & R1 & R2 & R3 & R4) [d Run] Verdict.
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  destruct (before c) as [M n]. cbn [memory next] in B.
  destruct (checked_entry (initialized_queries (machine c) queries validate types)
    (initialized_system (machine c) pick tables traversal choices inner linear bind types) (machine c)
    _ _ _ _ _ (revision c) _ (evidence c) _ M n
    (queries_at_zero (machine c) queries validate types (goal c))
    (system_at_zero _ _ _ _ _ _ _ _ _ _) B R1 R2 R3 R4 A G K D)
      as [o [[N More] Post]].
  pose proof (Run (Nat.max d N) (Nat.le_max_l _ _)) as Hit. unfold system_check in Hit.
  rewrite (More _ (Nat.le_max_r _ _)) in Hit. injection Hit as ->.
  destruct Post as [_ [_ [(val & Q & k & -> & Accepted & Goal & Decode & Good & Checked & Bound)|[z ->]]]];
    [|discriminate Verdict].
  rewrite (verdict_accepted _ _ _ _ _ Accepted) in Verdict. injection Verdict as <-.
  rewrite Goal in R2. exists Q,k. split;[reflexivity|]. split;[exact Goal|]. split.
  - exact (conj R1 (conj R4 (conj Bound (conj (proj1 (prop_fits_iff Q) R2) R3)))).
  - exact (conj Decode (conj Good Checked)).
Qed.

Theorem execution_inputs : forall c t r v,
  supplied c -> checked_run c (Returned t r) -> verdict_of r = Publishes v ->
  acceptance_inputs c v.
Proof.
  intros * Ready Done Pub.
  destruct Done as [d Hit|pick tables traversal choices queries inner validate bind types Hit
                    |linear pick tables traversal choices queries inner validate bind types Hit].
  - exact (proj2 (returned_guards _ _ _ _ Ready (proj1 (finished_entry _ _ Ready _ Hit)) Pub)).
  - exact (selected_inputs _ None _ _ _ _ _ _ _ _ _ _ _ _ Ready Hit Pub).
  - exact (selected_inputs _ (Some linear) _ _ _ _ _ _ _ _ _ _ _ _ Ready Hit Pub).
Qed.
