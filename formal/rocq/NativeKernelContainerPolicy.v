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
From CppL Require Import NativeKernelStackPublication NativeKernelStackCycle NativeKernelContainerProbe.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.


Definition prefix_probe E ts base state :=
  let P := fun s before =>
    container_probe E (memory s) (scope_after before []) [] (capacity_after before [] base) 0 in
  wp (source_layers E ts (input_slot 4))
    (fun s _ => P s ts)
    (fun s _ => exists before T rest, ts = before ++ T :: rest /\ P s before) state.

Theorem checkpoint_probe : forall E s u pl pa G H cl ca,
  stack_checkpoint E s u pl pa G H cl ca ->
  container_probe E (memory s) G H cl ca.
Proof. intros * [_ [Project Capacity]]. exact (run_probe _ _ _ _ _ _ Project Capacity). Qed.

Theorem stopped_probe : forall E pl pa ts cl p q Q n V m s d,
  stopped_with_storage E pl pa ts [] [] cl 0 p q Q n V m s d ->
  exists before T rest, ts = before ++ T :: rest /\
    container_probe E (memory s) (scope_after before []) [] (capacity_after before [] cl) 0.
Proof.
  intros * (_ & before & T & rest & es & W & Eq & _ & _ & _ & _ & Check & _).
  exists before,T,rest. exact (conj Eq (checkpoint_probe _ _ _ _ _ _ _ _ _ Check)).
Qed.

Theorem first_probe : forall E ds rev L ts Q e,
  in_place_policy E ds rev L ts Q e ->
  prefix_probe E ts 0 (State (fresh_source (quantified ts Q)) 5).
Proof.
  intros * Run. unfold in_place_policy in Run. unfold prefix_probe.
  eapply wp_mono;[exact Run| |].
  - intros s r (old & f & _ & _ & o & _ & Post).
    destruct o as [u z| | |];try contradiction.
    rewrite (proj1 (prefix_capacity ts)).
    exact (checkpoint_probe _ _ _ _ _ _ _ _ _ (proj1 (proj2 Post))).
  - intros s x Stopped. exact (stopped_probe _ _ _ _ _ _ _ _ _ _ _ _ _ Stopped).
Qed.

Theorem reused_probe : forall E ds L ctx l h q k lim V ts Q e,
  physical_reuse E ds L ctx l h q k lim V ts Q e ->
  let P := quantified ts Q in
  let cap := binder_peak (native_of_prop P) in
  prefix_probe E ts cap (State (spare_heap cap P) 5).
Proof.
  intros * Run P cap. unfold physical_reuse in Run. unfold prefix_probe.
  eapply wp_mono;[exact Run| |].
  - intros s r [_ (es & _ & _ & o & _ & Post)].
    destruct o as [u z| | |];try contradiction.
    assert (Size : capacity_after ts [] cap = cap).
    { apply Nat.max_l. exact (stack_length _ _ _ _ _ _ _ _ _ (proj1 Post)). }
    rewrite Size. exact (checkpoint_probe _ _ _ _ _ _ _ _ _ Post).
  - intros s x [Stopped _]. exact (stopped_probe _ _ _ _ _ _ _ _ _ _ _ _ _ Stopped).
Qed.

Definition probes_both_passes c ts Q :=
  let P := quantified ts Q in
  let cap := binder_peak (native_of_prop P) in
  prefix_probe (machine c) ts 0 (State (fresh_source P) 5) /\
  prefix_probe (machine c) ts cap (State (spare_heap cap P) 5).

Theorem handoff_probes : forall c ts Q e,
  in_place_policy (machine c) (definitions c) (revision c) (limits c) ts Q e ->
  physical_handoff c ts Q e -> probes_both_passes c ts Q.
Proof.
  intros * Policy Hand. split;[exact (first_probe _ _ _ _ _ _ _ Policy)|].
  destruct Hand as (N & l & w & ctx & q & k & lim & g & m & r & gl & ga & last & a &
    Params & Inspected & Early & Late & Val & Pass & Live & Checked & A & Replays & Reused).
  exact (reused_probe _ _ _ _ _ _ _ _ _ _ _ _ _ Reused).
Qed.
