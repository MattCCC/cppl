From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay
  NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxLogic NativeCxxRepresentation
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelUniversalPublication NativeKernelLiveEntry NativeKernelLivePublication
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners NativeKernelMemoryEntry
  NativeKernelPublicHistory NativeKernelMemoryImage NativeKernelImageStorage NativeKernelRepresentation NativeKernelObservedInputs NativeKernelImagePublication NativeKernelAllocationTickets NativeKernelAllocationState
  NativeKernelAllocationLog NativeKernelAllocationCoverage NativeKernelAllocationImage
  NativeKernelAllocationFrame NativeKernelAllocationSnapshot NativeKernelAllocationPublication NativeKernelRecordedCalls.
From CppL Require Import NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources NativeKernelTracePressure.
From CppL Require Import NativeKernelGrantOwnership NativeKernelImageClearance NativeKernelOwnerStorage NativeKernelAllocationRetirement.
From CppL Require Import NativeKernelAllocationReconcile NativeKernelUniqueBase NativeKernelAddressEvent NativeKernelAddressLog.
From CppL Require Import NativeKernelDistinctBase NativeKernelNumberRecovery NativeKernelNumberStream NativeKernelGrantOrdinal.
From CppL Require Import NativeKernelGrantPosition NativeKernelGrantOccurrence NativeKernelAddressReuse NativeKernelOriginList.
From CppL Require Import NativeKernelOwnerOrigins NativeKernelLiveOrigin NativeKernelImageContinuation NativeKernelImagePositions.
From CppL Require Import NativeKernelReleaseOrigin NativeKernelTaggedTrace NativeKernelTagCompleteness NativeKernelLifetimeAudit.
From CppL Require Import NativeKernelAuditPositions NativeKernelAddressImage.
From CppL Require Import NativeKernelLifetimeSource NativeKernelRecordedPublication NativeKernelLifetimeImage.
From CppL Require Import NativeKernelOriginProtection NativeKernelLifetimeEntry NativeKernelLifetimePrefixes.
From CppL Require Import NativeKernelLifetimeCapture.
Import ListNotations.
Local Open Scope nat_scope.


Theorem unique_capture_source : forall x y z,
  capture_numbers x = Some z -> capture_numbers y = Some z -> x = y.
Proof.
  intros * One Two.
  apply capture_parts in One as (A & B & C & D & E & F).
  apply capture_parts in Two as (G & H & I & J & K & L).
  destruct (labeled_unique _ _ _ _ _ _ A G) as [Trace Positions].
  rewrite Trace in B.
  pose proof (translated_injective _ _ _ _ B H) as During.
  destruct x as [c d e f g k m], y as [o p q r s t u]. cbn [before_trace owner_indices inside_trace request_call call_outcome
    owner_objects owner_bytes] in *. congruence.
Qed.

Theorem raw_exit_checked : forall x y, capture_numbers x = Some y ->
  forall last, audit_events (exit_events y) = Some last ->
    audit_lifetimes (after_trace x) = Some (exit_events y,last).
Proof.
  intros * Step last Run.
  destruct (numbered_begin _ _ Step) as (h & First).
  apply lifetimes_exact in First as [Names _].
  apply capture_parts in Step as (_ & Inside & _).
  apply lifetimes_exact. split;[|assumption].
  exact (translate_append _ _ _ Names _ _ Inside).
Qed.

Theorem capture_origin : forall y, capture_ready y ->
  forall last, audit_events (exit_events y) = Some last ->
  exists x, capture_numbers x = Some y /\ trace_ready x /\
    audit_lifetimes (after_trace x) = Some (exit_events y,last).
Proof.
  intros [c o objs ids bytes entry inside] Ready last Run.
  destruct Ready as [[extra Inputs] Keep].
  destruct (lift_recorded_inputs _ _ _ _ _ _ Inputs)
    as (past & positions & Label & Unique & Setup).
  destruct (proj1 (proj1 (label_parts _ _ _ _) Label)) as (h & First).
  destruct (lifetime_unique _ _ Run) as (full & Last & _).
  destruct (lifetime_suffix _ _ _ First full inside last Last) as (more & Eq & End).
  apply lifetimes_exact in End as [Tags _].
  set (x := LifetimeCapture c o objs positions bytes past more).
  assert (Translate : capture_numbers x = Some (Capture c o objs ids bytes entry inside)).
  { unfold x,capture_numbers. cbn [before_trace owner_indices inside_trace request_call call_outcome
      owner_objects owner_bytes]. now rewrite Label,Tags. }
  exists x. split;[assumption|]. split.
  - apply (proj2 (numbered_ready _ _ Translate)). split;[now exists extra|assumption].
  - exact (raw_exit_checked _ _ Translate last Run).
Qed.

Theorem capture_positions_unique : forall y, capture_ready y ->
  forall last, audit_events (exit_events y) = Some last ->
  exists! x, capture_numbers x = Some y.
Proof.
  intros * Ready last Run. destruct (capture_origin _ Ready _ Run) as (x & Step & _).
  exists x. split;[assumption|]. intros other Found. exact (unique_capture_source _ _ _ Step Found).
Qed.

Theorem numberable_in_history : forall y, capture_ready y ->
  forall final h, is_prefix (exit_events y) final -> audit_events final = Some h ->
  exists x, capture_numbers x = Some y /\ trace_ready x /\
    exists last, audit_lifetimes (after_trace x) = Some (exit_events y,last).
Proof.
  intros * Ready final h Inside Run.
  destruct (prefix_audited _ _ _ Inside Run) as (last & Valid).
  destruct (capture_origin _ Ready _ Valid) as (x & Found & Setup & Exit).
  exists x. split;[assumption|]. split;[assumption|]. now exists last.
Qed.
