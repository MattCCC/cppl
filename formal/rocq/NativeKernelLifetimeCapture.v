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
Import ListNotations.
Local Open Scope nat_scope.


Record lifetime_capture := LifetimeCapture {
  request_call : call;
  call_outcome : outcome state rv;
  owner_objects : list value;
  owner_indices : list nat;
  owner_bytes : list (list Z);
  before_trace : list lifetime_event;
  inside_trace : list lifetime_event
}.

Definition after_trace x := before_trace x ++ inside_trace x.
Definition request_result x : invocation := (request_call x,call_outcome x).

Definition trace_ready x :=
  (exists extra, lifetime_inputs (request_call x) (owner_objects x) (before_trace x)
      (owner_indices x) (owner_bytes x) extra) /\
  Forall (retains (owner_indices x)) (inside_trace x).

Definition capture_numbers x :=
  match label_owners (before_trace x) (owner_indices x),
    translate_trace (strip_origins (before_trace x)) (inside_trace x) with
  | Some (events,ids),Some updates =>
      Some (Capture (request_call x) (call_outcome x) (owner_objects x)
        ids (owner_bytes x) events updates)
  | _,_ => None
  end.

Theorem capture_parts : forall x y, capture_numbers x = Some y <->
  label_owners (before_trace x) (owner_indices x) = Some (entry_events y,caller_ids y) /\
  translate_trace (strip_origins (before_trace x)) (inside_trace x) = Some (during_call y) /\
  request_call x = called y /\ call_outcome x = completed y /\
  owner_objects x = caller_objects y /\ owner_bytes x = caller_bytes y.
Proof.
  intros x [c o objs ids bytes entry inside]. unfold capture_numbers.
  cbn [entry_events caller_ids during_call called completed caller_objects caller_bytes].
  split.
  - destruct (label_owners _ _) as [[events keys]|];[|discriminate].
    destruct (translate_trace _ _) as [updates|];[|discriminate].
    intros Eq. injection Eq as <- <- <- <- <- <- <-. repeat split.
  - intros (A & B & C & D & E & F). now rewrite A,B,C,D,E,F.
Qed.

Theorem numbered_result : forall x y, capture_numbers x = Some y ->
  request_result x = erased_capture y.
Proof.
  intros * Step. apply capture_parts in Step as (_ & _ & C & D & _).
  unfold request_result,erased_capture. now rewrite C,D.
Qed.

Theorem numbered_begin : forall x y, capture_numbers x = Some y ->
  exists h, audit_lifetimes (before_trace x) = Some (entry_events y,h).
Proof.
  intros * Step. apply capture_parts in Step as [Labels _].
  exact (proj1 (proj1 (label_parts _ _ _ _) Labels)).
Qed.

Theorem numbered_end : forall x y, capture_numbers x = Some y ->
  forall end_log h, audit_lifetimes (after_trace x) = Some (end_log,h) ->
  end_log = exit_events y.
Proof.
  intros * Step end_log h Valid.
  destruct (numbered_begin _ _ Step) as (mid & First).
  apply capture_parts in Step as (_ & During & _).
  destruct (proj1 (lifetime_extension _ _ _ First (inside_trace x) _ _) Valid) as (updates & -> & End).
  apply lifetimes_exact in End as [Tail _]. rewrite During in Tail.
  injection Tail as <-. reflexivity.
Qed.

Theorem numbered_ready : forall x y, capture_numbers x = Some y ->
  (trace_ready x <-> capture_ready y).
Proof.
  intros * Step. apply capture_parts in Step as (Label & During & C & D & E & F).
  pose proof (proj2 (proj1 (label_parts _ _ _ _) Label)) as Keys.
  unfold trace_ready,capture_ready. rewrite (retained_trace _ _ _ During _ _ Keys),C,E,F.
  split.
  - intros [[extra Inputs] Keep]. split;[|assumption].
    apply lifetime_inputs_exact in Inputs as (log & ids & More & Record).
    rewrite Label in More. injection More as <- <-. now exists extra.
  - intros [[extra Record] Keep]. split;[|assumption].
    exists extra. apply lifetime_inputs_exact. now exists (entry_events y),(caller_ids y).
Qed.

Theorem trace_numberable : forall x, trace_ready x ->
  forall events h, audit_lifetimes (after_trace x) = Some (events,h) ->
  exists y, capture_numbers x = Some y.
Proof.
  intros * [[extra Inputs] _] events h Valid.
  apply lifetime_inputs_exact in Inputs as (log & ids & Label & _).
  destruct (proj1 (proj1 (label_parts _ _ _ _) Label)) as (mid & First).
  destruct (proj1 (lifetime_extension _ _ _ First (inside_trace x) _ _) Valid) as (tail & _ & End).
  apply lifetimes_exact in End as [Updates _].
  unfold capture_numbers. rewrite Label,Updates. eexists. reflexivity.
Qed.
