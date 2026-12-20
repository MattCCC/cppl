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
From CppL Require Import NativeKernelLifetimeSeries NativeKernelCaptureOrigin.
Import ListNotations.
Local Open Scope nat_scope.


Theorem original_calls : forall s events ys t end_log, recorded_calls s events ys t end_log ->
  forall final h, audit_lifetimes final = Some (end_log,h) ->
  forall past start, audit_lifetimes past = Some (events,start) ->
  exists xs, Forall2 matches_capture xs ys /\ lifetime_calls s past xs t final.
Proof.
  intros * Run. induction Run as [s events t end_log Past Prefix|
    s events y ys t end_log Past Prefix Ready Checked Tail IH];
    intros final h Valid before_log start Begin.
  - exists []. split;[constructor|]. constructor;[assumption|].
    exact (proj2 (raw_numbered_prefix _ _ _ Begin _ _ _ Valid) Prefix).
  - destruct (numberable_in_history _ Ready _ _ (proj1 (common_log _ _ _ _ _ Tail))
      (proj2 (lifetime_projection _ _ _ Valid))) as (x & Step & Setup & mid & After).
    destruct (IH _ _ Valid _ _ After) as (xs & Pairs & Runs).
    destruct (numbered_begin _ _ Step) as (entry & First).
    destruct (proj1 (capture_parts _ _) Step) as (_ & _ & Call & Result & _).
    rewrite <- Call in Past,Checked,Runs. rewrite <- Result in Checked,Runs.
    exists (x::xs). split;[now constructor|]. constructor.
    + exact Past.
    + exact (proj2 (raw_numbered_prefix _ _ _ Begin _ _ _ First) Prefix).
    + exact Setup.
    + exact Checked.
    + exact Runs.
Qed.

Theorem unique_originals : forall xs ys, Forall2 matches_capture xs ys ->
  forall other, Forall2 matches_capture other ys -> xs = other.
Proof.
  intros * Matched. induction Matched;intros other Alt.
  - now inversion Alt.
  - inversion Alt;subst. f_equal.
    + eapply unique_capture_source;[exact H|eassumption].
    + now apply IHMatched.
Qed.

Theorem unique_numbering : forall xs ys, Forall2 matches_capture xs ys ->
  forall other, Forall2 matches_capture xs other -> ys = other.
Proof.
  intros * Matched. induction Matched;intros other Alt.
  - now inversion Alt.
  - inversion Alt;subst. f_equal.
    + unfold matches_capture in *. congruence.
    + now apply IHMatched.
Qed.

Theorem matching_histories : forall s past events start final end_log h t xs ys,
  audit_lifetimes past = Some (events,start) ->
  audit_lifetimes final = Some (end_log,h) ->
  Forall2 matches_capture xs ys ->
  (lifetime_calls s past xs t final <-> recorded_calls s events ys t end_log).
Proof.
  intros * Begin End Match. split.
  - intros Calls. destruct (numbered_calls _ _ _ _ _ Calls _ _ End _ _ Begin)
      as (other & Pairs & Trace).
    now rewrite (unique_numbering _ _ Match _ Pairs).
  - intros Records. destruct (original_calls _ _ _ _ _ Records _ _ End _ _ Begin)
      as (other & Pairs & Trace).
    now rewrite (unique_originals _ _ Match _ Pairs).
Qed.

Theorem public_history_complete : forall n ys t events h,
  recorded_calls (State [] n) [] ys t events -> audit_events events = Some h ->
  exists final xs, audit_lifetimes final = Some (events,h) /\
    Forall2 matches_capture xs ys /\ lifetime_calls (State [] n) [] xs t final /\
    map request_result xs = map erased_capture ys.
Proof.
  intros * Records Run. destruct (lifetime_unique _ _ Run) as (final & Valid & _).
  destruct (original_calls _ _ _ _ _ Records _ _ Valid [] initial_arena eq_refl)
    as (xs & Pairs & Calls).
  exists final,xs. exact (conj Valid (conj Pairs (conj Calls (matches_invocations _ _ Pairs)))).
Qed.
