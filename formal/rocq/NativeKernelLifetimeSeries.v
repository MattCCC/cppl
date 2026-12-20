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


Inductive lifetime_calls : state -> list lifetime_event -> list lifetime_capture ->
  state -> list lifetime_event -> Prop :=
| LifetimeStop s past t final :
    history s t -> is_prefix past final ->
    lifetime_calls s past [] t final
| LifetimeNext s past x tail t final :
    history s (before (request_call x)) -> is_prefix past (before_trace x) ->
    trace_ready x -> checked_run (request_call x) (call_outcome x) ->
    lifetime_calls (exit_state (before (request_call x)) (call_outcome x)) (after_trace x) tail t final ->
    lifetime_calls s past (x::tail) t final.

Definition matches_capture x y := capture_numbers x = Some y.

Theorem common_trace : forall s past xs t final, lifetime_calls s past xs t final ->
  is_prefix past final /\
  Forall (fun x => trace_ready x /\ is_prefix (after_trace x) final) xs.
Proof.
  intros * Run. induction Run as [s past t final H P|
    s past x xs t final H P Ready Checked Tail [Extension Good]].
  - split;[assumption|constructor].
  - split.
    + eapply prefix_transitive;[exact P|].
      eapply prefix_transitive;[|exact Extension]. now exists (inside_trace x).
    + constructor;[now split|assumption].
Qed.

Theorem matches_invocations : forall xs ys, Forall2 matches_capture xs ys ->
  map request_result xs = map erased_capture ys.
Proof.
  intros * Matches. induction Matches;[reflexivity|]. cbn [map].
  now rewrite (numbered_result _ _ H),IHMatches.
Qed.

Theorem numbered_calls : forall s past xs t final, lifetime_calls s past xs t final ->
  forall end_log h, audit_lifetimes final = Some (end_log,h) ->
  forall events start, audit_lifetimes past = Some (events,start) ->
  exists ys, Forall2 matches_capture xs ys /\ recorded_calls s events ys t end_log.
Proof.
  intros * Run. induction Run as [s past t final Past Prefix|
    s past x xs t final Past Prefix Ready Checked Tail IH];
    intros end_log h Valid events start Begin.
  - exists []. split;[constructor|]. constructor;[assumption|].
    exact (proj1 (raw_numbered_prefix _ _ _ Begin _ _ _ Valid) Prefix).
  - destruct (lifetime_earlier _ _ _ Valid _ (proj1 (common_trace _ _ _ _ _ Tail)))
      as (end_events & mid & After & _).
    destruct (trace_numberable _ Ready _ _ After) as (y & Translate).
    pose proof (numbered_end _ _ Translate _ _ After) as End. subst end_events.
    destruct (numbered_begin _ _ Translate) as (entry & First).
    destruct (IH _ _ Valid _ _ After) as (ys & Pairs & Runs).
    destruct (proj1 (capture_parts _ _) Translate) as (_ & _ & Call & Result & _).
    rewrite Call in Past,Checked,Runs. rewrite Result in Checked,Runs.
    exists (y::ys). split;[now constructor|]. constructor.
    + exact Past.
    + exact (proj1 (raw_numbered_prefix _ _ _ Begin _ _ _ First) Prefix).
    + exact (proj1 (numbered_ready _ _ Translate) Ready).
    + exact Checked.
    + exact Runs.
Qed.

Theorem lifetime_observations : forall s past xs t final, lifetime_calls s past xs t final ->
  forall end_log h, audit_lifetimes final = Some (end_log,h) ->
  observations s (map request_result xs) t.
Proof.
  intros * Run end_log h Valid.
  destruct (lifetime_earlier _ _ _ Valid _ (proj1 (common_trace _ _ _ _ _ Run)))
    as (events & start & First & _).
  destruct (numbered_calls _ _ _ _ _ Run _ _ Valid _ _ First) as (ys & Match & Calls).
  rewrite (matches_invocations _ _ Match).
  exact (recorded_observations _ _ _ _ _ Calls).
Qed.
