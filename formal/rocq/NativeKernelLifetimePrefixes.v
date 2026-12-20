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
Import ListNotations.
Local Open Scope nat_scope.


Theorem lifetime_encoding_unique : forall raw actions h other t,
  audit_lifetimes raw = Some (actions,h) ->
  audit_lifetimes other = Some (actions,t) -> raw = other /\ h = t.
Proof.
  intros * One Two. apply lifetime_audit in One,Two. destruct One,Two. split;congruence.
Qed.

Theorem raw_numbered_prefix : forall raw events h, audit_lifetimes raw = Some (events,h) ->
  forall end_log final last, audit_lifetimes end_log = Some (final,last) ->
  (is_prefix raw end_log <-> is_prefix events final).
Proof.
  intros * Before end_log final last After. split.
  - intros (tail & Eq). destruct (lifetime_cut _ _ _ After _ _ Eq) as (p & q & mid & Cut & Run & _).
    rewrite Before in Run. injection Run as <- <-. now exists q.
  - intros (updates & Eq). subst final.
    destruct (lifetime_head _ _ _ After (length events)) as (mid & First).
    rewrite firstn_app,firstn_all,Nat.sub_diag,app_nil_r in First.
    pose proof (proj1 (lifetime_encoding_unique _ _ _ _ _ Before First)) as Same.
    exists (skipn (length events) end_log). rewrite Same. now rewrite firstn_skipn.
Qed.

Theorem lifetime_suffix : forall raw events h, audit_lifetimes raw = Some (events,h) ->
  forall end_log updates last, audit_lifetimes end_log = Some (events ++ updates,last) ->
  exists more, end_log = raw ++ more /\
    replay_lifetimes h (strip_origins raw) more = Some (updates,last).
Proof.
  intros * Before end_log updates last After.
  destruct (proj2 (raw_numbered_prefix _ _ _ Before _ _ _ After) (ex_intro _ updates eq_refl))
    as (more & Eq). subst end_log. apply (lifetime_extension _ _ _ Before) in After as (xs & Cut & Hit).
  apply app_inv_head in Cut. subst xs. now exists more.
Qed.

Theorem lifetime_extendable : forall raw events h, audit_lifetimes raw = Some (events,h) ->
  forall updates last, replay_events h updates = Some last ->
    exists! more, audit_lifetimes (raw ++ more) = Some (events ++ updates,last).
Proof.
  intros * Before updates last Run.
  assert (Log : audit_events (events ++ updates) = Some last).
  { unfold audit_events. apply replay_split. exists h.
    exact (conj (proj2 (lifetime_projection _ _ _ Before)) Run). }
  destruct (lifetime_unique _ _ Log) as (end_log & After & Unique).
  destruct (lifetime_suffix _ _ _ Before _ _ _ After) as (more & Eq & Tail).
  exists more. split;[now rewrite <- Eq|]. intros other Valid.
  apply (app_inv_head raw). rewrite <- Eq. now apply Unique.
Qed.

Theorem get_lifetime_prefix : forall final h, audit_events final = Some h ->
  forall prefix, is_prefix prefix final ->
  exists raw mid, audit_lifetimes raw = Some (prefix,mid).
Proof.
  intros * Run prefix Sub.
  destruct (prefix_audited _ _ _ Sub Run) as (mid & Valid).
  destruct (lifetime_unique _ _ Valid) as (raw & Names & _).
  now exists raw,mid.
Qed.

Theorem lifetime_earlier : forall end_log final last,
  audit_lifetimes end_log = Some (final,last) ->
  forall raw, is_prefix raw end_log ->
    exists events h, audit_lifetimes raw = Some (events,h) /\ is_prefix events final.
Proof.
  intros * Run raw (tail & Eq).
  destruct (lifetime_cut _ _ _ Run _ _ Eq) as (p & q & mid & Cut & Left & _).
  exists p,mid. split;[assumption|]. now exists q.
Qed.

Theorem owner_labels_extend : forall raw positions events ids, label_owners raw positions = Some (events,ids) ->
  forall end_log final last, audit_lifetimes end_log = Some (final,last) ->
  is_prefix raw end_log -> label_owners end_log positions = Some (final,ids).
Proof.
  intros * Known end_log final last Run (more & Eq). apply label_parts in Known as [_ Keys].
  apply label_parts. split;[now exists last|].
  rewrite Eq. unfold strip_origins. rewrite map_app. now apply owner_extension.
Qed.
