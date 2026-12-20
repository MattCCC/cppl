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
From CppL Require Import NativeKernelOriginProtection.
Import ListNotations.
Local Open Scope nat_scope.


Definition lifetime_inputs c owners raw positions data extra :=
  inputs_at c owners (memory (before c)) /\
  exists im, lifetime_image (machine c) (low_byte_first c) kernel_underlying
    owners raw positions data = Some (im,extra).

Theorem lifetime_inputs_exact : forall c owners raw positions data extra,
  lifetime_inputs c owners raw positions data extra <->
    exists events ids, label_owners raw positions = Some (events,ids) /\
      recorded_inputs c owners events ids data extra.
Proof.
  intros. split.
  - intros [Inputs [im Read]]. apply lifetime_image_exact in Read as (events & ids & Label & Image).
    exists events,ids. split;[assumption|]. split;[assumption|]. now exists im.
  - intros (events & ids & Label & Inputs & im & Read).
    split;[assumption|]. exists im. apply lifetime_image_exact. now exists events,ids.
Qed.

Theorem lift_recorded_inputs : forall c owners events ids data extra,
  recorded_inputs c owners events ids data extra ->
  exists raw positions, label_owners raw positions = Some (events,ids) /\
    NoDup positions /\ lifetime_inputs c owners raw positions data extra.
Proof.
  intros * [Inputs [im Read]].
  destruct (lifetime_image_complete _ _ _ _ _ _ _ _ _ Read)
    as (raw & positions & Label & Unique & Image).
  exists raw,positions. split;[assumption|]. split;[assumption|].
  split;[assumption|]. now exists im.
Qed.

Theorem lifetime_entry : forall c owners raw positions data extra,
  lifetime_inputs c owners raw positions data extra ->
  exists im selected events h,
    observed_inputs c owners im /\ audit_lifetimes raw = Some (events,h) /\
    map fst selected = map (ordinal (strip_origins raw)) positions /\
    map snd selected = allocations im /\
    disjoint (allocations im ++ map snd extra) /\
    forall id b, In (id,b) (active h) <-> In (id,b) selected \/ In (id,b) extra.
Proof.
  intros * Run. apply lifetime_inputs_exact in Run as (events & ids & Found & Valid).
  apply label_parts in Found as [[h Check] Keys].
  destruct (recorded_entry _ _ _ _ _ _ Valid)
    as (im & selected & Read & Names & Layout & _ & Clear & Complete).
  exists im,selected,events,h. split;[assumption|]. split;[assumption|].
  split;[now rewrite <- (owner_ordinal _ _ _ Keys)|].
  split;[assumption|]. split;[assumption|]. intros id b.
  rewrite (surviving_grants _ _ (proj2 (lifetime_projection _ _ _ Check))). apply Complete.
Qed.

Theorem lifetime_execution : forall n owners raw positions data extra c,
  history (State [] n) (before c) -> lifetime_inputs c owners raw positions data extra ->
  (exists o, ends (public_entry c) (before c) o /\ public_exit c o) /\
  (forall p q r s u v x y z,
    exists o, ends (live_check p q r s u v x y z c) (before c) o /\ public_exit c o) /\
  forall o, checked_run c o ->
    public_exit c o /\ o <> Undefined /\ o <> Terminated /\
    advances_store (before c) (exit_state (before c) o) /\
    inputs_at c owners (memory (exit_state (before c) o)) /\
    (forall p, expired (before c) p -> expired (exit_state (before c) o) p) /\
    forall t r p, o = Returned t r -> verdict_of r = Publishes p -> publication c t r p.
Proof.
  intros * Past Run. apply lifetime_inputs_exact in Run as (events & ids & _ & Ready).
  exact (allocation_execution _ _ _ _ _ _ _ Past Ready).
Qed.

Theorem lifetime_acceptance : forall n owners raw positions data extra c depth t r p C,
  history (State [] n) (before c) -> lifetime_inputs c owners raw positions data extra ->
  public_entry c depth (before c) = Some (Returned t r) ->
  verdict_of r = Publishes p -> context_of (definitions c) C ->
  r = acceptance_value c /\ p = enc_prop (goal c) /\
  exists P k, goal c = native_of_prop P /\ evidence c = native_of_evid k /\
    (exists l, forall l', l <= l' ->
      kernel_check_at_normal C (S (max_term_depth (limits c))) l' check_certificate P k = true) /\
    forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.
Proof.
  intros * Past Run Result Publishes Context.
  apply lifetime_inputs_exact in Run as (events & ids & _ & Ready).
  exact (allocation_acceptance _ _ _ _ _ _ _ _ _ _ _ _ Past Ready Result Publishes Context).
Qed.
