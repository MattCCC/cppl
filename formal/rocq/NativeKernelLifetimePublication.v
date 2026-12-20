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
From CppL Require Import NativeKernelLifetimeSeries NativeKernelLifetimeSnapshot.
Import ListNotations.
Local Open Scope nat_scope.


Definition trace_intact x :=
  event_safe (request_result x) /\
  (exists im old current,
    lifetime_image (machine (request_call x)) (low_byte_first (request_call x)) kernel_underlying
      (owner_objects x) (before_trace x) (owner_indices x) (owner_bytes x) = Some (im,old) /\
    lifetime_image (machine (request_call x)) (low_byte_first (request_call x)) kernel_underlying
      (owner_objects x) (after_trace x) (owner_indices x) (owner_bytes x) = Some (im,current) /\
    disjoint (allocations im ++ map snd current)) /\
  inputs_at (request_call x) (owner_objects x)
    (memory (exit_state (before (request_call x)) (call_outcome x))).

Theorem trace_intact_from_capture : forall x y, capture_numbers x = Some y ->
  forall events h, audit_lifetimes (after_trace x) = Some (events,h) ->
  capture_intact y -> trace_intact x.
Proof.
  intros * Step events h Run [Safe [(im & old & current & Read & End & Clear) Live]].
  pose proof (numbered_end _ _ Step _ _ Run) as Eq. subst events.
  unfold trace_intact. rewrite (numbered_result _ _ Step).
  apply capture_parts in Step as (Label & Updates & C & D & E & F).
  rewrite C,D,E,F. split;[assumption|]. split;[|assumption].
  exists im,old,current.
  unfold lifetime_image,after_trace. rewrite Label.
  rewrite (lifetime_update _ _ _ _ Label (inside_trace x) (during_call y) h Run).
  exact (conj Read (conj End Clear)).
Qed.

Theorem all_traces_intact : forall xs ys, Forall2 matches_capture xs ys ->
  forall final events h, audit_lifetimes final = Some (events,h) ->
  Forall (fun x => trace_ready x /\ is_prefix (after_trace x) final) xs ->
  Forall capture_intact ys -> Forall trace_intact xs.
Proof.
  intros * Pairs. induction Pairs as [|x y xs ys Match More IH];
    intros final events h Run Valid Safe;[constructor|].
  apply Forall_cons_iff in Valid as [[_ Prefix] Tail].
  apply Forall_cons_iff in Safe as [One Rest].
  destruct (lifetime_earlier _ _ _ Run _ Prefix) as (log & t & Exit & _).
  constructor.
  - exact (trace_intact_from_capture _ _ Match _ _ Exit One).
  - exact (IH _ _ _ Run Tail Rest).
Qed.

Theorem lifetime_publications : forall n xs after final events h,
  lifetime_calls (State [] n) [] xs after final -> audit_lifetimes final = Some (events,h) ->
  arena_ok h /\ advances_store (State [] n) after /\ Forall trace_intact xs /\
  (forall c t r p C, In (c,Returned t r) (map request_result xs) ->
    verdict_of r = Publishes p -> context_of (definitions c) C ->
    r = acceptance_value c /\ p = enc_prop (goal c) /\
    exists P k, goal c = native_of_prop P /\ evidence c = native_of_evid k /\
      (exists l, forall l', l <= l' ->
        kernel_check_at_normal C (S (max_term_depth (limits c))) l' check_certificate P k = true) /\
      forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P).
Proof.
  intros * Calls Valid.
  destruct (numbered_calls _ _ _ _ _ Calls _ _ Valid [] initial_arena eq_refl)
    as (ys & Pairs & Records).
  destruct (recorded_publications _ _ _ _ _ Records (proj2 (lifetime_projection _ _ _ Valid)))
    as (OK & Advances & Intact & Sound).
  split;[assumption|]. split;[assumption|]. split.
  - exact (all_traces_intact _ _ Pairs _ _ _ Valid (proj2 (common_trace _ _ _ _ _ Calls)) Intact).
  - now rewrite (matches_invocations _ _ Pairs).
Qed.
