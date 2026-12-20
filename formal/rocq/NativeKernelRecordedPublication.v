From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay
  NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxLogic NativeCxxRepresentation
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelUniversalPublication NativeKernelLiveEntry NativeKernelLivePublication
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners NativeKernelMemoryEntry
  NativeKernelPublicHistory NativeKernelMemoryImage NativeKernelImageStorage NativeKernelRepresentation NativeKernelObservedInputs NativeKernelImagePublication NativeKernelAllocationTickets NativeKernelAllocationState
  NativeKernelAllocationLog NativeKernelAllocationCoverage NativeKernelAllocationImage
  NativeKernelAllocationFrame NativeKernelAllocationSnapshot NativeKernelAllocationPublication NativeKernelRecordedCalls.
Import ListNotations.
Local Open Scope nat_scope.

Definition capture_intact x :=
  event_safe (erased_capture x) /\ stable_capture x /\
  inputs_at (called x) (caller_objects x)
    (memory (exit_state (before (called x)) (completed x))).

Lemma capture_preserved : forall x,
  capture_ready x -> stable_capture x -> event_safe (erased_capture x) -> capture_intact x.
Proof.
  intros * [[extra [Inputs _]] _] Stable Safe.
  split; [exact Safe|]. split; [exact Stable|].
  destruct Safe as [_ [_ [_ [_ [[Equal _] _]]]]]. now rewrite Equal.
Qed.

Theorem recorded_publications : forall n xs after final h,
  recorded_calls (State [] n) [] xs after final -> audit_events final = Some h ->
  arena_ok h /\ advances_store (State [] n) after /\ Forall capture_intact xs /\
  (forall c t r p C, In (c,Returned t r) (map erased_capture xs) ->
    verdict_of r = Publishes p -> context_of (definitions c) C ->
    r = acceptance_value c /\ p = enc_prop (goal c) /\
    exists P k, goal c = native_of_prop P /\ evidence c = native_of_evid k /\
      (exists l, forall l', l <= l' ->
        kernel_check_at_normal C (S (max_term_depth (limits c))) l' check_certificate P k = true) /\
      forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P).
Proof.
  intros * Records End.
  pose proof (recorded_observations _ _ _ _ _ Records) as Observations.
  pose proof (proj1 (observation_exact _ _ _ ) Observations) as Calls.
  destruct (observed_exits _ _ _ Observations) as [Advances Safe].
  split; [exact (audited_arena _ _ End)|]. split; [exact Advances|]. split.
  - destruct (common_log _ _ _ _ _ Records) as [_ Ready].
    pose proof (every_capture_stable _ _ _ _ _ _ Records End) as Stays.
    apply Forall_forall. intros x Member. apply capture_preserved.
    + exact (proj1 (proj1 (Forall_forall _ _) Ready _ Member)).
    + exact (proj1 (Forall_forall _ _) Stays _ Member).
    + exact (proj1 (Forall_forall _ _) Safe _ (in_map erased_capture _ _ Member)).
  - intros c t r p C. exact (trace_publication _ _ _ c t r p C Calls).
Qed.
