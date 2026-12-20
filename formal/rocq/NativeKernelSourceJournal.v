(* A source journal contains caller programs, one depth per call and
   the final indexed allocation trace. Validation has no proof inputs. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay
  NativeExecution NativeCxxValue NativeCxxOperands NativeCxxMachine NativeCxxPlatform NativeCxxLogic NativeCxxRepresentation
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
From CppL Require Import NativeKernelLifetimePublication NativeKernelOwnerCuts NativeKernelOwnerCandidates NativeKernelOwnerAmbiguity NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelPublicLocations.
From CppL Require Import NativeKernelCaptureCheck NativeKernelCallerResponse.
From CppL Require Import NativeKernelCaptureReplay.
From CppL Require Import NativeKernelCaptureDepth.
Import ListNotations.
Local Open Scope nat_scope.



Definition check_journal n xs after final gaps depths :=
  check_final_trace final &&
  replay_captures (State [] n) [] xs after final gaps &&
  replay_sources depths xs.

Definition source_history n xs after final :=
  lifetime_calls (State [] n) [] xs after final /\
  (exists events h, audit_lifetimes final = Some (events,h)) /\ Forall source_call xs.

Theorem journal_size : forall n xs after final gaps depths,
  check_journal n xs after final gaps depths = true ->
  length gaps = S (length xs) /\ length depths = length xs.
Proof.
  intros * Run. unfold check_journal in Run. rewrite !andb_true_iff in Run.
  destruct Run as [[_ Gaps] Calls].
  exact (conj (capture_gap_count _ _ _ _ _ _ Gaps) (sources_count _ _ Calls)).
Qed.

Theorem journal_sound : forall n xs after final gaps depths,
  check_journal n xs after final gaps depths = true -> source_history n xs after final.
Proof.
  intros * Run. unfold check_journal in Run. rewrite !andb_true_iff in Run.
  destruct Run as [[End Gaps] Calls]. split.
  - exact (captured_history_sound _ _ _ _ _ _ Gaps (sources_checked _ _ Calls)).
  - split;[now apply check_final_trace_exact|].
    pose proof (proj1 (sources_witness xs) (ex_intro _ depths Calls)) as All.
    rewrite Forall_forall in *. intros x Hit. exact (proj1 (All x Hit)).
Qed.

Theorem journal_complete : forall n xs after final, source_history n xs after final ->
  exists gaps depths, check_journal n xs after final gaps depths = true.
Proof.
  intros * [Run [(events & h & End) Source]].
  destruct (captured_history_complete _ _ _ _ _ Run) as [[gaps Gaps] _].
  destruct (lifetime_publications _ _ _ _ _ _ Run End) as (_ & _ & Intact & _).
  assert (SomeDepths : exists depths, replay_sources depths xs = true).
  { apply sources_witness. rewrite Forall_forall in *. intros x Hit.
    split; [exact (Source x Hit)|].
    destruct (Intact x Hit) as [Safe _]. unfold request_result,event_safe in Safe.
    exact (conj (proj1 (proj2 (proj2 Safe))) (proj1 (proj2 (proj2 (proj2 Safe))))). }
  destruct SomeDepths as [depths Calls]. exists gaps,depths.
  unfold check_journal. rewrite !andb_true_iff,check_final_trace_exact.
  split; [split;[now exists events,h|exact Gaps]|exact Calls].
Qed.

Theorem journal_exact : forall n xs after final,
  (exists gaps depths, check_journal n xs after final gaps depths = true) <->
  source_history n xs after final.
Proof.
  intros. split;[intros (gaps & depths & Run)|apply journal_complete].
  exact (journal_sound _ _ _ _ _ _ Run).
Qed.

Theorem journal_exit_unique : forall n xs t u final gaps ds other,
  check_journal n xs t final gaps ds = true ->
  check_journal n xs u final gaps other = true -> t = u.
Proof.
  intros * A B. unfold check_journal in A,B. rewrite !andb_true_iff in A,B.
  exact (captured_history_unique_exit _ _ _ _ _ _ _ (proj2 (proj1 A)) (proj2 (proj1 B))).
Qed.

Theorem journal_invariants : forall n xs after final gaps depths,
  check_journal n xs after final gaps depths = true ->
  advances_store (State [] n) after /\ Forall trace_intact xs /\
  exists events h, audit_lifetimes final = Some (events,h) /\ arena_ok h.
Proof.
  intros * Good. apply journal_sound in Good as [Run [(events & h & Log) _]].
  destruct (lifetime_publications _ _ _ _ _ _ Run Log) as (Arena & Live & All & _).
  split;[exact Live|]. split;[exact All|]. now exists events,h.
Qed.

Theorem journal_observations : forall n xs after final gaps depths,
  check_journal n xs after final gaps depths = true ->
  observations (State [] n) (map request_result xs) after.
Proof.
  intros * Good. apply journal_sound in Good as [Run [(events & h & Log) _]].
  exact (lifetime_observations _ _ _ _ _ Run _ _ Log).
Qed.

Theorem journal_acceptance : forall n xs after final gaps depths,
  check_journal n xs after final gaps depths = true ->
  forall c t r p C, In (c,Returned t r) (map request_result xs) ->
    verdict_of r = Publishes p -> context_of (definitions c) C ->
    r = acceptance_value c /\ p = enc_prop (goal c) /\
    exists P k, goal c = native_of_prop P /\ evidence c = native_of_evid k /\
      (exists l, forall l', l <= l' ->
        kernel_check_at_normal C (S (max_term_depth (limits c))) l' check_certificate P k = true) /\
      forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.
Proof.
  intros * Good. apply journal_sound in Good as [Run [(events & h & Log) _]].
  exact (proj2 (proj2 (proj2 (lifetime_publications _ _ _ _ _ _ Run Log)))).
Qed.
