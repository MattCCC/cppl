(* The gaps include the trailing edits after the last public call.
   Replay never infers a store transition from the final clock alone. *)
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
Import ListNotations.
Local Open Scope nat_scope.



Definition call_start x := before (request_call x).
Definition call_end x := exit_state (call_start x) (call_outcome x).

Definition checked_capture_run x :=
  checked_run (request_call x) (call_outcome x).

Definition check_gap s past program x :=
  check_history s program (call_start x) &&
  extends_trace past (before_trace x) && check_capture x.

Fixpoint replay_captures s past xs t final gaps :=
  match xs,gaps with
  | [],[program] => check_history s program t && extends_trace past final
  | x::rest,program::tail =>
      check_gap s past program x &&
      replay_captures (call_end x) (after_trace x) rest t final tail
  | _,_ => false
  end.

Theorem checked_gap_exact : forall s past x,
  (exists program, check_gap s past program x = true) <->
  history s (call_start x) /\ is_prefix past (before_trace x) /\ trace_ready x.
Proof.
  intros s past x. unfold check_gap. rewrite checked_history_iff.
  split.
  - intros [program Hit]. rewrite !andb_true_iff,extends_trace_exact,check_capture_exact in Hit.
    destruct Hit as [[Run Prefix] Ready]. split;[now exists program|now split].
  - intros [[program Run] [Prefix Ready]]. exists program.
    rewrite !andb_true_iff,extends_trace_exact,check_capture_exact. auto.
Qed.

Theorem capture_gap_count : forall s past xs t final gaps,
  replay_captures s past xs t final gaps = true -> length gaps = S (length xs).
Proof.
  intros s past xs. revert s past. induction xs as [|x xs IH]; intros s past t final gaps Good.
  - destruct gaps as [|program [|other tail]];[discriminate|reflexivity|discriminate].
  - destruct gaps as [|program tail]; [discriminate|]. cbn [replay_captures] in Good.
    apply andb_true_iff in Good as [_ More]. cbn [length].
    now rewrite (IH _ _ _ _ _ More).
Qed.

Theorem captured_history_sound : forall s past xs t final gaps,
  replay_captures s past xs t final gaps = true ->
  Forall checked_capture_run xs -> lifetime_calls s past xs t final.
Proof.
  intros s past xs. revert s past. induction xs as [|x xs IH]; intros s past t final gaps Good Checked.
  - destruct gaps as [|program [|other tail]]; try discriminate.
    cbn [replay_captures] in Good. apply andb_true_iff in Good as [Run Prefix].
    apply LifetimeStop; [apply checked_history_iff;now exists program|now apply extends_trace_exact].
  - destruct gaps as [|program tail];[discriminate|]. cbn [replay_captures] in Good.
    apply andb_true_iff in Good as [Gap More]. inversion Checked as [|? ? One Later]; subst.
    destruct (proj1 (checked_gap_exact s past x) (ex_intro _ program Gap))
      as (Before & Prefix & Ready).
    exact (LifetimeNext s past x xs t final Before Prefix Ready One
      (IH (call_end x) (after_trace x) t final tail More Later)).
Qed.

Theorem captured_history_complete : forall s past xs t final,
  lifetime_calls s past xs t final ->
  (exists gaps, replay_captures s past xs t final gaps = true) /\ Forall checked_capture_run xs.
Proof.
  intros * Run. induction Run as [s past t final Store Prefix|
    s past x xs t final Store Prefix Ready Call More [[tail Later] Checked]].
  - split; [|constructor]. apply checked_history_iff in Store as [program Hit].
    exists [program]. cbn [replay_captures]. now rewrite andb_true_iff,extends_trace_exact.
  - split; [|now constructor].
    destruct (proj2 (checked_gap_exact s past x) (conj Store (conj Prefix Ready))) as [program Hit].
    exists (program::tail). cbn [replay_captures]. apply andb_true_iff. exact (conj Hit Later).
Qed.

Theorem captured_history_exact : forall s past xs t final,
  lifetime_calls s past xs t final <->
  (exists gaps, replay_captures s past xs t final gaps = true) /\ Forall checked_capture_run xs.
Proof.
  split; [apply captured_history_complete|].
  intros [[gaps Good] Checked]. exact (captured_history_sound _ _ _ _ _ _ Good Checked).
Qed.

Theorem captured_history_wrong_size : forall s past xs t final gaps,
  length gaps <> S (length xs) -> replay_captures s past xs t final gaps = false.
Proof.
  intros * Bad. rewrite <- not_true_iff_false. intro Run.
  exact (Bad (capture_gap_count _ _ _ _ _ _ Run)).
Qed.

Theorem captured_history_unique_exit : forall s past xs t u final gaps,
  replay_captures s past xs t final gaps = true ->
  replay_captures s past xs u final gaps = true -> t = u.
Proof.
  intros s past xs. revert s past. induction xs as [|x xs IH]; intros s past t u final gaps A B.
  - destruct gaps as [|program [|other tail]];try discriminate.
    cbn [replay_captures] in A,B. apply andb_true_iff in A,B.
    exact (replay_history_unique _ _ _ _ (proj1 A) (proj1 B)).
  - destruct gaps as [|program tail]; [discriminate|]. cbn [replay_captures] in A,B.
    apply andb_true_iff in A,B. exact (IH _ _ _ _ _ _ (proj2 A) (proj2 B)).
Qed.
