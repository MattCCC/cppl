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
From CppL Require Import NativeKernelDepth.
Import ListNotations.
Local Open Scope nat_scope.



(* Once a source execution finishes, increasing the interpreter fuel
   cannot change either the recorded result or its exit store. *)
Theorem computed_deeper : forall x d e, d <= e -> computed_call d x -> computed_call e x.
Proof.
  intros * Le Run. exact (kernel_deeper _ _ _ _ d e _ Le Run).
Qed.

Theorem computed_ends : forall x, source_call x <->
  ends (public_entry (request_call x)) (call_start x) (call_outcome x).
Proof.
  intro x. split.
  - intros [d Done]. exists d. intros e Le. exact (computed_deeper _ _ _ Le Done).
  - intros [d Done]. exists d. exact (Done d (le_n d)).
Qed.

Theorem computed_unique : forall x y d e, request_call x = request_call y ->
  computed_call d x -> computed_call e y -> call_outcome x = call_outcome y.
Proof.
  intros * Same X Y.
  pose proof (computed_deeper _ _ _ (Nat.le_max_l d e) X) as A.
  pose proof (computed_deeper _ _ _ (Nat.le_max_r d e) Y) as B.
  unfold computed_call,call_start in A,B. rewrite Same in A. congruence.
Qed.

Theorem replay_deeper : forall x d e, d <= e -> replay_source d x = true -> replay_source e x = true.
Proof.
  intros * Le. rewrite !replay_source_exact. intros [Run Safe].
  exact (conj (computed_deeper _ _ _ Le Run) Safe).
Qed.

Theorem replay_sources_deeper : forall ds es xs, Forall2 le ds es ->
  replay_sources ds xs = true -> replay_sources es xs = true.
Proof.
  intros ds es xs Le. revert xs. induction Le as [|d e ds es Less Le IH];[auto|].
  intros [|x xs] Run;[discriminate|]. cbn [replay_sources] in Run |- *.
  rewrite andb_true_iff in Run |- *. exact (conj (replay_deeper _ _ _ Less (proj1 Run)) (IH _ (proj2 Run))).
Qed.

Definition common_depth d xs := forallb (replay_source d) xs.

Theorem common_depth_exact : forall d xs,
  common_depth d xs = replay_sources (List.repeat d (length xs)) xs.
Proof.
  intros d xs. unfold common_depth. induction xs as [|x xs IH];[reflexivity|].
  cbn [forallb replay_sources length List.repeat]. now rewrite IH.
Qed.

Theorem common_deeper : forall xs d e, d <= e -> common_depth d xs = true -> common_depth e xs = true.
Proof.
  intros * Le. unfold common_depth. rewrite !forallb_forall.
  intros All x Hit. exact (replay_deeper _ _ _ Le (All x Hit)).
Qed.

Definition depth_bound := fold_right Nat.max 0.

Theorem largest_depth : forall ds xs, replay_sources ds xs = true ->
  common_depth (depth_bound ds) xs = true.
Proof.
  intros * Run. apply sources_exact in Run. induction Run as [|d x ds xs One More IH];[reflexivity|].
  change (replay_source (Nat.max d (depth_bound ds)) x &&
    common_depth (Nat.max d (depth_bound ds)) xs = true).
  apply andb_true_iff.
  exact (conj (replay_deeper _ _ _ (Nat.le_max_l _ _) One)
    (common_deeper _ _ _ (Nat.le_max_r _ _) IH)).
Qed.

Theorem one_depth_suffices : forall xs,
  (exists ds, replay_sources ds xs = true) <-> exists d, common_depth d xs = true.
Proof.
  intros xs. split.
  - intros [ds Hit]. exists (depth_bound ds). now apply largest_depth.
  - intros [d Hit]. rewrite common_depth_exact in Hit. now exists (List.repeat d (length xs)).
Qed.
