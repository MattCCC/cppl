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
From CppL Require Import NativeKernelCommonDepth NativeKernelDepthBisection.
Import ListNotations.
Local Open Scope nat_scope.



Definition call_threshold x := search_depth (fun d => replay_source d x).
Definition series_threshold xs := search_depth (fun d => common_depth d xs).

Theorem call_monotone : forall x, increasing_test (fun d => replay_source d x).
Proof. exact replay_deeper. Qed.

Theorem series_monotone : forall xs, increasing_test (fun d => common_depth d xs).
Proof. exact common_deeper. Qed.

Theorem series_cut : forall xs cap d, series_threshold xs cap = Some d <->
  d <= cap /\ forall e, common_depth e xs = true <-> d <= e.
Proof.
  intros *. unfold series_threshold. rewrite (search_depth_exact _ (series_monotone xs)).
  split.
  - intros [First Le]. exact (conj Le (first_depth_cut _ _ (series_monotone xs) First)).
  - intros [Le Cut]. split;[|assumption]. split;cbn beta.
    + exact (proj2 (Cut d) (le_n d)).
    + intros e Lt. destruct (common_depth e xs) eqn:Test; [|reflexivity].
      apply Cut in Test. lia.
Qed.

Theorem series_cut_none : forall xs cap, series_threshold xs cap = None <->
  forall e, e <= cap -> common_depth e xs = false.
Proof. intros. exact (search_depth_none _ (series_monotone _) _). Qed.

Theorem threshold_stable : forall xs cap d, series_threshold xs cap = Some d ->
  forall new_cap, d <= new_cap -> series_threshold xs new_cap = Some d.
Proof. intros * Hit. apply series_cut in Hit. intros. apply series_cut. tauto. Qed.

Theorem threshold_denied : forall xs cap d, series_threshold xs cap = Some d ->
  forall new_cap, new_cap < d -> series_threshold xs new_cap = None.
Proof.
  intros * Run small Lt. apply series_cut in Run as [Le Cut]. apply series_cut_none.
  intros e Below. destruct (common_depth e xs) eqn:Test;[|reflexivity].
  apply Cut in Test. lia.
Qed.

Theorem series_threshold_exists : forall xs cap, common_depth cap xs = true <->
  exists d, series_threshold xs cap = Some d.
Proof.
  intros *;split.
  - intro Good. destruct (series_threshold xs cap) as [d|] eqn:Test;[now exists d|].
    pose proof (proj1 (series_cut_none _ _) Test cap (le_n cap)).
    congruence.
  - intros [d Found]. apply series_cut in Found as [Le Cut]. exact (proj2 (Cut cap) Le).
Qed.

Theorem threshold_from_depths : forall xs ds, replay_sources ds xs = true ->
  exists d, series_threshold xs (depth_bound ds) = Some d.
Proof. intros * Hit. apply series_threshold_exists. exact (largest_depth _ _ Hit). Qed.

Theorem series_bottleneck : forall xs cap d, series_threshold xs cap = Some (S d) ->
  exists x, In x xs /\ call_threshold x cap = Some (S d).
Proof.
  intros * Run. apply series_cut in Run as [Le Cut].
  pose proof (proj2 (Cut (S d)) (le_n _)) as Hit.
  assert (Miss : common_depth d xs = false).
  { destruct (common_depth d xs) eqn:Test;[|reflexivity]. apply Cut in Test. lia. }
  unfold common_depth in Hit,Miss. rewrite forallb_forall in Hit.
  assert (Witness : exists x, In x xs /\ replay_source d x = false).
  { clear Hit Cut. induction xs as [|x xs IH];[discriminate|].
    cbn [forallb] in Miss. destruct (replay_source d x) eqn:X.
    - destruct (IH Miss) as [y [InY Bad]]. exists y. split;[now right|assumption].
    - exists x. split;[now left|assumption]. }
  destruct Witness as [x [Ix Bad]]. exists x. split;[assumption|].
  unfold call_threshold. apply (search_depth_exact _ (call_monotone x)). split;[|assumption].
  split;[exact (Hit x Ix)|]. intros e Small. cbn beta.
  destruct (replay_source e x) eqn:Test;[|reflexivity].
  assert (Below : e <= d) by lia. rewrite (replay_deeper _ _ _ Below Test) in Bad. discriminate.
Qed.
