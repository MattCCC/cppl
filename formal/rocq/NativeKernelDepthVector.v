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
From CppL Require Import NativeKernelSeriesThreshold.
Import ListNotations.
Local Open Scope nat_scope.



(* Pointwise minima avoid charging every call for the most expensive
   one. The maximum of this vector is the least uniform depth. *)
Fixpoint minimum_depths xs cap :=
  match xs with
  | [] => Some []
  | x::rest =>
      match call_threshold x cap,minimum_depths rest cap with
      | Some d,Some ds => Some (d::ds)
      | _,_ => None
      end
  end.

Theorem call_depth_cut : forall x cap d, call_threshold x cap = Some d <->
  d <= cap /\ forall e, replay_source e x = true <-> d <= e.
Proof.
  intros *. unfold call_threshold. rewrite (search_depth_exact _ (call_monotone x)). split.
  - intros [First Le]. exact (conj Le (first_depth_cut _ _ (call_monotone x) First)).
  - intros [Le Cut]. split;[|assumption]. split;[exact (proj2 (Cut d) (le_n d))|].
    intros e Lt. cbn beta. destruct (replay_source e x) eqn:Test; [|reflexivity].
    apply Cut in Test. lia.
Qed.

Theorem call_depth_possible : forall x cap, replay_source cap x = true <->
  exists d, call_threshold x cap = Some d.
Proof.
  intros x cap;split.
  - intro Good. destruct (call_threshold x cap) as [d|] eqn:Hit;[now exists d|].
    unfold call_threshold in Hit.
    pose proof (proj1 (search_depth_none _ (call_monotone x) cap) Hit cap (le_n _)) as Bad.
    cbn beta in Bad. congruence.
  - intros [d Hit]. apply call_depth_cut in Hit as [Le Cut]. exact (proj2 (Cut _) Le).
Qed.

Theorem minimum_depths_possible : forall xs cap,
  (exists ds, minimum_depths xs cap = Some ds) <-> common_depth cap xs = true.
Proof.
  induction xs as [|x xs IH];intros cap.
  - split;[reflexivity|now exists []].
  - change ((exists ds, minimum_depths (x::xs) cap = Some ds) <->
      replay_source cap x && common_depth cap xs = true).
    rewrite andb_true_iff,call_depth_possible,<- IH. cbn [minimum_depths].
    split.
    + destruct (call_threshold x cap),(minimum_depths xs cap); intros [ds Hit];
        try discriminate; split;eauto.
    + intros [[d Hit] [ds More]]. rewrite Hit,More. now exists (d::ds).
Qed.

Theorem minimum_depths_spec : forall xs cap ds, minimum_depths xs cap = Some ds ->
  depth_bound ds <= cap /\
  forall es, replay_sources es xs = true <-> Forall2 le ds es.
Proof.
  induction xs as [|x xs IH];intros cap ds Hit.
  - injection Hit as <-. split;[apply Nat.le_0_l|]. intros [|e es].
    + split;[constructor|reflexivity].
    + split;[discriminate|intro H;inversion H].
  - cbn [minimum_depths] in Hit.
    destruct (call_threshold x cap) as [d|] eqn:One;[|discriminate].
    destruct (minimum_depths xs cap) as [rest|] eqn:More;[|discriminate].
    injection Hit as <-. apply call_depth_cut in One as [Le Cut].
    destruct (IH _ _ More) as [Bound Exact]. split.
    + exact (Nat.max_lub _ _ _ Le Bound).
    + intros [|e es];[split;[discriminate|intro H;inversion H]|].
      cbn [replay_sources]. rewrite andb_true_iff,Cut,Exact.
      split;[intros [A B];now constructor|]. intro All. inversion All;subst. now split.
Qed.

Theorem minimum_depths_cut : forall xs cap ds, minimum_depths xs cap = Some ds ->
  forall e, common_depth e xs = true <-> depth_bound ds <= e.
Proof.
  induction xs as [|x xs IH];intros cap ds Hit e.
  - injection Hit as <-. split;[intros;apply Nat.le_0_l|reflexivity].
  - cbn [minimum_depths] in Hit.
    destruct (call_threshold x cap) as [d|] eqn:One;[|discriminate].
    destruct (minimum_depths xs cap) as [rest|] eqn:More;[|discriminate].
    injection Hit as <-. apply call_depth_cut in One as [Le Cut].
    change (replay_source e x && common_depth e xs = true <-> Nat.max d (depth_bound rest) <= e).
    now rewrite andb_true_iff,Cut,(IH _ _ More),Nat.max_lub_iff.
Qed.

Theorem minimum_depths_max : forall xs cap ds, minimum_depths xs cap = Some ds ->
  series_threshold xs cap = Some (depth_bound ds).
Proof.
  intros * Run. apply series_cut.
  exact (conj (proj1 (minimum_depths_spec _ _ _ Run)) (minimum_depths_cut _ _ _ Run)).
Qed.
