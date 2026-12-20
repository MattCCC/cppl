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



(* A missing response may mean insufficient depth. A completed
   response that disagrees with the log rules it out at every depth. *)
Inductive depth_verdict := DepthPending | DepthMatched | DepthRejected.

Definition response_verdict actual expected :=
  match actual with
  | None => DepthPending
  | Some o => if compare_response (Some o) expected then DepthMatched else DepthRejected
  end.

Definition check_depth d x :=
  response_verdict (public_entry (request_call x) d (call_start x)) (call_outcome x).

Theorem response_pending : forall actual expected,
  response_verdict actual expected = DepthPending <-> actual = None.
Proof.
  intros [o|] expected;[|now split]. unfold response_verdict.
  destruct (compare_response (Some o) expected);split;discriminate.
Qed.

Theorem response_matched : forall actual expected,
  response_verdict actual expected = DepthMatched <-> compare_response actual expected = true.
Proof.
  intros [o|] expected; [|split;discriminate]. unfold response_verdict.
  destruct (compare_response (Some o) expected);split;congruence.
Qed.

Theorem response_rejected : forall actual expected,
  response_verdict actual expected = DepthRejected <->
  exists o, actual = Some o /\ (o <> expected \/ o = Undefined \/ o = Terminated).
Proof.
  intros [o|] expected.
  - unfold response_verdict. destruct (compare_response (Some o) expected) eqn:Test.
    + split;[discriminate|]. apply compare_response_exact in Test as [Eq [Safe Normal]].
      intros (u & Same & [Ne|[Bad|Bad]]);congruence.
    + split.
      * intro. exists o. split;[reflexivity|].
        destruct o as [s r|s e| |];try solve [right;auto];
          left; intro Eq;subst expected;apply Bool.not_true_iff_false in Test;
          apply Test;apply compare_response_exact;repeat split;discriminate.
      * reflexivity.
  - split;[discriminate|intros [o [Eq _]];discriminate].
Qed.

Theorem depth_matched : forall d x, check_depth d x = DepthMatched <-> replay_source d x = true.
Proof. intros. apply response_matched. Qed.

Theorem depth_final : forall x d e, d <= e -> check_depth d x <> DepthPending ->
  check_depth e x = check_depth d x.
Proof.
  intros * Le Ready. unfold check_depth in *.
  destruct (public_entry (request_call x) d (call_start x)) as [o|] eqn:Run;[|contradiction].
  assert (Later : public_entry (request_call x) e (call_start x) = Some o)
    by exact (kernel_deeper _ _ _ _ _ _ _ Le Run).
  now rewrite Later.
Qed.

Theorem pending_below : forall x d e, e <= d -> check_depth d x = DepthPending ->
  check_depth e x = DepthPending.
Proof.
  intros * Le Hit. destruct (check_depth e x) eqn:Early;[reflexivity| |];
    assert (Ready : check_depth e x <> DepthPending) by congruence;
    rewrite (depth_final _ _ _ Le Ready) in Hit;congruence.
Qed.

Theorem rejected_all_depths : forall d x, check_depth d x = DepthRejected ->
  forall e, replay_source e x = false.
Proof.
  intros * Bad e. destruct (replay_source e x) eqn:Test;[|reflexivity].
  pose proof (replay_deeper _ _ _ (Nat.le_max_r d e) Test) as Good.
  apply depth_matched in Good. assert (Ready : check_depth d x <> DepthPending) by congruence.
  rewrite (depth_final _ _ _ (Nat.le_max_l d e) Ready) in Good. congruence.
Qed.
