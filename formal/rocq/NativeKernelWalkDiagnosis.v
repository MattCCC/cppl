From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeKernelOrderedTable NativeX86Traversal NativeCxxHeap NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeCxxSyntax NativeKernelEncoding NativeKernelCertificate NativeKernelLinearState
  NativeWideSource NativeWideCorrespondence NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Registers NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation NativeWideExact.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvDispatch NativeKernelSysvTransfer.
From CppL Require Import NativeKernelSysvArrival.
From CppL Require Import NativeKernelSysvTargets NativeKernelSysvExit NativeKernelSysvInvocation NativeKernelSysvOperands NativeKernelSysvExact.
From CppL Require Import NativeKernelSysvBytes NativeKernelSysvEffects NativeKernelSysvObservation.
From CppL Require Import NativeKernelSysvFrameProof NativeKernelSysvIsolation.
From CppL Require Import NativeKernelSysvReadout.
From CppL Require Import NativeKernelSysvLayout NativeKernelSysvEncoding NativeKernelSysvInstalled NativeKernelSysvSetup.
From CppL Require Import NativeKernelSysvCompleteInputs NativeKernelSysvWrap.
From CppL Require Import NativeKernelSysvDifference NativeKernelSysvPayload.
From CppL Require Import NativeKernelSysvDirect.
From CppL Require Import NativeKernelSysvReplayEntry NativeKernelSysvFront NativeKernelSysvFollow.
From CppL Require Import NativeKernelSysvSimulator.
From CppL Require Import NativeKernelSysvDispatchKinds NativeKernelSysvInvocationReplay.
From CppL Require Import NativeKernelWalkDecode NativeKernelWalkTargets NativeKernelWalkStep NativeKernelWalkFirst.
From CppL Require Import NativeKernelWalkErase NativeKernelWalkSibling NativeKernelWalkParent NativeKernelWalkClock.
From CppL Require Import NativeKernelWalkLinks NativeKernelWalkKeep NativeKernelWalkMinimum NativeKernelWalkDescent.
From CppL Require Import NativeKernelWalkClimb NativeKernelWalkChain NativeKernelWalkInorder NativeKernelWalkStop.
From CppL Require Import NativeKernelWalkSeek NativeKernelWalkRows NativeKernelWalkScan.
From CppL Require Import NativeKernelWalkDispatch NativeKernelWalkScanExact.
From CppL Require Import NativeKernelWalkFrame NativeKernelWalkDistinct.
From CppL Require Import NativeKernelWalkProjection NativeKernelWalkIndex.
From CppL Require Import NativeKernelWalkCoefficient NativeKernelWalkRowBlock NativeKernelWalkRowExit.
From CppL Require Import NativeKernelWalkRowFrame NativeKernelWalkRowKinds.
From CppL Require Import NativeKernelSysvResultMemory NativeKernelWalkFinalBlock NativeKernelWalkTerminal.
From CppL Require Import NativeKernelWalkContinue NativeKernelWalkTerminalExact NativeKernelWalkRowSource.
From CppL Require Import NativeKernelWalkReplies.
From CppL Require Import NativeKernelWalkCycle NativeKernelWalkReplyFrame.
From CppL Require Import NativeKernelWalkCyclePost.
From CppL Require Import NativeKernelWalkLoop.
From CppL Require Import NativeKernelWalkRoute.
From CppL Require Import NativeKernelWalkLoopClock NativeKernelWalkLoopPost.
From CppL Require Import NativeKernelWalkLoopBound.
From CppL Require Import NativeKernelWalkLoopStart.
From CppL Require Import NativeKernelWalkLoopFinish NativeKernelWalkReplayScan NativeKernelWalkTerminalSource.
From CppL Require Import NativeKernelWalkPrefixState.
From CppL Require Import NativeKernelWalkMachine.
From CppL Require Import NativeKernelWalkMachineTotal.
From CppL Require Import NativeKernelWalkFullReport NativeKernelSysvClassification.
From CppL Require Import NativeKernelWalkCheck NativeKernelWalkServiceGuard NativeKernelWalkOffers NativeKernelWalkSummary.
From CppL Require Import NativeKernelWalkGuarded.
From CppL Require Import NativeKernelWalkProtected NativeKernelWalkKeptWords NativeKernelWalkSaveWords.
From CppL Require Import NativeKernelWalkEpilogue NativeKernelWalkOriginal NativeKernelSysvReadout.
From CppL Require Import NativeKernelWalkResult NativeKernelTableLoaded.
From CppL Require Import NativeKernelOrderedTableStorage NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking.
From CppL Require Import NativeKernelPhysicalNodes NativeKernelTableRegion NativeKernelTableLayout NativeKernelTableWords.
From CppL Require Import NativeKernelTableInstall NativeKernelTablePlan NativeKernelTableBuild NativeKernelTableLinked.
From CppL Require Import NativeKernelTableDeploy NativeKernelTableBind NativeKernelOrderedTableHistory NativeKernelTableRead.
From CppL Require Import NativeKernelExpressionScan NativeKernelTableCaller NativeKernelImageStorage NativeKernelTableExtract.
From CppL Require Import NativeKernelTablePrepared NativeKernelTableBoot NativeKernelTableStarted.
From CppL Require Import NativeKernelTableTerminals NativeKernelWalkExternal NativeKernelWalkOutside NativeKernelWalkOutput.
From CppL Require Import NativeKernelWalkFresh NativeKernelWalkFreshStep NativeKernelWalkFirstBad NativeKernelWalkThrough.
From CppL Require Import NativeKernelWalkCheckedRows NativeKernelLinear NativeKernelSubtractDiagnostic NativeKernelSubtractAgreement NativeKernelSubtractDecision NativeKernelRowFault NativeKernelFaultPersistence NativeKernelFirstFault NativeKernelFaultDecision.
From CppL Require Import LinearCanonical.
Import ListNotations.
Local Open Scope Z_scope.


(* Recover the mathematical row diagnosis from the values actually read
   at the visited addresses. An outstanding request only certifies the
   prefix strictly before the request. *)
Lemma all_negatable_search : forall D, Forall negatable (map (@snd nat Z) D) ->
  first_fault [] D = None.
Proof.
  induction D as [|[k v] D IH];intros All;[reflexivity|].
  inversion All as [|? ? Fit Rest];subst.
  change (fits_wide (0 - v)) in Fit.
  change ((if negb (in_kind (KI 128) (0-v)) then Some (k,v) else first_fault [] D) = None).
  rewrite (proj2 (wide_in_kind _) Fit). exact (IH Rest).
Qed.

Lemma negative_rows_fit : forall D, increasing D -> rows_fit D ->
  Forall negatable (map snd D) -> rows_fit (subtract_rows D []).
Proof.
  intros * Sorted Fit All.
  apply (search_fit [] D);[constructor|exact Sorted|exact I|exact Fit|].
  exact (all_negatable_search _ All).
Qed.

Theorem last_row_index : forall D visits test,
  increasing D -> rows_fit D -> at_last_row D visits test ->
  exists i k v, length visits = S i /\ nth_error D i = Some (k,v) /\
    rows_fit (subtract_rows (firstn i D) []) /\ test v.
Proof.
  intros * Sorted Fit (before & k & v & rest & E & Size & Good & Test).
  exists (length before),k,v. split;[exact Size|]. split.
  - rewrite E,nth_error_app2;[rewrite Nat.sub_diag;reflexivity|lia].
  - split;[|exact Test].
    apply (negative_rows_fit _ (ordered_donor_prefix D _ Sorted) (every_firstn _ _ _ D Fit)).
    rewrite E,firstn_app,firstn_all,Nat.sub_diag,app_nil_r. exact Good.
Qed.

Theorem first_unrepresentable : forall D visits, increasing D -> rows_fit D ->
  at_last_row D visits (fun z => ~negatable z) ->
  exists i k v, length visits = S i /\ first_fault [] D = Some (k,v) /\
    rejected_row [] D i k v /\
    forall j w u, rejected_row [] D j w u -> i = j /\ k = w /\ v = u.
Proof.
  intros * Sorted Fit Last.
  destruct (last_row_index _ _ _ Sorted Fit Last) as (i&k&v&Len&At&Pre&Bad).
  assert (Empty : increasing []) by constructor.
  assert (Reject : rejected_row [] D i k v).
  { split;[exact At|]. split;[exact Pre|].
    rewrite coeff_subtract_rows,(unused_donor_key _ _ _ _ Sorted At),Z.sub_0_r.
    destruct (in_kind (KI 128) (coeff [] k - v)) eqn:Test;[|reflexivity].
    exfalso. exact (Bad (proj1 (wide_in_kind _) Test)). }
  exists i,k,v. exact (conj Len (conj (fault_position _ _ _ _ _ Empty Sorted Reject)
    (conj Reject (fun j w u => fault_unique _ _ _ _ _ _ _ _ Empty Sorted Reject)))).
Qed.
