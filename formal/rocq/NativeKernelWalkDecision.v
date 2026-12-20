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
From CppL Require Import NativeKernelWalkDiagnosis NativeKernelPredictDiagnostic.
Import ListNotations.
Local Open Scope Z_scope.


(* Published here only as an arithmetic classification. Neither a jump to
   an overflow handler nor the destination root alone proves a C++ return. *)
Definition row_decision D x y (visits : list Z) last :=
  match last with
  | AwaitClone _ _ => False
  | PendingService req =>
      exists i k v, length visits = S i /\ nth_error D i = Some (k,v) /\
        rows_fit (subtract_rows (firstn i D) []) /\ (callee req = RemoveSymbol -> v = 0)
  | CoefficientStop _ _ =>
      predict_site [] D x y = Some Coefficient /\
      exists i k v, length visits = S i /\ first_fault [] D = Some (k,v) /\
        rejected_row [] D i k v /\
        forall j w u, rejected_row [] D j w u -> i = j /\ k = w /\ v = u
  | ConstantStop e =>
      rows_fit (subtract_rows D []) /\
      match e with
      | TakenOverflow _ _ => predict_site [] D x y = Some Constant
      | StoredExit _ _ (Back _ _) => predict_site [] D x y = None
      | StoredExit _ _ (GuardFailure _) => False
      end
  end.

Theorem row_decision_exact : forall s q dst r pc x y place t offer visits last D,
  increasing D -> rows_fit D -> scanned_status D visits last ->
  table_outcome s q dst r pc x y place t offer visits last ->
  row_decision D x y visits last.
Proof.
  intros * Sorted Valid Scan Done.
  assert (Empty : increasing []) by constructor.
  destruct last as [ip c|req|ip state|exit].
  - exact Scan.
  - exact (last_row_index _ _ _ Sorted Valid Scan).
  - pose proof (first_unrepresentable _ _ Sorted Valid Scan) as First.
    split;[|exact First]. destruct First as (i&k&v&_&Found&_).
    unfold predict_site. now rewrite Found.
  - pose proof (negative_rows_fit _ Sorted Valid Scan) as Good.
    split;[exact Good|]. destruct Done as [Visits Exit].
    destruct exit as [ip state|ip out [failure|target final]].
    + apply (proj2 (diagnose_constant [] D x y Empty Sorted I Valid)).
      exact (conj Good (proj1 (proj2 Exit))).
    + exact Exit.
    + apply (proj2 (NativeKernelPredictDiagnostic.diagnose_success [] D x y Empty Sorted I Valid)).
      exact (conj Good (proj1 (proj2 Exit))).
Qed.

Definition arithmetic_reply D x y last answer :=
  match last with
  | AwaitClone _ _ => False
  | PendingService _ => True
  | CoefficientStop _ _ => answer = rejection Coefficient
  | ConstantStop (TakenOverflow _ _) => answer = rejection Constant
  | ConstantStop (StoredExit _ _ (Back _ _)) =>
      answer = expression_success (enc_expression (subtract_rows D []) (x-y))
  | ConstantStop (StoredExit _ _ (GuardFailure _)) => False
  end.

Theorem decision_reply : forall D x y visits last answer,
  row_decision D x y visits last -> answer = predict_answer [] D x y ->
  arithmetic_reply D x y last answer.
Proof.
  intros * Decision ->. unfold predict_answer.
  destruct last as [ip c|req|ip state|exit];[exact Decision|exact I| |].
  - destruct Decision as [Site _]. rewrite Site. reflexivity.
  - destruct Decision as [_ Site].
    destruct exit as [ip state|ip out [failure|target final]];[|exact Site|];
      rewrite Site;reflexivity.
Qed.
