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
Import ListNotations.
Local Open Scope Z_scope.


(* When the left table starts empty, the in-order right keys are
   distinct. Check the returned key and the initial value at every
   insert before replaying either of the coefficient stores. *)
Definition fresh_result req s :=
  let p := regs s 0 in let k := requested_node req in
  low_half (mem s p) = low_half (request_mem req k) /\
  read_wide (mem s) p = 0 /\
  read_wide (mem s) (regs s 15) = read_wide (request_mem req) k.

Definition check_row req s :=
  match callee req with
  | InsertSymbol =>
      let p := regs s 0 in let k := requested_node req in
      Z.eqb (low_half (mem s p)) (low_half (request_mem req k)) &&
      Z.eqb (read_wide (mem s) p) 0 &&
      Z.eqb (read_wide (mem s) (regs s 15)) (read_wide (request_mem req) k)
  | RemoveSymbol => true
  end.

Theorem row_checked : forall req s, check_row req s = true <->
  (callee req = InsertSymbol -> fresh_result req s).
Proof.
  intros *; unfold check_row,fresh_result. cbv zeta.
  destruct (callee req).
  - rewrite !andb_true_iff,!Z.eqb_eq. tauto.
  - split;[intros _ H;discriminate H|reflexivity].
Qed.

Definition fresh_offers (offer : offers) : offers :=
  fun req =>
    match offer req with
    | Some obs => if check_row req (returned obs) then Some obs else None
    | None => None
    end.

Definition inserts_zero (answer : replies) :=
  forall m r s, answer (insert_request m r) = Some s ->
    data_words (mem s) /\ fresh_result (insert_request m r) s.

Theorem fresh_offers_exact : forall offer req obs,
  fresh_offers offer req = Some obs <->
  offer req = Some obs /\ (callee req = InsertSymbol -> fresh_result req (returned obs)).
Proof.
  intros. rewrite <- row_checked. unfold fresh_offers. destruct (offer req) as [v|].
  - destruct (check_row req (returned v)) eqn:Test.
    + split;[intros H;injection H as <-;auto|intros [H _];exact H].
    + split;[discriminate|]. intros [Eq Ok]. injection Eq as <-. congruence.
  - split;[discriminate|intros [H _];discriminate H].
Qed.

Theorem screened_inserts : forall s q keys place t offer,
  inserts_zero (checked_services place t (screened s q keys (fresh_offers offer))).
Proof.
  intros * m r u Hit. apply protected_services_exact in Hit as [Hit _].
  apply protected_services_exact in Hit as [Hit _].
  apply checked_services_exact in Hit as [[obs [Given Eq]] Frame].
  apply fresh_offers_exact in Given as [_ Good]. subst u.
  exact (conj (proj1 Frame) (Good eq_refl)).
Qed.

Theorem fresh_delta : forall answer m r s, inserts_zero answer ->
  answer (insert_request m r) = Some s -> coefficient_delta s = -read_wide m (r 15).
Proof.
  intros * All Hit. destruct (All _ _ _ Hit) as [_ [_ [Zero Right]]].
  change (read_wide (mem s) (regs s 15) = read_wide m (r 15)) in Right.
  unfold coefficient_delta. rewrite Zero,Right. lia.
Qed.

Theorem inserted_pair : forall answer m r s, inserts_zero answer ->
  answer (insert_request m r) = Some s ->
  read_pair_at (mem s) (regs s 0) = (fst (read_pair_at m (r 15)),VInt (KI 128) 0).
Proof.
  intros * All Hit. destruct (All _ _ _ Hit) as [_ [Key [Zero _]]].
  unfold read_pair_at. rewrite Key,Zero. reflexivity.
Qed.
