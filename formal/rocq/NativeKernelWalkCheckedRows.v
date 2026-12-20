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
Import ListNotations.
Local Open Scope Z_scope.


Definition at_last_row (D : list (nat*Z)) (visits : list Z) (test : Z->Prop) :=
  exists before k v rest, D = before ++ (k,v) :: rest /\
    length visits = S (length before) /\ Forall negatable (map snd before) /\ test v.

Definition scanned_status D visits last :=
  match last with
  | AwaitClone _ _ => False
  | PendingService req => at_last_row D visits (fun z => callee req = RemoveSymbol -> z = 0)
  | CoefficientStop _ _ => at_last_row D visits (fun z => ~negatable z)
  | ConstantStop _ => Forall negatable (map snd D)
  end.

Lemma last_split : forall D (m : bank) visits tail (test : Z -> Prop),
  map (@snd nat Z) D = map (read_wide m) visits ++ tail ->
  (exists prior z, map (read_wide m) visits = prior ++ [z] /\
    Forall negatable prior /\ test z) -> at_last_row D visits test.
Proof.
  intros * Rows (prior&z&V&Prev&Test). rewrite V in Rows.
  destruct (scanned_last _ _ _ _ Rows) as (before & k & rest & E & Coeff).
  exists before,k,z,rest. split;[exact E|]. split.
  - apply (f_equal (@length Z)) in V, Coeff.
    rewrite length_map,length_app in V. rewrite length_map in Coeff. cbn [length] in V. lia.
  - now rewrite Coeff.
Qed.

Local Opaque replay_machine replay_subtraction replay_direct table_loop.

Theorem execution_checked : forall s p q dst tls m r place t answer limit fuel visits last D,
  entry_tree s p q dst tls m r place t -> framed_replies place t answer ->
  inserts_zero answer -> m p = 0 -> (cursor_bound t 3 <= limit)%nat ->
  map (read_pair_at m) (tree_order place t) = enc_terms D ->
  replay_subtraction tls answer limit fuel (caller_frame s p q dst m r) = Some (visits,last) ->
  scanned_status D visits last.
Proof.
  intros * Entry Frame Zero X Bound Pairs Run.
  pose proof (scanned_coefficients _ _ _ Pairs) as Coeff.
  pose proof (execution_values _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Frame Zero X Bound Run) as Check.
  destruct (subtraction_classified _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Frame Bound Run)
    as [[tail Full] [_ End]].
  destruct last as [pc c|req|ip state|exit].
  - exact Check.
  - rewrite Full,map_app in Coeff. exact (last_split _ _ _ _ _ (eq_sym Coeff) Check).
  - rewrite Full,map_app in Coeff. exact (last_split _ _ _ _ _ (eq_sym Coeff) Check).
  - destruct End as [_ ->]. cbn [scanned_status]. now rewrite <- Coeff.
Qed.

Theorem source_rows_checked : forall s p q dst tls m r place t pc x y D keys offer visits last,
  input_rep s p q dst tls m r place t pc x y -> rows t = enc_terms D ->
  machine_at s p q dst tls r (screened s q keys (fresh_offers offer)) t place m = Some (visits,last) ->
  scanned_status D visits last.
Proof.
  intros * (Entry & _ & _ & [X _] & _ & Pairs) Rows Run. rewrite Rows in Pairs.
  unfold machine_at,guarded_subtraction in Run.
  exact (execution_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry
    (checked_services_framed place t (screened s q keys (fresh_offers offer)))
    (screened_inserts s q keys place t offer) X (Nat.le_refl _) Pairs Run).
Qed.
