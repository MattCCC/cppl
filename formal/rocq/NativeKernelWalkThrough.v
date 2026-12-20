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
From CppL Require Import NativeKernelWalkFresh NativeKernelWalkFreshStep NativeKernelWalkFirstBad.
Import ListNotations.
Local Open Scope Z_scope.


Definition checked_prefix values last :=
  match last with
  | AwaitClone _ _ => False
  | ConstantStop _ => Forall negatable values
  | PendingService req => exists prior z, values = prior ++ [z] /\
      Forall negatable prior /\ (callee req = RemoveSymbol -> z = 0)
  | CoefficientStop _ _ => exists prior z, values = prior ++ [z] /\
      Forall negatable prior /\ ~negatable z
  end.

Lemma prefix_finished : forall tls out last values,
  finish_traversal tls out = Some last ->
  prefix_values values out -> checked_prefix values last.
Proof.
  intros * Run. destruct last as [pc c|req|ip s|e].
  - destruct out as [req|ip s|m r];cbn [finish_traversal] in Run;try discriminate Run.
    destruct (replay_direct _ _ _);discriminate Run.
  - apply finish_waiting in Run. now subst.
  - apply finish_row_error in Run. now subst.
  - apply finish_constant in Run as (m & r & -> & _). exact (fun H => H).
Qed.

Local Opaque replay_machine replay_subtraction replay_direct table_loop.

Theorem execution_values : forall s p q dst tls m r place t answer limit fuel visits last,
  entry_tree s p q dst tls m r place t -> framed_replies place t answer ->
  inserts_zero answer -> m p = 0 -> (cursor_bound t 3 <= limit)%nat ->
  replay_subtraction tls answer limit fuel (caller_frame s p q dst m r) = Some (visits,last) ->
  checked_prefix (map (read_wide m) visits) last.
Proof.
  intros * Entry Frame Zero X Bound Run.
  pose proof Entry as (P & M & R & G & Root & T & Clear).
  destruct (Z.eq_dec (m q) 0) as [Y|Y].
  - destruct (empty_replay _ _ _ _ _ _ _ P M R G X Y) as (exit & Fast & Facts).
    rewrite (replay_direct_exit _ _ _ _ _ _ Fast) in Run. injection Run as <- <-. constructor.
  - assert (Nonempty : t <> Leaf) by (intros ->;exact (Y Root)).
    pose proof (proj1 (subtraction_classified _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Frame Bound Run)) as Prefix.
    destruct (prefix_reaches_loop _ _ _ _ _ _ _ _ _ P M R G X Root T Clear Nonempty)
      as (u & Start & (Linked & _ & Pointer & Layout) & Keep & _).
    rewrite (replay_right_loop _ _ _ _ _ _ Start) in Run.
    apply resume_table_exact in Run as [exit [Loop Finish]].
    assert (Sub : incl visits (tree_order place t)).
    { destruct Prefix as [tail ->]. intros a I. apply in_or_app. now left. }
    rewrite <- (sublist_maps _ _ _ _ Sub (framed_coefficients _ _ _ _ _ T Keep)).
    exact (prefix_finished _ _ _ _ Finish (table_values _ _ _ _ _ _ _ _ _ Frame Zero Linked Prefix Loop)).
Qed.

Theorem scanned_coefficients : forall m ps D, map (read_pair_at m) ps = enc_terms D ->
  map (read_wide m) ps = map snd D.
Proof.
  intros m ps. induction ps as [|p ps IH];intros [|[k v] D] Eq;try discriminate Eq;[reflexivity|].
  injection Eq as Key Value Tail. cbn [map snd]. rewrite Value. f_equal. exact (IH _ Tail).
Qed.

Theorem scanned_last : forall (D : list (nat*Z)) prior z tail,
  map snd D = (prior ++ [z]) ++ tail ->
  exists before k rest, D = before ++ (k,z) :: rest /\ map snd before = prior.
Proof.
  intros * Eq. rewrite <- app_assoc in Eq.
  apply map_eq_app in Eq as (before & rest & -> & Head & Tail).
  destruct rest as [|[k v] rest];[discriminate Tail|].
  injection Tail as -> _. exists before,k,rest. exact (conj eq_refl Head).
Qed.
