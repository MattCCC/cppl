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
Import ListNotations.
Local Open Scope Z_scope.


(* Both the direct branch and the tree walk use the same result
   representation. Only a nonempty walk can return a new table root. *)
Definition constant_bytes s dst pc r delta e :=
  match e with
  | TakenOverflow ip t =>
      ip = 246 /\ ~ fits_i128 delta /\
      spells true (KI 128) (octets 16 (view (mem t)) (s+16)) (convert (KI 128) delta)
  | StoredExit ip out (Back target final) =>
      ip = 407 /\ fits_i128 delta /\ (exists root, returned_bytes out dst root delta) /\
      target = pc /\ preserved_registers s dst r final
  | StoredExit _ _ (GuardFailure _) => False
  end.

Theorem loop_constant_bytes : forall s dst m r delta e,
  room_for_frames s -> protected_exit s dst m r delta e ->
  constant_bytes s dst (m (frame_location s 136)) r delta e.
Proof.
  intros * Room Result. destruct e as [ip t|ip out [bad|target final]].
  - destruct Result as (Here & Bad & Read & Words).
    split;[exact Here|]. split;[exact Bad|]. rewrite <- Read.
    exact (field_representation _ _ Words (frames_hold_constant _ Room)).
  - exact (proj2 (proj2 (proj2 Result))).
  - exact Result.
Qed.

Theorem direct_constant_bytes : forall s dst m r delta e,
  replayed_exit s dst m r (convert (KI 128) delta) (in_kind (KI 128) delta) e ->
  constant_bytes s dst (m (frame_location s 136)) r delta e.
Proof.
  intros * Result. destruct e as [ip t|ip out [bad|target final]].
  - destruct Result as (Here & Bad & Read).
    split;[exact Here|]. split;[rewrite <- fits_i128_exact;congruence|exact Read].
  - exact Result.
  - destruct Result as (Here & Fits & Read & Target & Keep).
    rewrite (convert_in_kind _ _ Fits) in Read.
    split;[exact Here|]. split;[exact (proj1 (fits_i128_exact _) Fits)|].
    split;[now exists 0|exact (conj Target Keep)].
Qed.

Local Opaque replay_machine replay_subtraction replay_direct table_loop.

Theorem protected_constant_bytes : forall s x y dst tls m r place t offer limit visits e,
  entry_tree s x y dst tls m r place t -> m x = 0 ->
  (cursor_bound t 3 <= limit)%nat ->
  protected_subtraction s y tls place t offer limit (caller_frame s x y dst m r) =
    Some (visits,ConstantStop e) ->
  visits = tree_order place t /\
  constant_bytes s dst (m (frame_location s 136)) r (read_wide m x - read_wide m y) e.
Proof.
  intros * Entry X Bound Run.
  assert (Cases : t = Leaf \/ t <> Leaf) by (destruct t;[left;reflexivity|right;discriminate]).
  destruct Cases as [->|Nonempty].
  - destruct Entry as (P & M & R & G & Root & _).
    destruct (empty_replay _ _ _ _ _ _ _ P M R G X Root) as (exit & Fast & Facts).
    unfold protected_subtraction,guarded_subtraction in Run.
    rewrite (replay_direct_exit _ _ _ _ _ _ Fast) in Run. injection Run as <- ->.
    split;[reflexivity|]. exact (direct_constant_bytes _ _ _ _ _ _ Facts).
  - destruct (guarded_original _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Nonempty Bound Run)
      as [Visits Exit]. split;[exact Visits|].
    exact (loop_constant_bytes _ _ _ _ _ _ (placement_stack _ _ _ _ (proj1 Entry)) Exit).
Qed.
