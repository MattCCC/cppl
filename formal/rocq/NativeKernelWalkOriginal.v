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
From CppL Require Import NativeKernelWalkEpilogue.
Import ListNotations.
Local Open Scope Z_scope.


Local Opaque replay_machine replay_subtraction replay_direct table_loop.

(* Reconstruct the operands and the stack values from before dispatch.
   The final table root still comes from the modeled mutation services. *)
Theorem nonempty_original : forall s x y dst tls m r place t answer limit fuel visits e,
  entry_tree s x y dst tls m r place t -> framed_replies place t answer ->
  protects (walk_words s y) answer ->
  m x = 0 -> t <> Leaf -> (cursor_bound t 3 <= limit)%nat ->
  replay_subtraction tls answer limit fuel (caller_frame s x y dst m r) =
    Some (visits,ConstantStop e) ->
  visits = tree_order place t /\
  protected_exit s dst m r (read_wide m x - read_wide m y) e.
Proof.
  intros * (P & M & R & G & Root & T & Clear) Frame Protected X Nonempty Bound Run.
  destruct (prefix_reaches_loop _ _ _ _ _ _ _ _ _ P M R G X Root T Clear Nonempty)
    as (u & Start & (Linked & _ & Pointer & Layout) & _ & Ready).
  destruct (pending_values _ _ _ _ _ _ _ _ P M R G X Start)
    as ((_ & _ & Left & Right & _) & Saved).
  rewrite (replay_right_loop _ _ _ _ _ _ Start) in Run.
  apply resume_table_exact in Run as [exit [Loop Finish]].
  apply finish_constant in Finish as (n & v & -> & End).
  destruct (loop_done _ _ _ _ _ _ _ _ _ _ Frame Linked Layout Nonempty Pointer Bound Loop)
    as (Visited & _ & Final & _).
  split;[exact Visited|].
  pose proof (table_keeps_words _ _ _ _ _ _ _ _ Protected Loop) as Kept.
  change (unchanged (walk_words s y) (mem u) n) in Kept.
  pose proof (saved_across_walk s x y dst tls m r (mem u) n Saved Kept) as Restored.
  destruct (loop_done_stack _ _ _ _ _ _ _ _ _ _ Frame Linked Layout Nonempty Pointer Bound Loop)
    as (D & SP & _ & Y).
  destruct Ready as (D0 & SP0 & Y0 & _).
  assert (Delta : last_delta (at_last_block n v) = read_wide m x - read_wide m y).
  { rewrite (loop_done_difference _ _ _ _ _ _ _ _ _ _ Frame Linked Layout Nonempty Pointer Bound Loop).
    destruct (kept_constants _ _ _ _ Kept) as [L H].
    rewrite SP0,Y0,L,H,Left,Right. reflexivity. }
  exact (protected_terminal s x y dst tls m r n (at_last_block n v) _ _
    (placement_stack _ _ _ _ P) (proj1 Final) Restored (eq_trans D D0) (eq_trans SP SP0)
    eq_refl Delta (last_exit_exact _ _ _ Final End)).
Qed.

Definition protected_subtraction s y tls place t offers limit entry :=
  guarded_subtraction tls place t (protect_offers (walk_words s y) offers) limit entry.

Theorem guarded_original : forall s x y dst tls m r place t offer limit visits e,
  entry_tree s x y dst tls m r place t -> t <> Leaf -> (cursor_bound t 3 <= limit)%nat ->
  protected_subtraction s y tls place t offer limit (caller_frame s x y dst m r) =
    Some (visits,ConstantStop e) ->
  visits = tree_order place t /\
  protected_exit s dst m r (read_wide m x - read_wide m y) e.
Proof.
  intros * Entry Nonempty Bound Run.
  pose proof (checked_services_framed place t (protect_offers (walk_words s y) offer)) as Frame.
  pose proof (protected_safe (walk_words s y) place t offer) as Protected.
  pose proof (subtraction_classified _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Frame Bound Run)
    as (_ & _ & X & _).
  exact (nonempty_original _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Frame Protected X Nonempty Bound Run).
Qed.
