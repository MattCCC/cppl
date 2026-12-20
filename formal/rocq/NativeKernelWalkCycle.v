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
Import ListNotations.
Local Open Scope Z_scope.

Inductive cycle_result :=
| WaitingFor (req : table_request)
| CoefficientError (pc : Z) (t : cpu)
| AdvanceFrom (m r : bank).

Definition after_update (answer : replies) e :=
  match e with
  | RowOverflow pc t => Some (CoefficientError pc t)
  | RowAdvance 163 r t => Some (AdvanceFrom (mem t) r)
  | RowRemove 163 args t =>
    let req := erase_request t args in
    match answer req with
    | None => Some (WaitingFor req)
    | Some s => Some (AdvanceFrom (mem s) (regs s))
    end
  | _ => None
  end.

Definition after_insert (answer : replies) req :=
  match answer req with
  | None => Some (WaitingFor req)
  | Some s =>
      match replay_row s with
      | Some e => after_update answer e
      | None => None
      end
  end.

Definition run_cycle answer m r :=
  match walk_steps m 4 (AtInstruction 104 r false) with
  | Some (BeforeCall InsertSymbol ret args) =>
      after_insert answer (Request InsertSymbol ret args m)
  | _ => None
  end.

Local Opaque replay_row.

Theorem cycle_insert : forall answer m r,
  run_cycle answer m r = after_insert answer (insert_request m r).
Proof. intros. unfold run_cycle. rewrite insert_entry. reflexivity. Qed.

Theorem missing_insert : forall (answer : replies) m r,
  answer (insert_request m r) = None ->
  run_cycle answer m r = Some (WaitingFor (insert_request m r)).
Proof. intros * E. rewrite cycle_insert. unfold after_insert. now rewrite E. Qed.

Theorem supplied_insert : forall (answer : replies) m r s e,
  answer (insert_request m r) = Some s -> replay_row s = Some e ->
  run_cycle answer m r = after_update answer e.
Proof. intros * I E. rewrite cycle_insert. unfold after_insert. now rewrite I,E. Qed.

Theorem cycle_overflow : forall (answer : replies) m r s pc u,
  answer (insert_request m r) = Some s -> replay_row s = Some (RowOverflow pc u) ->
  run_cycle answer m r = Some (CoefficientError pc u).
Proof. intros * I E. rewrite (supplied_insert _ _ _ _ _ I E). reflexivity. Qed.

Theorem cycle_nonzero : forall (answer : replies) m r s u next,
  answer (insert_request m r) = Some s -> replay_row s = Some (RowAdvance 163 next u) ->
  run_cycle answer m r = Some (AdvanceFrom (mem u) next).
Proof. intros * I E. rewrite (supplied_insert _ _ _ _ _ I E). reflexivity. Qed.

Theorem missing_remove : forall (answer : replies) m r s u args,
  answer (insert_request m r) = Some s -> replay_row s = Some (RowRemove 163 args u) ->
  answer (erase_request u args) = None ->
  run_cycle answer m r = Some (WaitingFor (erase_request u args)).
Proof.
  intros * I E R. rewrite (supplied_insert _ _ _ _ _ I E). cbn [after_update]. now rewrite R.
Qed.

Theorem supplied_remove : forall (answer : replies) m r s u args after,
  answer (insert_request m r) = Some s -> replay_row s = Some (RowRemove 163 args u) ->
  answer (erase_request u args) = Some after ->
  run_cycle answer m r = Some (AdvanceFrom (mem after) (regs after)).
Proof.
  intros * I E R. rewrite (supplied_insert _ _ _ _ _ I E). cbn [after_update]. now rewrite R.
Qed.
