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
Import ListNotations.
Local Open Scope Z_scope.

Inductive walk_exit :=
| AwaitTable (req : table_request)
| RowErrorEdge (pc : Z) (u : cpu)
| AtConstant (m r : bank).

Definition prepend_visit p (rest : option (list Z * walk_exit)) :=
  match rest with Some (xs,terminal) => Some (p::xs,terminal) | None => None end.

(* The cycle clock decreases only when an insert site is reached.
   Each successor search has a separate bound. *)
Fixpoint run_loop answer limit (fuel : nat) m st : option (list Z * walk_exit) :=
  match st with
  | AtInstruction 212 r _ => Some ([],AtConstant m r)
  | AtInstruction 104 r _ =>
      match fuel with
      | O => None
      | S k =>
          match run_cycle answer m r with
          | Some (WaitingFor req) => Some ([r 15],AwaitTable req)
          | Some (CoefficientError pc u) => Some ([r 15],RowErrorEdge pc u)
          | Some (AdvanceFrom n next) =>
              match next_cursor n limit next with
              | Some u => prepend_visit (r 15) (run_loop answer limit k n u)
              | None => None
              end
          | None => None
          end
      end
  | _ => None
  end.

Local Opaque run_cycle next_cursor.
Theorem loop_constant : forall answer limit fuel m r zf,
  run_loop answer limit fuel m (AtInstruction 212 r zf) = Some ([],AtConstant m r).
Proof. intros answer limit [] m r zf;reflexivity. Qed.

Theorem loop_empty_clock : forall answer limit m r zf,
  run_loop answer limit 0 m (AtInstruction 104 r zf) = None.
Proof. reflexivity. Qed.

Theorem loop_wait : forall answer limit k m r zf req,
  run_cycle answer m r = Some (WaitingFor req) ->
  run_loop answer limit (S k) m (AtInstruction 104 r zf) = Some ([r 15],AwaitTable req).
Proof. intros * C. cbn [run_loop]. now rewrite C. Qed.

Theorem loop_error : forall answer limit k m r zf pc u,
  run_cycle answer m r = Some (CoefficientError pc u) ->
  run_loop answer limit (S k) m (AtInstruction 104 r zf) = Some ([r 15],RowErrorEdge pc u).
Proof. intros * C. cbn [run_loop]. now rewrite C. Qed.

Theorem loop_next : forall answer limit k m r zf n next st,
  run_cycle answer m r = Some (AdvanceFrom n next) -> next_cursor n limit next = Some st ->
  run_loop answer limit (S k) m (AtInstruction 104 r zf) =
    prepend_visit (r 15) (run_loop answer limit k n st).
Proof. intros * C N. cbn [run_loop]. now rewrite C,N. Qed.

Theorem loop_cons : forall answer limit k m r zf n next st xs terminal,
  run_cycle answer m r = Some (AdvanceFrom n next) -> next_cursor n limit next = Some st ->
  run_loop answer limit k n st = Some (xs,terminal) ->
  run_loop answer limit (S k) m (AtInstruction 104 r zf) = Some (r 15::xs,terminal).
Proof.
  intros * C N E. rewrite (loop_next _ _ _ _ _ _ _ _ _ C N),E. reflexivity.
Qed.
