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
Import ListNotations.
Local Open Scope Z_scope.

Definition table_report tls (answer : replies) m (r : bank) place t visits result :=
  ordered_prefix visits (tree_order place t) /\ NoDup visits /\
  match result with
  | AwaitClone _ _ => False
  | PendingService req =>
      answer req = None /\ request_regs req 7 = r 4 /\
      exists prefix, visits = prefix ++ [requested_node req]
  | CoefficientStop pc z =>
      pc = 442 /\ exists req s prefix, callee req = InsertSymbol /\
        answer req = Some s /\ visits = prefix ++ [requested_node req] /\
        replay_row s = Some (RowOverflow pc z) /\ ~ fits_i128 (coefficient_delta s)
  | ConstantStop e =>
      visits = tree_order place t /\
      exists n u, node_frame m n place t /\ last_layout (at_last_block n u) /\
        stable_base (seeded_regs r) u /\ u 15 = 0 /\
        replay_direct tls 212 (at_last_block n u) = Some e /\ last_exit tls (at_last_block n u) e
  end.

Local Opaque replay_machine run_loop table_loop replay_direct.

Theorem table_resume_report : forall tls answer limit fuel u place t visits result,
  loop_input place t (mem u) (regs u) -> framed_replies place t answer ->
  (cursor_bound t 3 <= limit)%nat ->
  resume_table tls answer limit fuel u = Some (visits,result) ->
  table_report tls answer (mem u) (regs u) place t visits result.
Proof.
  intros * Input Fr Bound Run. pose proof (loop_input_words _ _ _ _ Input) as M.
  destruct Input as [T [N [Root L]]].
  apply resume_table_exact in Run as (exit & E & F).
  destruct (table_loop_post _ _ _ _ _ _ _ _ _ Fr T M N Root Bound E) as (Pre & D & All & Post).
  split;[exact Pre|]. split;[exact D|].
  destruct result as [pc c|req|ip v|e].
  - destruct exit;cbn [finish_traversal] in F;try discriminate F.
    destruct (replay_direct _ _ _) in F;discriminate F.
  - apply finish_waiting in F. subst exit. exact Post.
  - apply finish_row_error in F. subst exit. exact Post.
  - apply finish_constant in F as (n & r & -> & Hit).
    destruct (loop_done _ _ _ _ _ _ _ _ _ _ Fr T L N Root Bound E)
      as (Eq & Frame & Layout & K & End).
    split;[exact Eq|]. exists n,r.
    exact (conj Frame (conj Layout (conj K (conj End (conj Hit (last_exit_exact _ _ _ Layout Hit)))))).
Qed.

Theorem nonempty_replay : forall s x y dst tls m r place t answer limit fuel visits last,
  entry_tree s x y dst tls m r place t -> framed_replies place t answer ->
  m x = 0 -> t <> Leaf -> (cursor_bound t 3 <= limit)%nat ->
  replay_subtraction tls answer limit fuel (caller_frame s x y dst m r) = Some (visits,last) ->
  exists u, replay_machine tls (caller_frame s x y dst m r) = Some (TablePending 89 u) /\
    node_frame m (mem u) place t /\ ready_at s x y dst r (regs u) /\
    table_report tls answer (mem u) (regs u) place t visits last.
Proof.
  intros * (P & M & R & G & Root & T & Clear) Fr X N Bound Run.
  destruct (prefix_reaches_loop _ _ _ _ _ _ _ _ _ P M R G X Root T Clear N)
    as (u & Step & Input & Frame & Ready).
  rewrite (replay_right_loop _ _ _ _ _ _ Step) in Run.
  exists u. exact (conj Step (conj Frame (conj Ready
    (table_resume_report _ _ _ _ _ _ _ _ _ Input Fr Bound Run)))).
Qed.
