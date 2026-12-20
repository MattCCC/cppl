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

Definition requested_node req :=
  match callee req with InsertSymbol => request_regs req 2 | RemoveSymbol => request_regs req 6 end.

Definition cycle_post place t (answer : replies) m (r : bank) out :=
  match out with
  | WaitingFor req => answer req = None /\ requested_node req = r 15 /\
      request_regs req 7 = r 12 /\
      return_offset req = match callee req with InsertSymbol => 117 | RemoveSymbol => 163 end
  | CoefficientError pc u => pc = 442 /\
      exists s, answer (insert_request m r) = Some s /\
        replay_row s = Some (RowOverflow pc u) /\ ~ fits_i128 (coefficient_delta s)
  | AdvanceFrom n next =>
      data_words n /\ stable_return r next /\ node_frame m n place t
  end.

Local Opaque replay_row run_cycle.

Theorem cycle_progress : forall place t answer m r,
  framed_replies place t answer -> linked_tree m place 0 t ->
  exists out, run_cycle answer m r = Some out /\ cycle_post place t answer m r out.
Proof.
  intros * Fr T. destruct (answer (insert_request m r)) as [s|] eqn:I.
  - destruct (service_insert _ _ _ _ _ _ Fr T I) as (Pre & Keep & F).
    pose proof (proj1 Pre) as M.
    destruct (row_execution _ M) as (e & E & _).
    pose proof (row_exit_addresses _ _ M E) as Pc.
    destruct e as [pc u|pc args u|pc next u]; cbn in Pc;subst pc.
    + exists (CoefficientError 442 u). split;[exact (cycle_overflow _ _ _ _ _ _ I E)|].
      split;[reflexivity|]. exists s. exact (conj I (conj E
        (proj1 (row_overflow_exact _ M) (ex_intro _ u E)))).
    + destruct (answer (erase_request u args)) as [after|] eqn:R.
      * exists (AdvanceFrom (mem after) (regs after)).
        exact (conj (supplied_remove _ _ _ _ _ _ _ I E R)
          (insert_remove_keeps _ _ _ _ _ _ _ _ _ Fr T I E R)).
      * exists (WaitingFor (erase_request u args)).
        split;[exact (missing_remove _ _ _ _ _ _ I E R)|].
        destruct (row_remove_arguments _ _ _ _ M E) as (_ & D & A & _).
        destruct Keep as [[_ [_ [S _]]] Y].
        exact (conj R (conj (eq_trans A Y) (conj (eq_trans D S) eq_refl))).
    + exists (AdvanceFrom (mem u) next).
      exact (conj (cycle_nonzero _ _ _ _ _ _ I E)
        (insert_move_keeps _ _ _ _ _ _ _ _ Fr T I E)).
  - exists (WaitingFor (insert_request m r)).
    exact (conj (missing_insert _ _ _ I) (conj I (conj eq_refl (conj eq_refl eq_refl)))).
Qed.

Theorem cycle_exact : forall place t answer m r out, framed_replies place t answer ->
  linked_tree m place 0 t -> run_cycle answer m r = Some out -> cycle_post place t answer m r out.
Proof.
  intros * Fr T E. destruct (cycle_progress _ _ _ _ r Fr T) as (res & Run & Post).
  rewrite E in Run. injection Run as <-. exact Post.
Qed.

Theorem cycle_frame : forall place t answer m r n next, framed_replies place t answer ->
  linked_tree m place 0 t -> run_cycle answer m r = Some (AdvanceFrom n next) ->
  linked_tree n place 0 t /\ data_words n /\ stable_return r next /\
  map (read_wide n) (tree_order place t) = map (read_wide m) (tree_order place t).
Proof.
  intros * Fr T E. destruct (cycle_exact _ _ _ _ _ _ Fr T E) as [W [K F]].
  exact (conj (links_frame _ _ _ _ _ T F)
    (conj W (conj K (framed_coefficients _ _ _ _ _ T F)))).
Qed.

Theorem cycle_waiting : forall place t answer m r req, framed_replies place t answer ->
  linked_tree m place 0 t -> run_cycle answer m r = Some (WaitingFor req) ->
  answer req = None /\ requested_node req = r 15 /\ request_regs req 7 = r 12.
Proof.
  intros * Fr T E. destruct (cycle_exact _ _ _ _ _ _ Fr T E) as (A & B & C & _).
  exact (conj A (conj B C)).
Qed.

Theorem cycle_failed : forall place t answer m r pc u, framed_replies place t answer ->
  linked_tree m place 0 t -> run_cycle answer m r = Some (CoefficientError pc u) ->
  pc = 442 /\ exists s, answer (insert_request m r) = Some s /\
    ~fits_i128 (coefficient_delta s) /\
    read_wide (mem u) (regs s 0) = convert (KI 128) (coefficient_delta s).
Proof.
  intros * Fr T E. destruct (cycle_exact _ _ _ _ _ _ Fr T E) as (Pc & s & I & Hit & Bad).
  destruct (service_insert _ _ _ _ _ _ Fr T I) as [Pre _].
  split;[exact Pc|]. exists s.
  exact (conj I (conj Bad (proj1 (row_result_value _ _ (proj1 Pre) Hit)))).
Qed.
