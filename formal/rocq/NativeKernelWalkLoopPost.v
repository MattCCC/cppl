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
Import ListNotations.
Local Open Scope Z_scope.

Definition ordered_prefix (xs ys : list Z) := exists rest : list Z, ys = xs ++ rest.

Definition loop_post place t (answer : replies) m (r : bank) (visits : list Z) exit :=
  match exit with
  | AtConstant n u =>
      data_words n /\ node_frame m n place t /\ stable_base r u /\ u 15 = 0
  | AwaitTable req => answer req = None /\ request_regs req 7 = r 12 /\
      exists prefix, visits = prefix ++ [requested_node req]
  | RowErrorEdge pc u => pc = 442 /\
      exists req s prefix,
        callee req = InsertSymbol /\ answer req = Some s /\
        visits = prefix ++ [requested_node req] /\
        replay_row s = Some (RowOverflow pc u) /\ ~ fits_i128 (coefficient_delta s)
  end.

Definition reached_constant exit :=
  match exit with AtConstant _ _ => True | _ => False end.

Theorem prefix_refl : forall xs, ordered_prefix xs xs.
Proof. intros. exists []. now rewrite app_nil_r. Qed.

Theorem prefix_one : forall p xs, ordered_prefix [p] (p::xs).
Proof. intros. exists xs. reflexivity. Qed.

Theorem prefix_prepend : forall p xs ys, ordered_prefix xs ys ->
  ordered_prefix (p::xs) (p::ys).
Proof. intros * [rest ->]. exists rest. reflexivity. Qed.

Theorem prefix_distinct : forall xs ys, ordered_prefix xs ys -> NoDup ys -> NoDup xs.
Proof.
  intros * [rest ->] D. induction xs as [|p tail IH];[constructor|].
  inversion D as [|a l F T];subst. constructor;[|exact (IH T)].
  intros I. apply F. apply in_or_app. now left.
Qed.

Theorem loop_post_lift : forall place t answer m n r u visits exit,
  node_frame m n place t -> stable_base r u -> loop_post place t answer n u visits exit ->
  loop_post place t answer m r (r 15::visits) exit.
Proof.
  intros * Frame Base Post. destruct exit as [req|pc z|b w].
  - destruct Post as [Missing [Addr [prefix E]]].
    destruct Base as [_ [_ [S _]]]. split;[exact Missing|]. split;[exact (eq_trans Addr S)|].
    exists (r 15 :: prefix). rewrite E. reflexivity.
  - destruct Post as (Pc & req & s & prefix & C & Call & E & H).
    split;[exact Pc|]. exists req,s,(r 15::prefix). rewrite E. exact (conj C (conj Call (conj eq_refl H))).
  - destruct Post as [W [F [K End]]]. exact (conj W (conj (node_frame_trans _ _ _ _ _ Frame F)
      (conj (stable_base_trans _ _ _ Base K) End))).
Qed.

Theorem loop_post_wait : forall place t answer m r req, framed_replies place t answer ->
  linked_tree m place 0 t -> run_cycle answer m r = Some (WaitingFor req) ->
  loop_post place t answer m r [r 15] (AwaitTable req).
Proof.
  intros * Fr T E. destruct (cycle_waiting _ _ _ _ _ _ Fr T E) as [Missing [Node Addr]].
  split;[exact Missing|]. split;[exact Addr|]. exists []. now rewrite Node.
Qed.

Theorem loop_post_error : forall place t answer m r pc z, framed_replies place t answer ->
  linked_tree m place 0 t -> run_cycle answer m r = Some (CoefficientError pc z) ->
  loop_post place t answer m r [r 15] (RowErrorEdge pc z).
Proof.
  intros * Fr T E. destruct (cycle_exact _ _ _ _ _ _ Fr T E) as (Pc & s & I & Hit & Bad).
  split;[exact Pc|]. exists (insert_request m r),s,[].
  exact (conj eq_refl (conj I (conj eq_refl (conj Hit Bad)))).
Qed.
