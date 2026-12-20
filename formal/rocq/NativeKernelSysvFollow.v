From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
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
Import ListNotations.
Local Open Scope Z_scope.

Definition as_stop e :=
  match e with
  | TakenOverflow pc v => OverflowEdge pc v
  | StoredExit pc out _ => ResultStored pc out
  end.

Theorem exit_reaches_stop : forall tls s u ip e, branch_at 44 s = Some (u,ip) ->
  replay_direct tls ip u = Some e -> after_copy s = Some (as_stop e).
Proof.
  intros * Branch. unfold after_copy. rewrite Branch.
  destruct e as [pc v|pc out tr].
  - rewrite direct_overflow_exact. intros [A B]. now rewrite A,B.
  - rewrite direct_store_exact. intros (t & target & A & B & C).
    apply exit_store_exact in C as [D _]. now rewrite A,B,D.
Qed.

Theorem empty_trace_branches : forall s u t, empty_trace 44 s u t <->
  branch_at 44 s = Some (u,222) /\
  branch_at 222 u = Some (t,if ofl t then 246 else 388).
Proof.
  intros. destruct code_targets as (C & _ & _ & D & _).
  unfold empty_trace,branch_at. rewrite C,D.
  change (offset 44 0xb2) with 222. destruct (ofl t);reflexivity.
Qed.

Theorem empty_store_target : forall s u t out pc,
  empty_trace 44 s u t -> ofl t = false ->
  after_copy s = Some (ResultStored pc out) -> store_at 388 t = Some (out,pc).
Proof.
  intros * T F. apply empty_trace_branches in T as [A B].
  rewrite F in B. unfold after_copy. rewrite A,B,F.
  destruct (store_at 388 t) as [[m target]|];[|discriminate].
  injection 1 as -> ->. reflexivity.
Qed.

Theorem empty_replay_return : forall tls s u t out pc r tr,
  empty_trace 44 s u t -> ofl t = false ->
  after_copy s = Some (ResultStored pc out) -> registers_after_store 388 t = Some r ->
  run_epilogue pc tls out r = Some tr ->
  replay_direct tls 222 u = Some (StoredExit pc out tr).
Proof.
  intros * T F A R E. pose proof (empty_store_target _ _ _ _ _ T F A) as W.
  apply empty_trace_branches in T as [_ B]. rewrite F in B.
  apply direct_store_exact. exists t,388. split;[exact B|]. split;[exact F|].
  apply exit_store_exact. split;[exact W|now exists r].
Qed.

Theorem replay_error_edge : forall tls s u ip pc t,
  branch_at 44 s = Some (u,ip) ->
  (after_copy s = Some (OverflowEdge pc t) <-> replay_direct tls ip u = Some (TakenOverflow pc t)).
Proof.
  intros * B. split;[|exact (exit_reaches_stop tls s u ip (TakenOverflow pc t) B)].
  unfold after_copy. rewrite B,direct_overflow_exact.
  destruct (branch_at ip u) as [[v target]|];[|discriminate]. destruct (ofl v) eqn:F.
  - injection 1 as -> ->. auto.
  - destruct (store_at target v) as [[out next]|];discriminate.
Qed.
