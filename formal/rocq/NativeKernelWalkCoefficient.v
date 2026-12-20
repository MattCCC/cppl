From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeX86Traversal NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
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
From CppL Require Import NativeKernelWalkDecode NativeKernelWalkTargets NativeKernelWalkStep NativeKernelWalkErase NativeKernelWalkFirst NativeKernelWalkSibling NativeKernelWalkParent NativeKernelWalkClock NativeKernelWalkKeep.
Import ListNotations.
Local Open Scope Z_scope.

Definition coefficient_ready (s t : cpu) :=
  regs t 1 = low (mem t) (regs s 0) /\ regs t 2 = high (mem t) (regs s 0) /\
  forall i, i <> 1 -> i <> 2 -> regs t i = regs s i.

Theorem coefficient_registers : forall pc s t next,
  execute coefficient_code pc s = Some (t,next) -> coefficient_ready s t.
Proof.
  intros * E. replay_moves E coefficient_decode. subst t. unfold coefficient_ready.
  cbn [regs mem]. unfold low,high,put.
  rewrite !Z.eqb_refl,(proj2 (Z.eqb_neq _ _) (separate_halves (regs s 0))).
  split;[reflexivity|]. split;[reflexivity|].
  intros i A B. now rewrite (proj2 (Z.eqb_neq _ _) A),(proj2 (Z.eqb_neq _ _) B).
Qed.

Theorem coefficient_branch : forall s t next,
  branch_at 117 s = Some (t,next) <-> execute coefficient_code 117 s = Some (t,next).
Proof.
  intros. destruct code_targets as (_ & C & _). unfold branch_at. now rewrite C.
Qed.

Theorem ready_after_coefficient : forall s t next, branch_at 117 s = Some (t,next) ->
  coefficient_ready s t.
Proof. intros * B. exact (coefficient_registers _ _ _ _ (proj1 (coefficient_branch _ _ _) B)). Qed.

Theorem wide_zero : forall l h, word l -> word h ->
  (wide l h = 0 <-> l = 0 /\ h = 0).
Proof.
  intros * A B. unfold wide,signed64. unfold word,radix in *.
  destruct (Z.ltb_spec h (2^63));lia.
Qed.

Theorem entry_zero : forall s t,
  coefficient_ready s t -> data_words (mem t) ->
  (combined (regs t) = 0 <-> read_wide (mem t) (regs s 0) = 0).
Proof.
  intros * [L [H _]] M. unfold combined,read_wide. rewrite merge_zero,L,H.
  symmetry. exact (wide_zero _ _ (M _) (M _)).
Qed.

Theorem live_after_coefficient : forall s t, coefficient_ready s t ->
  regs t 0 = regs s 0 /\ regs t 15 = regs s 15 /\ cursor_keeps (regs s) (regs t).
Proof.
  intros * [_ [_ Keep]]. split;[apply Keep;lia|]. split;[apply Keep;lia|].
  intros i A B C D. exact (Keep i B C).
Qed.
