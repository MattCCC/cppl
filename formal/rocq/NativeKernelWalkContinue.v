From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeKernelOrderedTable NativeX86Traversal NativeCxxHeap NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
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
Import ListNotations.
Local Open Scope Z_scope.

Definition continuable s place t :=
  data_words (mem s) /\ field_fits (regs s 0) /\
  apart_tree (regs s 0) place t /\ linked_tree (mem s) place 0 t.

Definition cursor_after_row limit e :=
  match e with
  | RowAdvance pc r t => seek (mem t) limit (AtInstruction pc r false)
  | _ => None
  end.

Theorem row_next_position : forall s place t i a pc r u,
  continuable s place t -> nth_error (cells t) i = Some a -> regs s 15 = place a ->
  replay_row s = Some (RowAdvance pc r u) ->
  let after := option_map place (nth_error (cells t) (S i)) in
  exists next flag,
    cursor_after_row (cursor_bound t 3) (RowAdvance pc r u) =
      Some (AtInstruction (destination_pc after) next flag) /\
    at_successor next after /\ cursor_keeps (regs s) next.
Proof.
  intros * [M [P [Apart T]]] A Addr E. cbv zeta.
  pose proof (row_preserves_links _ _ _ _ M P Apart T E) as Links.
  pose proof (indexed_cell _ _ _ _ _ Links A) as Follow.
  destruct (row_advance_registers _ _ _ _ M E) as (-> & Same & Keep & _).
  destruct (next_cursor_ready _ _ _ _ Follow r (eq_trans Same Addr)) as (next & flag & H & Target & K).
  exists next,flag. exact (conj H (conj Target (cursor_transitive _ _ _ Keep K))).
Qed.

Theorem row_next_call : forall s place t i a b pc r u,
  continuable s place t -> nth_error (cells t) i = Some a ->
  nth_error (cells t) (S i) = Some b -> regs s 15 = place a ->
  replay_row s = Some (RowAdvance pc r u) ->
  exists next flag args, cursor_after_row (cursor_bound t 3) (RowAdvance pc r u) =
    Some (AtInstruction 104 next flag) /\
    walk_steps (mem u) 4 (AtInstruction 104 next flag) = Some (BeforeCall InsertSymbol 117 args) /\
    args 2 = place b /\ args 7 = regs s 12 /\ args 6 = 0.
Proof.
  intros * Input A B Addr E.
  pose proof (row_next_position _ _ _ _ _ _ _ _ Input A Addr E) as Result.
  rewrite B in Result. destruct Result as (next & flag & Hit & Target & Keep).
  exists next,flag,(insert_regs next).
  split;[exact Hit|]. split;[exact (insert_entry _ _ _)|].
  exact (conj Target (conj (Keep 12 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) eq_refl)).
Qed.

Theorem row_last_constant : forall s place t i a pc r u,
  continuable s place t -> nth_error (cells t) i = Some a ->
  nth_error (cells t) (S i) = None -> regs s 15 = place a ->
  replay_row s = Some (RowAdvance pc r u) ->
  exists next flag, cursor_after_row (cursor_bound t 3) (RowAdvance pc r u) =
    Some (AtInstruction 212 next flag) /\
    next 15 = 0 /\ next 4 = regs s 4 /\ next 14 = regs s 14.
Proof.
  intros * Input A B Addr E.
  pose proof (row_next_position _ _ _ _ _ _ _ _ Input A Addr E) as Result.
  rewrite B in Result. destruct Result as (next & flag & Hit & Target & Keep).
  exists next,flag. split;[exact Hit|]. split;[exact Target|].
  destruct (cursor_registers _ _ Keep) as (_ & X & _ & _ & _ & Y). exact (conj X Y).
Qed.

Theorem row_continues_exact : forall s place t i a e,
  continuable s place t -> nth_error (cells t) i = Some a -> regs s 15 = place a ->
  replay_row s = Some e ->
  ((exists st, cursor_after_row (cursor_bound t 3) e = Some st) <->
    fits_i128 (coefficient_delta s) /\ coefficient_delta s <> 0).
Proof.
  intros * Input A Addr E. rewrite <- (row_advance_exact _ (proj1 Input)). split.
  - intros [st Hit]. destruct e as [pc u|pc args u|pc r u];try discriminate Hit.
    destruct (row_advance_registers _ _ _ _ (proj1 Input) E) as [-> _].
    exists r,u. exact E.
  - intros (r & u & Run). rewrite Run in E. injection E as <-.
    destruct (row_next_position _ _ _ _ _ _ _ _ Input A Addr Run) as (next & flag & H & _).
    eexists. exact H.
Qed.
