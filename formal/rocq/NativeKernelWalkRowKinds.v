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
From CppL Require Import NativeKernelWalkCoefficient NativeKernelWalkRowBlock.
From CppL Require Import NativeKernelWalkRowExit.
Import ListNotations.
Local Open Scope Z_scope.

Local Opaque replay_row.

Theorem row_overflow_exact : forall s, data_words (mem s) ->
  ((exists t, replay_row s = Some (RowOverflow 442 t)) <-> ~fits_i128 (coefficient_delta s)).
Proof.
  intros * M. destruct (row_execution _ M) as (e & Run & E & _).
  rewrite Run,E. unfold expected_row. rewrite <- fits_i128_exact.
  destruct (in_kind _ _);[|split;[discriminate|intro;eexists;reflexivity]].
  destruct (coefficient_delta s =? 0);split;try (intros [t Bad];discriminate Bad);tauto.
Qed.

Theorem row_remove_exact : forall s, data_words (mem s) ->
  ((exists args t, replay_row s = Some (RowRemove 163 args t)) <->
    read_wide (mem s) (regs s 0) = read_wide (mem s) (regs s 15)).
Proof.
  intros * M. destruct (row_execution _ M) as (e & Run & E & _).
  rewrite Run,E. unfold expected_row. split.
  - intros (args & t & Hit). destruct (in_kind _ _) in Hit;[|discriminate Hit].
    destruct (Z.eqb_spec (coefficient_delta s) 0) as [Eq|] ;[|discriminate Hit].
    unfold coefficient_delta in Eq. lia.
  - intro Eq. unfold coefficient_delta. rewrite Eq,Z.sub_diag.
    eexists. eexists. reflexivity.
Qed.

Theorem row_advance_exact : forall s, data_words (mem s) ->
  ((exists r t, replay_row s = Some (RowAdvance 163 r t)) <->
    fits_i128 (coefficient_delta s) /\ coefficient_delta s <> 0).
Proof.
  intros * M. destruct (row_execution _ M) as (e & Run & E & _).
  rewrite Run,E. unfold expected_row. rewrite <- fits_i128_exact. split.
  - intros (r & t & H). destruct (in_kind _ _);[|discriminate H].
    destruct (Z.eqb_spec (coefficient_delta s) 0);[discriminate H|auto].
  - intros [Good NZ]. rewrite Good,(proj2 (Z.eqb_neq _ _) NZ). eexists. eexists. reflexivity.
Qed.

Theorem row_remove_arguments : forall s pc args t, data_words (mem s) ->
  replay_row s = Some (RowRemove pc args t) ->
  pc = 163 /\ args 7 = regs s 12 /\ args 6 = regs s 15 /\ read_wide (mem t) (regs s 0) = 0.
Proof.
  intros * M Run. pose proof (row_output _ _ M Run) as [E [Ready [_ [V _]]]].
  cbn [row_cpu] in E,Ready,V. unfold expected_row in E.
  destruct (in_kind _ _) eqn:Ok;[|discriminate E].
  destruct (Z.eqb_spec (coefficient_delta s) 0) as [Zero|];[|discriminate E].
  injection E as -> ->. rewrite (convert_in_kind _ _ Ok),Zero in V.
  destruct Ready as [_ [_ K]]. split;[reflexivity|]. split;[exact (K 12 ltac:(lia) ltac:(lia))|].
  exact (conj (K 15 ltac:(lia) ltac:(lia)) V).
Qed.

Theorem row_advance_registers : forall s pc r t, data_words (mem s) ->
  replay_row s = Some (RowAdvance pc r t) ->
  pc = 163 /\ r 15 = regs s 15 /\ cursor_keeps (regs s) r /\
  read_wide (mem t) (regs s 0) = coefficient_delta s.
Proof.
  intros * M Run. pose proof (row_output _ _ M Run) as [E [Ready [_ [V _]]]].
  cbn [row_cpu] in E,Ready,V. unfold expected_row in E.
  destruct (in_kind _ _) eqn:Ok;[|discriminate E].
  destruct (coefficient_delta s =? 0);[discriminate E|]. injection E as -> ->.
  rewrite (convert_in_kind _ _ Ok) in V.
  destruct (live_after_coefficient _ _ Ready) as [_ [F Keep]].
  split;[reflexivity|]. split;[exact F|]. split;[|exact V].
  intros i A B C D. unfold merged_regs,put. rewrite (proj2 (Z.eqb_neq _ _) B). exact (Keep i A B C D).
Qed.
