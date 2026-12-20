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
From CppL Require Import NativeKernelWalkCoefficient.
Import ListNotations.
Local Open Scope Z_scope.

Definition coefficient_delta s := read_wide (mem s) (regs s 0) - read_wide (mem s) (regs s 15).

Definition coefficient_post s t :=
  let d := coefficient_delta s in
  coefficient_ready s t /\ negb (ofl t) = in_kind (KI 128) d /\
  read_wide (mem t) (regs s 0) = convert (KI 128) d /\
  data_words (mem t) /\
  (forall a, a <> offset (regs s 0) 16 -> a <> offset (regs s 0) 24 -> mem t a = mem s a).

Definition coefficient_pc s := if in_kind (KI 128) (coefficient_delta s) then 147 else 442.

Theorem run_coefficient : forall s, data_words (mem s) ->
  exists t, branch_at 117 s = Some (t,coefficient_pc s) /\ coefficient_post s t.
Proof.
  intros * M. destruct (coefficient_execution 117 s M) as (t & E & Data).
  assert (Pc : offset 117 (if in_kind (KI 128) (coefficient_delta s) then 0x1e else 0x145)
    = coefficient_pc s).
  { unfold coefficient_pc. destruct (in_kind _ _);reflexivity. }
  unfold coefficient_delta in Pc. rewrite Pc in E. exists t.
  exact (conj (proj2 (coefficient_branch _ _ _) E)
    (conj (coefficient_registers _ _ _ _ E) Data)).
Qed.

Theorem coefficient_exact : forall s t pc, data_words (mem s) ->
  branch_at 117 s = Some (t,pc) -> pc = coefficient_pc s /\ coefficient_post s t.
Proof.
  intros * M Step. destruct (run_coefficient _ M) as (u & E & Post).
  rewrite Step in E. injection E as -> ->. exact (conj eq_refl Post).
Qed.

Theorem coefficient_merge : forall s t, coefficient_post s t ->
  (combined (regs t) = 0 <-> convert (KI 128) (coefficient_delta s) = 0).
Proof.
  intros * [R [_ [Value [W _]]]]. rewrite (entry_zero _ _ R W),Value. reflexivity.
Qed.

Theorem coefficient_bounded : forall s, data_words (mem s) ->
  -(2^128) < coefficient_delta s < 2^128.
Proof.
  intros * W. unfold coefficient_delta. apply difference_range;
    apply fits_i128_exact;apply wide_range;apply W.
Qed.

Theorem coefficient_wrapped : forall s t, data_words (mem s) -> coefficient_post s t ->
  (combined (regs t) = 0 <-> coefficient_delta s = 0).
Proof.
  intros * M H. rewrite (coefficient_merge _ _ H).
  pose proof (coefficient_bounded _ M) as Bound.
  unfold convert. destruct (in_kind _ _) eqn:Test;[reflexivity|].
  pose proof (Z.mod_pos_bound (coefficient_delta s) (2^128) ltac:(lia)).
  pose proof (Z.div_mod (coefficient_delta s) (2^128) ltac:(lia)).
  unfold centered. destruct (Z.ltb_spec (coefficient_delta s mod 2^128) (2^(128-1)));lia.
Qed.
