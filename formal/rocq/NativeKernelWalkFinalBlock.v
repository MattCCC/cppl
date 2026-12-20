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
From CppL Require Import NativeKernelSysvPayload NativeKernelSysvResultMemory.
Import ListNotations.
Local Open Scope Z_scope.

Definition last_delta s := read_wide (mem s) (regs s 4) - read_wide (mem s) (regs s 14).
Definition last_target s := if in_kind (KI 128) (last_delta s) then 388 else 246.
Definition last_post s t :=
  result_ready s t /\ negb (ofl t) = in_kind (KI 128) (last_delta s) /\
  read_wide (mem t) (regs s 4) = convert (KI 128) (last_delta s) /\
  data_words (mem t) /\
  (forall a, a <> offset (regs s 4) 16 -> a <> offset (regs s 4) 24 -> mem t a = mem s a).

Theorem final_branch : forall s t pc, branch_at 212 s = Some (t,pc) <->
  execute constant_code 212 s = Some (t,pc).
Proof.
  intros. destruct code_targets as (_ & _ & C & _). unfold branch_at. now rewrite C.
Qed.

Theorem run_final : forall s, data_words (mem s) ->
  exists t, branch_at 212 s = Some (t,last_target s) /\ last_post s t.
Proof.
  intros * M. destruct (constant_execution 212 s M) as (t & E & Data).
  assert (Pc : offset 212 (if in_kind (KI 128) (last_delta s) then 0xb0 else 0x22)
    = last_target s).
  { unfold last_target. destruct (in_kind _ _);reflexivity. }
  unfold last_delta in Pc. rewrite Pc in E. exists t.
  exact (conj (proj2 (final_branch _ _ _) E)
    (conj (loop_exit_registers _ _ _ _ E) Data)).
Qed.

Theorem final_exact : forall s t pc, data_words (mem s) ->
  branch_at 212 s = Some (t,pc) -> pc = last_target s /\ last_post s t.
Proof.
  intros * M Step. destruct (run_final _ M) as (u & E & Post).
  rewrite Step in E. injection E as -> ->. exact (conj eq_refl Post).
Qed.

Theorem final_preserves_root : forall s t, last_post s t -> field_fits (regs s 4) ->
  mem t (regs s 4) = mem s (regs s 4).
Proof.
  intros * [_ [_ [_ [_ Keep]]]] F. destruct (field_offsets _ F) as (A & B & _).
  apply Keep;lia.
Qed.

Theorem final_frame : forall s t, last_post s t -> data_words (mem s) -> field_fits (regs s 4) ->
  forall a, a < regs s 4 + 16 \/ regs s 4 + 32 <= a -> view (mem t) a = view (mem s) a.
Proof.
  intros * [_ [_ [_ [_ Keep]]]] M F a Outside.
  destruct (field_offsets _ F) as (A & B & L & H).
  pose proof (containing_word_bounds a) as Bounds.
  apply view_ext_at. apply Keep; lia.
Qed.

Theorem final_data : forall s t, last_post s t -> field_fits (regs s 4) ->
  spells true (KI 128) (octets 16 (view (mem t)) (regs s 4+16)) (convert (KI 128) (last_delta s)).
Proof.
  intros * [_ [_ [Value [W _]]]] F. rewrite <- Value. exact (field_representation _ _ W F).
Qed.
