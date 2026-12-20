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
Import ListNotations.
Local Open Scope Z_scope.

Inductive row_exit :=
| RowOverflow (pc : Z) (t : cpu)
| RowRemove (ret : Z) (args : bank) (t : cpu)
| RowAdvance (pc : Z) (r : bank) (t : cpu).

Definition after_row t :=
  match walk_steps (mem t) 2 (AtInstruction 147 (regs t) false) with
  | Some (AtInstruction 152 r zf) =>
      match walk_steps (mem t) 3 (AtInstruction 152 r zf) with
      | Some (BeforeCall RemoveSymbol ret args) => Some (RowRemove ret args t)
      | _ => None
      end
  | Some (AtInstruction 163 r _) => Some (RowAdvance 163 r t)
  | _ => None
  end.

Definition replay_row s :=
  match branch_at 117 s with
  | Some (t,147) => after_row t
  | Some (t,442) => Some (RowOverflow 442 t)
  | _ => None
  end.

Definition expected_row s t :=
  let d := coefficient_delta s in
  if in_kind (KI 128) d then
    if d =? 0 then RowRemove 163 (remove_regs (regs t)) t
    else RowAdvance 163 (merged_regs (regs t)) t
  else RowOverflow 442 t.

Theorem row_zero_call : forall t, combined (regs t) = 0 ->
  after_row t = Some (RowRemove 163 (remove_regs (regs t)) t).
Proof.
  intros * Zero. unfold after_row. rewrite merge_step,Zero.
  change ((match walk_steps (mem t) 3 (AtInstruction 152 (merged_regs (regs t)) true) with
      | Some (BeforeCall RemoveSymbol ret args) => Some (RowRemove ret args t)
      | _ => None end) = Some (RowRemove 163 (remove_regs (regs t)) t)).
  now rewrite remove_entry.
Qed.

Theorem row_nonzero_no_call : forall t, combined (regs t) <> 0 ->
  after_row t = Some (RowAdvance 163 (merged_regs (regs t)) t).
Proof. intros * NZ. unfold after_row. rewrite merge_step,(proj2 (Z.eqb_neq _ _) NZ). reflexivity. Qed.

Theorem row_exit_exact : forall s t, data_words (mem s) ->
  branch_at 117 s = Some (t,coefficient_pc s) ->
  replay_row s = Some (expected_row s t).
Proof.
  intros * M Step. pose proof (proj2 (coefficient_exact _ _ _ M Step)) as Post.
  pose proof (coefficient_wrapped _ _ M Post) as W.
  unfold replay_row,expected_row. rewrite Step. unfold coefficient_pc.
  destruct (in_kind _ _);[|reflexivity]. destruct (Z.eqb_spec (coefficient_delta s) 0).
  - apply row_zero_call. tauto.
  - apply row_nonzero_no_call. tauto.
Qed.

Definition row_cpu e :=
  match e with RowOverflow _ t | RowRemove _ _ t | RowAdvance _ _ t => t end.

Theorem row_execution : forall s, data_words (mem s) ->
  exists e, replay_row s = Some e /\ e = expected_row s (row_cpu e) /\ coefficient_post s (row_cpu e).
Proof.
  intros * M. destruct (run_coefficient _ M) as (t & Step & Post).
  exists (expected_row s t). split;[exact (row_exit_exact _ _ M Step)|].
  assert (Cpu : row_cpu (expected_row s t) = t).
  { unfold expected_row. destruct (in_kind _ _),(coefficient_delta s =? 0);reflexivity. }
  rewrite Cpu. exact (conj eq_refl Post).
Qed.

Theorem row_output : forall s e, data_words (mem s) -> replay_row s = Some e ->
  e = expected_row s (row_cpu e) /\ coefficient_post s (row_cpu e).
Proof.
  intros * M Run. destruct (row_execution _ M) as (f & F & H).
  rewrite Run in F. injection F as <-. exact H.
Qed.
