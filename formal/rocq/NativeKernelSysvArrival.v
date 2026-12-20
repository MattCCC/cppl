From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvDispatch NativeKernelSysvTransfer.
Import ListNotations.
Local Open Scope Z_scope.

(* Both the direct subtraction and the loop entry use the same
   copy and root load. The contract stops immediately after the test. *)
Definition dispatch_from s x y dst tls m r u pc :=
  exists t copied, call_trace_at s x y dst tls m r t copied /\
    branch_at 44 (Cpu t (pack (view copied)) false false) = Some (u,pc).

Definition dispatch_values s x y dst (m r : bank) u :=
  ready_at s x y dst r (regs u) /\ regs u 2 = m y /\
  read_wide (mem u) s = read_wide m x /\
  read_wide (mem u) y = read_wide m y /\
  wide (regs u 0) (regs u 1) = read_wide m x.

Theorem dispatch_keeps_saved : forall s x y dst r t w c o u pc, ready_at s x y dst r t ->
  field_fits s -> field_fits y -> separated s y ->
  branch_at 44 (Cpu t w c o) = Some (u,pc) -> ready_at s x y dst r (regs u).
Proof.
  intros * Ready Stack Right Apart Run.
  destruct Ready as (D & S & Q & P & L & H & B).
  rewrite <- S in Stack,Apart. rewrite <- Q in Right,Apart.
  pose proof (proj2 (copy_registers _ _ _ _ _ _ Stack Right Apart Run)) as Keep.
  unfold ready_at. repeat split;rewrite Keep by lia;assumption.
Qed.

Theorem placed_dispatch : forall s x y dst tls m r, placed_arguments s x y dst ->
  data_words m -> data_words r -> word (tls 40) -> m x = 0 ->
  exists u, dispatch_from s x y dst tls m r u (table_target (m y)) /\
    dispatch_values s x y dst m r u.
Proof.
  intros * Placed M R G Empty.
  pose proof (saved_machine_words _ _ _ _ _ _ _ Placed M R G) as W.
  destruct Placed as [Room Left Right Target AX AY AD].
  destruct (empty_clone_at s x y dst tls m r Room AX Empty) as (t & Run & Ready).
  pose proof Ready as Reg. destruct Reg as (D & S & Q & P & _).
  set (b := pack (view (saved_empty s x y dst m r (tls 40)))).
  assert (Fit : field_fits (t 4)) by (rewrite S;now apply frames_hold_constant).
  assert (Rhs : field_fits (t 14)) by now rewrite Q.
  assert (Apart : separated (t 4) (t 14)) by (rewrite S,Q;now apply frames_away_from_rhs).
  assert (Root : b (t 14) = m y).
  { unfold b. rewrite Q. exact (saved_root _ _ _ _ _ _ _ _ W Right AY). }
  assert (L : read_wide b (t 15) = read_wide m x).
  { unfold b. rewrite P. rewrite (field_value _ _ _ (viewed_bytes _) Left (field_representation _ _ W Left)).
    exact (saved_field _ _ _ _ _ _ _ _ Left AX). }
  assert (H : read_wide b (t 14) = read_wide m y).
  { unfold b. rewrite Q. rewrite (field_value _ _ _ (viewed_bytes _) Right (field_representation _ _ W Right)).
    exact (saved_field _ _ _ _ _ _ _ _ Right AY). }
  destruct (bytes_dispatch t b false false Fit Rhs Apart)
    as (u & Step & Store & SP & RightReg & Low & High & Y).
  exists u. split.
  - exists t,(saved_empty s x y dst m r (tls 40)). split;[exact Run|]. now rewrite <- Root.
  - pose proof (dispatch_keeps_saved _ _ _ _ _ _ _ _ _ _ _ Ready
      (frames_hold_constant _ Room) Right (frames_away_from_rhs _ _ AY) Step) as Preserved.
    pose proof (proj1 (copy_registers _ _ _ _ _ _ Fit Rhs Apart Step)) as Read.
    pose proof (proj1 (dispatch_copy _ _ _ _ _ _ Fit Rhs Apart Step)) as Copy.
    rewrite SP,S,L in Copy. rewrite H,Q in Y. rewrite Root in Read.
    unfold dispatch_values. rewrite Low,High. split;[exact Preserved|].
    exact (conj Read (conj Copy (conj Y L))).
Qed.
