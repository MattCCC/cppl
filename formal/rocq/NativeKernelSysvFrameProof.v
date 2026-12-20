From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Registers NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvDispatch NativeKernelSysvTransfer.
From CppL Require Import NativeKernelSysvArrival.
From CppL Require Import NativeKernelSysvTargets NativeKernelSysvExit NativeKernelSysvInvocation NativeKernelSysvOperands NativeKernelSysvExact.
From CppL Require Import NativeKernelSysvBytes NativeKernelSysvEffects NativeKernelSysvObservation.
Import ListNotations.
Local Open Scope Z_scope.

Theorem trace_initial : forall s x y dst tls m r t w,
  placed_arguments s x y dst -> m x = 0 ->
  call_trace_at s x y dst tls m r t w ->
  w = saved_empty s x y dst m r (tls 40) /\ ready_at s x y dst r t.
Proof.
  intros * Placed Empty Call.
  destruct (empty_clone_at s x y dst tls m r (placement_stack _ _ _ _ Placed)
    (placement_left_away _ _ _ _ Placed) Empty) as (q & Trace & Ready).
  destruct (unique_clone_trace _ _ _ _ _ _ _ _ _ _ _ Call Trace) as [-> ->]. now split.
Qed.

Theorem trace_copy_ready : forall s x y dst tls m r t w,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = 0 -> call_trace_at s x y dst tls m r t w ->
  separated_copy (Cpu t (pack (view w)) false false).
Proof.
  intros * Placed M R G L H Call.
  destruct (trace_initial _ _ _ _ _ _ _ _ _ Placed L Call) as [-> (D & S & Q & P & _)].
  pose proof (saved_machine_words _ _ _ _ _ _ _ Placed M R G) as W.
  destruct Placed as [Room Left Right Target AX AY AD].
  unfold separated_copy. cbn [regs mem]. rewrite D,S,Q.
  rewrite (saved_root _ _ _ _ _ _ _ _ W Right AY).
  exact (conj (pack_words _ (viewed_bytes _)) (conj (frames_hold_constant _ Room)
    (conj Target (conj Right (conj (frames_away_from_rhs _ _ AY) H))))).
Qed.

Theorem normal_machine_frame : forall s x y dst tls m r pc out,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = 0 -> machine_stop s x y dst tls m r (ResultStored pc out) ->
  forall a, beyond_frames s a -> untouched_result dst a -> out a = view m a.
Proof.
  intros * Placed M R G L H (t & w & Call & Run) a Away Free.
  pose proof (trace_copy_ready _ _ _ _ _ _ _ _ _ Placed M R G L H Call) as Ready.
  pose proof (proj2 (trace_to_success _ _ _ Ready Run)) as Keep.
  destruct (trace_initial _ _ _ _ _ _ _ _ _ Placed L Call) as [Eq (D & S & _)].
  cbn [regs mem] in Keep. rewrite D,S,Eq in Keep.
  rewrite (Keep a Free) by (unfold beyond_frames in Away;lia).
  exact (copied_view_outside _ _ _ _ _ _ _ _ Placed M R G Away).
Qed.

Theorem overflow_machine_frame : forall s x y dst tls m r pc v,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = 0 -> machine_stop s x y dst tls m r (OverflowEdge pc v) ->
  forall a, beyond_frames s a -> view (mem v) a = view m a.
Proof.
  intros * Placed M R G L H (t & w & Call & Run) a Away.
  pose proof (trace_copy_ready _ _ _ _ _ _ _ _ _ Placed M R G L H Call) as Ready.
  pose proof (overflow_frame _ _ _ Ready Run a) as Keep.
  destruct (trace_initial _ _ _ _ _ _ _ _ _ Placed L Call) as [Eq (D & S & _)].
  cbn [regs mem] in Keep. rewrite S,Eq in Keep.
  rewrite Keep by (unfold beyond_frames in Away;lia).
  exact (copied_view_outside _ _ _ _ _ _ _ _ Placed M R G Away).
Qed.
