From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvDispatch NativeKernelSysvTransfer.
From CppL Require Import NativeKernelSysvArrival.
Import ListNotations.
Local Open Scope Z_scope.

Theorem unique_clone_trace : forall s x y dst tls m r t w t' w',
  call_trace_at s x y dst tls m r t w -> call_trace_at s x y dst tls m r t' w' ->
  t = t' /\ w = w'.
Proof.
  intros * (a & b & A & B & C) (a' & b' & D & E & F).
  rewrite A in D. injection D as <-. rewrite B in E. injection E as <-.
  rewrite C in F. now injection F.
Qed.

Theorem unique_dispatch : forall s x y dst tls m r u pc v nextpc,
  dispatch_from s x y dst tls m r u pc -> dispatch_from s x y dst tls m r v nextpc ->
  u = v /\ pc = nextpc.
Proof.
  intros * (t & w & Start & Run) (q & b & Call & Hit).
  destruct (unique_clone_trace _ _ _ _ _ _ _ _ _ _ _ Start Call) as [<- <-].
  rewrite Run in Hit. now injection Hit.
Qed.

Theorem dispatch_exact : forall s x y dst tls m r,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 ->
  forall pc, (exists u, dispatch_from s x y dst tls m r u pc) <-> pc = table_target (m y).
Proof.
  intros * Placed M R G Empty pc.
  destruct (placed_dispatch _ _ _ _ _ _ _ Placed M R G Empty) as (u & Run & Values). split.
  - intros [v Other]. exact (proj2 (unique_dispatch _ _ _ _ _ _ _ _ _ _ _ Other Run)).
  - intros ->. now exists u.
Qed.

Theorem to_loop_iff : forall s x y dst tls m r,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 ->
  ((exists u, dispatch_from s x y dst tls m r u 89) <-> m y <> 0).
Proof.
  intros * Placed M R G Empty.
  rewrite (dispatch_exact _ _ _ _ _ _ _ Placed M R G Empty),<- table_target_loop. split;intros;now symmetry.
Qed.

Theorem to_direct_iff : forall s x y dst tls m r,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 ->
  ((exists u, dispatch_from s x y dst tls m r u 222) <-> m y = 0).
Proof.
  intros * Placed M R G Empty.
  rewrite (dispatch_exact _ _ _ _ _ _ _ Placed M R G Empty),<- table_target_empty. split;intros;now symmetry.
Qed.
