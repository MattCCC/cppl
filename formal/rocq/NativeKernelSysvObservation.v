From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvDispatch NativeKernelSysvTransfer.
From CppL Require Import NativeKernelSysvArrival.
From CppL Require Import NativeKernelSysvTargets NativeKernelSysvExit NativeKernelSysvInvocation NativeKernelSysvOperands NativeKernelSysvExact.
Import ListNotations.
Local Open Scope Z_scope.

(* A machine observation leaves both the target of an arithmetic
   error and the saved caller PC visible. *)
Definition machine_stop s x y dst tls m r event :=
  exists t copied, call_trace_at s x y dst tls m r t copied /\
    after_copy (Cpu t (pack (view copied)) false false) = Some event.

Definition stop_observation s dst event z (ok : bool) :=
  match event with
  | ResultStored pc out => pc = 407 /\ ok = true /\ returned_bytes out dst 0 z
  | OverflowEdge pc v => pc = 246 /\ ok = false /\
      spells true (KI 128) (octets 16 (view (mem v)) (s+16)) z
  end.

Theorem unique_machine_stop : forall s x y dst tls m r event other,
  machine_stop s x y dst tls m r event -> machine_stop s x y dst tls m r other ->
  event = other.
Proof.
  intros * (t & w & Start & Run) (q & b & Call & Hit).
  destruct (unique_clone_trace _ _ _ _ _ _ _ _ _ _ _ Start Call) as [<- <-].
  rewrite Run in Hit. now injection Hit.
Qed.

Theorem observed_stop : forall s x y dst tls m r z ok,
  invocation_at s x y dst tls m r z ok ->
  exists event, machine_stop s x y dst tls m r event /\ stop_observation s dst event z ok.
Proof.
  intros * (t & copied & Call & Run). cbv zeta in Run. destruct ok.
  - destruct Run as (u & v & out & saved & final & _ & _ & Stores & Fields & _).
    exists (ResultStored 407 out). split;[now exists t,copied|].
    exact (conj eq_refl (conj eq_refl Fields)).
  - destruct Run as (v & Edge & Result). exists (OverflowEdge 246 v).
    split;[now exists t,copied|]. exact (conj eq_refl (conj eq_refl Result)).
Qed.

Theorem same_wide_value : forall bs x y,
  spells true (KI 128) bs x -> spells true (KI 128) bs y -> x = y.
Proof. intros * [_ [_ [_ X]]] [_ [_ [_ Y]]]. exact (eq_trans X (eq_sym Y)). Qed.

Theorem stop_unique_value : forall s dst event x y ok good,
  stop_observation s dst event x ok -> stop_observation s dst event y good ->
  x = y /\ ok = good.
Proof.
  intros s dst [pc t|pc out] x y ok good.
  - intros [_ [-> X]] [_ [-> Y]]. split;[exact (same_wide_value _ _ _ X Y)|reflexivity].
  - intros [_ [-> [_ [X _]]]] [_ [-> [_ [Y _]]]].
    split;[exact (same_wide_value _ _ _ X Y)|reflexivity].
Qed.

Theorem invocation_deterministic : forall s x y dst tls m r z ok value normal,
  invocation_at s x y dst tls m r z ok -> invocation_at s x y dst tls m r value normal ->
  z = value /\ ok = normal.
Proof.
  intros * One Two. destruct (observed_stop _ _ _ _ _ _ _ _ _ One) as (a & A & X).
  destruct (observed_stop _ _ _ _ _ _ _ _ _ Two) as (b & B & Y).
  pose proof (unique_machine_stop _ _ _ _ _ _ _ _ _ A B) as Eq. subst b.
  exact (stop_unique_value _ _ _ _ _ _ _ X Y).
Qed.

Theorem invocation_exact : forall s x y dst tls m r,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = 0 ->
  forall z ok, invocation_at s x y dst tls m r z ok <->
    z = convert (KI 128) (read_wide m x - read_wide m y) /\
    ok = in_kind (KI 128) (read_wide m x - read_wide m y).
Proof.
  intros * Placed M R G Left Right z ok.
  pose proof (proj1 (placed_invocation _ _ _ _ _ _ _ plain_platform Placed M R G Left Right)) as Run.
  split;[intro Hit;exact (invocation_deterministic _ _ _ _ _ _ _ _ _ _ _ Hit Run)|].
  intros [-> ->]. exact Run.
Qed.
