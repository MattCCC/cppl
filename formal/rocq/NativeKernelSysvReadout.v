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
From CppL Require Import NativeKernelSysvFrameProof NativeKernelSysvIsolation.
Import ListNotations.
Local Open Scope Z_scope.

Definition field_difference (m : bank) p q := read_wide m p - read_wide m q.

Definition stop_ok event :=
  match event with ResultStored _ _ => true | OverflowEdge _ _ => false end.

Definition stop_pc event :=
  match event with ResultStored pc _ | OverflowEdge pc _ => pc end.

Definition stop_constant s dst event :=
  constant_at (last_bytes event) (if stop_ok event then dst else s).

Theorem stop_readout : forall s dst event z ok, stop_observation s dst event z ok ->
  stop_ok event = ok /\ stop_pc event = (if ok then 407 else 246) /\
  stop_constant s dst event = z.
Proof.
  intros s dst [pc t|pc out] z ok.
  - intros [-> [-> [_ [_ [_ ->]]]]]. repeat split.
  - intros [-> [-> [_ [[_ [_ [_ ->]]] _]]]]. repeat split.
Qed.

Theorem placed_stop : forall s x y dst tls m r,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = 0 ->
  exists! event, machine_stop s x y dst tls m r event.
Proof.
  intros * Placed M R G L H.
  pose proof (proj1 (placed_invocation _ _ _ _ _ _ _ plain_platform Placed M R G L H)) as Run.
  destruct (observed_stop _ _ _ _ _ _ _ _ _ Run) as [event [Hit Value]].
  exists event. split;[exact Hit|]. intros other Y. exact (unique_machine_stop _ _ _ _ _ _ _ _ _ Hit Y).
Qed.

Theorem machine_readout : forall s x y dst tls m r event,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = 0 -> machine_stop s x y dst tls m r event ->
  let d := field_difference m x y in
  stop_ok event = in_kind (KI 128) d /\
  stop_pc event = (if in_kind (KI 128) d then 407 else 246) /\
  stop_constant s dst event = convert (KI 128) d.
Proof.
  intros * Placed M R G L H Hit.
  pose proof (proj1 (placed_invocation _ _ _ _ _ _ _ plain_platform Placed M R G L H)) as Run.
  destruct (observed_stop _ _ _ _ _ _ _ _ _ Run) as [other [Y Value]].
  rewrite (unique_machine_stop _ _ _ _ _ _ _ _ _ Hit Y).
  exact (stop_readout _ _ _ _ _ Value).
Qed.

Theorem machine_success : forall s x y dst tls m r,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = 0 ->
  ((exists out, machine_stop s x y dst tls m r (ResultStored 407 out)) <->
    in_kind (KI 128) (field_difference m x y) = true).
Proof.
  intros * Placed M R G L H. split.
  - intros [out Hit]. exact (eq_sym (proj1 (machine_readout _ _ _ _ _ _ _ _ Placed M R G L H Hit))).
  - intro Fits. destruct (placed_stop _ _ _ _ _ _ _ Placed M R G L H) as [event [Hit _]].
    pose proof (machine_readout _ _ _ _ _ _ _ _ Placed M R G L H Hit) as Read.
    cbv zeta in Read. rewrite Fits in Read.
    destruct event as [pc t|pc out];[discriminate (proj1 Read)|].
    pose proof (proj1 (proj2 Read)) as PC. change (pc = 407) in PC. subst pc. now exists out.
Qed.

Theorem machine_overflow : forall s x y dst tls m r,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = 0 ->
  ((exists v, machine_stop s x y dst tls m r (OverflowEdge 246 v)) <->
    in_kind (KI 128) (field_difference m x y) = false).
Proof.
  intros * Placed M R G L H. split.
  - intros [v Hit]. exact (eq_sym (proj1 (machine_readout _ _ _ _ _ _ _ _ Placed M R G L H Hit))).
  - intro Fails. destruct (placed_stop _ _ _ _ _ _ _ Placed M R G L H) as [event [Hit _]].
    pose proof (machine_readout _ _ _ _ _ _ _ _ Placed M R G L H Hit) as Read.
    cbv zeta in Read. rewrite Fails in Read.
    destruct event as [pc t|pc out];[|discriminate (proj1 Read)].
    pose proof (proj1 (proj2 Read)) as PC. change (pc = 246) in PC. subst pc. now exists t.
Qed.
