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
From CppL Require Import NativeKernelSysvFrameProof NativeKernelSysvLayout.
Import ListNotations.
Local Open Scope Z_scope.

Definition last_bytes event :=
  match event with ResultStored _ out => out | OverflowEdge _ v => view (mem v) end.

Definition output_excludes dst p q := output_clear dst p && output_clear dst q.

Theorem last_bytes_frame : forall s x y dst tls m r event,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = 0 -> machine_stop s x y dst tls m r event ->
  forall a, beyond_frames s a -> untouched_result dst a -> last_bytes event a = view m a.
Proof.
  intros * Placed M R G L H Hit a Away Keep. destruct event as [pc t|pc out].
  - exact (overflow_machine_frame _ _ _ _ _ _ _ _ _ Placed M R G L H Hit a Away).
  - exact (normal_machine_frame _ _ _ _ _ _ _ _ _ Placed M R G L H Hit a Away Keep).
Qed.

Theorem destination_padding : forall s x y dst tls m r event,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = 0 -> machine_stop s x y dst tls m r event ->
  forall a, dst+8 <= a < dst+16 \/ dst+32 <= a < dst+48 \/ dst+49 <= a < dst+64 ->
    last_bytes event a = view m a.
Proof.
  intros * Placed M R G L H Hit a Pad.
  apply (last_bytes_frame _ _ _ _ _ _ _ _ Placed M R G L H Hit).
  - pose proof (placement_output_away _ _ _ _ Placed) as Clear.
    unfold outside_frames in Clear. unfold beyond_frames. lia.
  - now apply result_padding.
Qed.

Theorem expression_footprint : forall s p dst, outside_frames s p 32 ->
  output_clear dst p = true ->
  forall a, p <= a < p+32 -> beyond_frames s a /\ untouched_result dst a.
Proof.
  intros * Stack Clear a Pos. split.
  - unfold outside_frames in Stack. unfold beyond_frames. lia.
  - apply result_outside. exact (proj1 (output_clear_spec _ _) Clear a Pos).
Qed.

Theorem preserved_expression : forall s x y dst tls m r event p,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> m y = 0 -> machine_stop s x y dst tls m r event ->
  outside_frames s p 32 -> output_clear dst p = true ->
  octets 32 (last_bytes event) p = octets 32 (view m) p.
Proof.
  intros * Placed M R G L H Hit Stack Clear.
  apply unchanged_octets. intros a InA.
  change (p <= a < p+32) in InA.
  destruct (expression_footprint _ _ _ Stack Clear a InA) as [Away Free].
  exact (last_bytes_frame _ _ _ _ _ _ _ _ Placed M R G L H Hit a Away Free).
Qed.

Theorem preserved_inputs : forall s x y dst tls m r event,
  placed_arguments s x y dst -> output_excludes dst x y = true ->
  data_words m -> data_words r -> word (tls 40) -> m x = 0 -> m y = 0 ->
  machine_stop s x y dst tls m r event ->
  octets 32 (last_bytes event) x = octets 32 (view m) x /\
  octets 32 (last_bytes event) y = octets 32 (view m) y.
Proof.
  intros * Placed Clear M R G L H Hit. unfold output_excludes in Clear.
  apply andb_true_iff in Clear as [X Y]. split.
  - exact (preserved_expression _ _ _ _ _ _ _ _ _ Placed M R G L H Hit
      (placement_left_away _ _ _ _ Placed) X).
  - exact (preserved_expression _ _ _ _ _ _ _ _ _ Placed M R G L H Hit
      (placement_right_away _ _ _ _ Placed) Y).
Qed.
