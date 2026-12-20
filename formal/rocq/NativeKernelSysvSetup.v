From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation NativeWideSuccess NativeWideExact.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvExit.
From CppL Require Import NativeKernelSysvInvocation.
From CppL Require Import NativeKernelSysvOperands.
From CppL Require Import NativeKernelSysvExact NativeKernelSysvLayout.
From CppL Require Import NativeKernelSysvEncoding.
From CppL Require Import NativeKernelSysvInstalled.
Import ListNotations.
Local Open Scope Z_scope.

(* Address and value conditions for generating a call from two
   arbitrary constants. The output must lie outside both operands. *)
Definition valid_setup s p q dst pc x y :=
  check_placement s p q dst && output_clear dst p && output_clear dst q &&
    compatible_values p q x y && (0 <=? pc) && (pc <? radix) &&
    in_kind (KI 128) x && in_kind (KI 128) y.

Definition setup_properties s p q dst pc x y :=
  placed_arguments s p q dst /\ output_clear dst p = true /\ output_clear dst q = true /\
  (separated p q \/ (p = q /\ x = y)) /\
  word pc /\ in_kind (KI 128) x = true /\ in_kind (KI 128) y = true.

Theorem valid_setup_exact : forall s p q dst pc x y, valid_setup s p q dst pc x y = true <->
  setup_properties s p q dst pc x y.
Proof.
  intros. unfold valid_setup,setup_properties,word.
  rewrite !andb_true_iff,check_placement_spec,compatible_values_exact,Z.leb_le,Z.ltb_lt. tauto.
Qed.

Theorem prepared_setup : forall s p q dst pc x y, valid_setup s p q dst pc x y = true ->
  forall m, data_words m ->
  let n := build_input s p q m pc x y in
  data_words n /\ n (frame_location s 136) = pc /\ empty_operand n p x /\ empty_operand n q y.
Proof.
  intros * Hit m M. apply valid_setup_exact in Hit as [Placed [_ [_ [Alias [Pc [X Y]]]]]].
  exact (built_input _ _ _ _ _ _ _ _ Placed M Pc X Y (proj2 (compatible_values_exact _ _ _ _) Alias)).
Qed.

Theorem setup_from_memory : forall s p q dst pc x y (m : bank),
  placed_arguments s p q dst -> output_clear dst p = true -> output_clear dst q = true ->
  separated p q \/ p = q -> data_words m -> m (frame_location s 136) = pc ->
  empty_operand m p x -> empty_operand m q y -> valid_setup s p q dst pc x y = true.
Proof.
  intros * Placed D E Apart M <- [_ <-] [_ <-].
  apply valid_setup_exact. split;[assumption|]. split;[assumption|]. split;[assumption|].
  split.
  - destruct Apart as [Ne| ->];auto.
  - split;[apply M|]. split;apply wide_range;apply M.
Qed.

Theorem setup_feasible : forall s p q dst pc x y, valid_setup s p q dst pc x y = true <->
  placed_arguments s p q dst /\ output_clear dst p = true /\ output_clear dst q = true /\
  (separated p q \/ p = q) /\
  exists m, data_words m /\ m (frame_location s 136) = pc /\ empty_operand m p x /\ empty_operand m q y.
Proof.
  intros *;split.
  - intro Valid. pose proof (proj1 (valid_setup_exact _ _ _ _ _ _ _) Valid) as Props.
    destruct Props as [Placed [P [Q [Apart _]]]]. split;[assumption|]. split;[assumption|].
    split;[assumption|]. split;[tauto|].
    assert (Zeros : data_words (fun _ => 0)) by (intro;unfold word,radix;lia).
    eexists. exact (prepared_setup _ _ _ _ _ _ _ Valid _ Zeros).
  - intros (Placed & D & E & Apart & m & M & Pc & L & R).
    exact (setup_from_memory _ _ _ _ _ _ _ _ Placed D E Apart M Pc L R).
Qed.

Theorem setup_alias : forall s p dst pc x y, valid_setup s p p dst pc x y = true -> x = y.
Proof.
  intros * Good. apply valid_setup_exact in Good as [_ [_ [_ [[Apart|[_ Eq]] _]]]].
  - unfold separated in Apart. lia.
  - exact Eq.
Qed.

Theorem setup_swap : forall s p q dst pc x y,
  valid_setup s p q dst pc x y = true <-> valid_setup s q p dst pc y x = true.
Proof.
  intros. rewrite !valid_setup_exact. unfold setup_properties,separated.
  assert (Swap : placed_arguments s p q dst <-> placed_arguments s q p dst).
  { split;intros [];now constructor. }
  rewrite Swap. intuition congruence.
Qed.
