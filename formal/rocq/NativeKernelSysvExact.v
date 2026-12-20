From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeKernelLinearState NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation NativeWideSuccess NativeWideExact.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvExit.
From CppL Require Import NativeKernelSysvInvocation.
From CppL Require Import NativeKernelSysvOperands.
Import ListNotations.
Local Open Scope Z_scope.

Theorem placed_constant_method : forall s p q dst tls m r refuse,
  placed_arguments s p q dst -> data_words m -> data_words r -> word (tls 40) ->
  m p = 0 -> m q = 0 ->
  let x := read_wide m p in let y := read_wide m q in
    invocation_at s p q dst tls m r (convert (KI 128) (x-y)) (in_kind (KI 128) (x-y)) /\
    interpreted_result refuse x y.
Proof.
  intros * Placed M R G L H x y.
  destruct (placed_invocation _ _ _ _ _ _ _ refuse Placed M R G L H) as [Run Source].
  split; [exact Run|]. unfold interpreted_result. fold x y in Source.
  destruct (in_kind (KI 128) (x-y)) eqn:F; [|exact Source].
  apply exact_local_return;[apply wide_range;apply M|apply wide_range;apply M|exact F].
Qed.

Theorem operand_avoids_stack : forall s p, field_fits p -> outside_frames s p 32 ->
  forall i, -64 <= i < 144 -> ~ touches_operand p (frame_location s i).
Proof.
  intros * P Away i Index Touch.
  pose proof (proj1 (operand_footprint _ _ P Touch)).
  unfold frame_location,outside_frames in *. lia.
Qed.

Definition untouched_at s p q a :=
  a <> frame_location s 136 /\ ~ touches_operand p a /\ ~ touches_operand q a.

Theorem prepare_placed : forall s p q dst m pc x y,
  placed_arguments s p q dst -> data_words m -> word pc ->
  in_kind (KI 128) x = true -> in_kind (KI 128) y = true ->
  separated p q \/ (p = q /\ x = y) ->
  exists n, data_words n /\ n (frame_location s 136) = pc /\
    empty_operand n p x /\ empty_operand n q y /\
    forall a, untouched_at s p q a -> n a = m a.
Proof.
  intros * [Stack P Q D Left Right Out] M Pc X Y Alias.
  destruct (operand_pair (put m (frame_location s 136) pc) p q x y
    (put_words _ _ _ M Pc) P Q X Y Alias) as (n & N & L & R & Keep).
  exists n. split;[assumption|]. split.
  - rewrite Keep.
    + unfold put. now rewrite Z.eqb_refl.
    + exact (operand_avoids_stack _ _ P Left 136 ltac:(lia)).
    + exact (operand_avoids_stack _ _ Q Right 136 ltac:(lia)).
  - split;[assumption|]. split;[assumption|].
    intros a [Ne [A B]]. rewrite (Keep a A B). unfold put.
    now rewrite (proj2 (Z.eqb_neq _ _) Ne).
Qed.

(* This ranges over arbitrary operand banks and aligned frames.
   A source caller must still supply valid addresses and lifetimes. *)
Theorem every_placed_invocation : forall s p q dst m pc x y tls r refuse,
  placed_arguments s p q dst -> data_words m -> word pc ->
  data_words r -> word (tls 40) ->
  in_kind (KI 128) x = true -> in_kind (KI 128) y = true ->
  separated p q \/ (p = q /\ x = y) ->
  exists n, data_words n /\ n (frame_location s 136) = pc /\
    empty_operand n p x /\ empty_operand n q y /\
    (forall a, untouched_at s p q a -> n a = m a) /\
    invocation_at s p q dst tls n r (convert (KI 128) (x-y)) (in_kind (KI 128) (x-y)) /\
    interpreted_result refuse x y.
Proof.
  intros * Placed M Pc R G X Y Alias.
  destruct (prepare_placed _ _ _ _ _ _ _ _ Placed M Pc X Y Alias)
    as (n & N & Return & L & H & Keep).
  exists n. split;[exact N|]. split;[exact Return|].
  split;[exact L|]. split;[exact H|]. split;[exact Keep|].
  pose proof (placed_constant_method s p q dst tls n r refuse Placed N R G (proj1 L) (proj1 H)) as Both.
  now rewrite (proj2 L),(proj2 H) in Both.
Qed.
