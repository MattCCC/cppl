From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeKernelLinearState NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
Import ListNotations.
Local Open Scope Z_scope.

Definition preserved_registers s dst (r final : bank) :=
  final 0 = dst /\ final 4 = frame_location s 144 /\
  final 3 = r 3 /\ final 12 = r 12 /\ final 14 = r 14 /\ final 15 = r 15.

Theorem returned_at : forall s x y dst tls m r out saved,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  returned tls (view (saved_empty s x y dst m r (tls 40))) out s dst saved ->
  exists final, run_epilogue 407 tls out saved = Some (Back (m (frame_location s 136)) final) /\
    preserved_registers s dst r final.
Proof.
  intros * Placed M R G Done.
  pose proof (saved_machine_words _ _ _ _ _ _ _ Placed M R G) as W.
  pose proof (placement_stack _ _ _ _ Placed) as Room.
  destruct (empty_save_stack s x y dst m r (tls 40)) as (_ & Guard & B & L & H & A & Ret).
  unfold returned,resumed in Done.
  repeat rewrite (restored_word _ _ _ Room W) in Done by
    (first [lia | apply Z.mod_divide;[lia|reflexivity]]).
  rewrite Guard,Z.eqb_refl,Ret,B,L,H,A in Done.
  assert (SP : offset s 144 = frame_location s 144).
  { unfold offset. exact (Z.mod_small _ _ (frame_index_word s 144 Room ltac:(lia))). }
  rewrite SP in Done. exact Done.
Qed.

Theorem ready_exit_at : forall s x y dst m r g t c o refuse,
  placed_arguments s x y dst -> data_words m -> data_words r -> word g ->
  m y = 0 -> ready_at s x y dst r t ->
  let d := read_wide m x - read_wide m y in
  let z := convert (KI 128) d in let ok := in_kind (KI 128) d in
  exit_path (view (saved_empty s x y dst m r g)) t c o 0 z ok /\
  pure (local_call refuse (read_wide m x) (read_wide m y)) [] 0
    (empty_result [] z ok) only_allocation.
Proof.
  intros * Placed M R G E (T3 & T4 & T14 & T15 & _) d z ok.
  set (b := view (saved_empty s x y dst m r g)).
  pose proof (viewed_bytes (saved_empty s x y dst m r g)) as B.
  pose proof (saved_machine_words _ _ _ _ _ _ _ Placed M R G) as W.
  destruct Placed as [Room Left Right Target AX AY AD].
  assert (S : field_fits (t 4)) by (rewrite T4;now apply frames_hold_constant).
  assert (P : field_fits (t 15)) by now rewrite T15.
  assert (Q : field_fits (t 14)) by now rewrite T14.
  assert (T : result_fits (t 3)) by now rewrite T3.
  assert (A : separated (t 4) (t 14)) by (rewrite T4,T14;now apply frames_away_from_rhs).
  assert (F : frame_room (t 4) (t 3)) by (rewrite T4,T3;now apply room_for_result).
  assert (N : pack b (t 14) = 0).
  { unfold b. now rewrite T14,(saved_root _ _ _ _ _ _ _ _ W Right AY). }
  assert (Zs : pack b (t 4) = 0).
  { unfold b. rewrite T4. exact (clone_zeroed _ _ _ _ _ _ _ Room W). }
  assert (X : constant_at b (t 15) = read_wide m x).
  { unfold b. rewrite T15. exact (saved_constant _ _ _ _ _ _ _ _ W Left AX). }
  assert (Y : constant_at b (t 14) = read_wide m y).
  { unfold b. rewrite T14. exact (saved_constant _ _ _ _ _ _ _ _ W Right AY). }
  pose proof (builder_image b t c o refuse [] 0
    (RVal (enc_expression [] (read_wide m x))) (RVal (enc_expression [] (read_wide m y)))
    [] B S Q P T A N (below_nil _) (f_equal (enc_expression []) (eq_sym X))
    (f_equal (enc_expression []) (eq_sym Y))) as J.
  rewrite X,Y,Zs in J. split;[apply exit_of_image;first [assumption|exact (proj1 J)]|exact (proj2 J)].
Qed.
