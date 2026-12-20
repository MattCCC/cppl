From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeKernelLinearState NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
Import ListNotations.
Local Open Scope Z_scope.

Record placed_arguments (s x y dst : Z) : Prop := PlacedArguments {
  placement_stack : room_for_frames s;
  placement_left : field_fits x;
  placement_right : field_fits y;
  placement_output : result_fits dst;
  placement_left_away : outside_frames s x 32;
  placement_right_away : outside_frames s y 32;
  placement_output_away : outside_frames s dst 64
}.

Theorem fits_address : forall x, field_fits x -> word x /\ (8 | x).
Proof.
  intros * [Lower [Upper [k Eq]]]. split;[unfold word;lia|exists (2*k);lia].
Qed.

Theorem saved_machine_words : forall s x y dst m r g, placed_arguments s x y dst ->
  data_words m -> data_words r -> word g -> data_words (saved_empty s x y dst m r g).
Proof.
  intros * [Stack X Y [D _] _ _ _] M R G.
  exact (empty_save_words _ _ _ _ _ _ _ (proj1 (fits_address _ X)) (proj1 (fits_address _ Y))
    (proj1 (fits_address _ D)) M R G).
Qed.

Theorem saved_field : forall s x y dst m r g p,
  field_fits p -> outside_frames s p 32 ->
  read_wide (saved_empty s x y dst m r g) p = read_wide m p.
Proof.
  intros * Fits Away. destruct (field_offsets p Fits) as [Low [High _]].
  unfold read_wide,low,high. rewrite Low,High.
  now rewrite !(empty_save_away _ _ _ _ _ _ _ _ _ Away) by lia.
Qed.

Theorem saved_root : forall s x y dst m r g p,
  data_words (saved_empty s x y dst m r g) -> field_fits p -> outside_frames s p 32 ->
  pack (view (saved_empty s x y dst m r g)) p = m p.
Proof.
  intros * W Fits Away. rewrite (pack_view _ _ W (proj2 (fits_address p Fits))).
  pose proof (empty_save_away s x y dst m r g _ _ Away 0 ltac:(lia)) as Eq.
  now rewrite Z.add_0_r in Eq.
Qed.

Theorem saved_constant : forall s x y dst m r g p,
  data_words (saved_empty s x y dst m r g) -> field_fits p -> outside_frames s p 32 ->
  constant_at (view (saved_empty s x y dst m r g)) p = read_wide m p.
Proof.
  intros * W Fits Away. rewrite (constant_view _ _ W Fits).
  exact (saved_field _ _ _ _ _ _ _ _ Fits Away).
Qed.

Theorem clone_zeroed : forall s x y dst m r g, room_for_frames s ->
  data_words (saved_empty s x y dst m r g) ->
  pack (view (saved_empty s x y dst m r g)) s = 0.
Proof.
  intros * Stack W. rewrite (pack_view _ _ W (proj2 (fits_address s (frames_hold_constant _ Stack)))).
  pose proof (proj1 (empty_save_stack s x y dst m r g)) as Eq.
  unfold frame_location in Eq. now rewrite Z.add_0_r in Eq.
Qed.

Theorem restored_word : forall s i m,
  room_for_frames s -> data_words m -> -64 <= i < 144 -> (8 | i) ->
  pack (view m) (offset s i) = m (frame_location s i).
Proof.
  intros * Room W Range Align. unfold offset. rewrite Z.mod_small.
  - exact (pack_view _ _ W (frame_aligned _ _ Room Align)).
  - exact (frame_index_word s i Room ltac:(lia)).
Qed.
