From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeX86Registers NativeWideReturn NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvExit.
Import ListNotations.
Local Open Scope Z_scope.

(* Byte observations use the aligned word containing the byte. *)
Definition containing_word a := a - a mod 8.
Definition beyond_frames s a := a < s-64 \/ s+144 <= a.

Theorem containing_word_aligned : forall a, (8 | containing_word a).
Proof.
  intros a. unfold containing_word. exists (a/8).
  pose proof (Z.div_mod a 8 ltac:(lia)). lia.
Qed.

Theorem containing_word_bounds : forall a, containing_word a <= a < containing_word a+8.
Proof.
  intro a. unfold containing_word. pose proof (Z.mod_pos_bound a 8 ltac:(lia)). lia.
Qed.

Theorem containing_word_after : forall a base, (8 | base) -> base <= a ->
  base <= containing_word a.
Proof.
  intros a base [k K] Le. pose proof (containing_word_bounds a).
  destruct (containing_word_aligned a) as [j J]. lia.
Qed.

Theorem containing_word_outside : forall s a, room_for_frames s -> beyond_frames s a ->
  outside_frames s (containing_word a) 8.
Proof.
  intros * Stack [Below|Above];unfold outside_frames.
  - pose proof (containing_word_bounds a).
    destruct (containing_word_aligned a) as [k Step].
    destruct Stack as [_ [_ [j Align]]]. lia.
  - right. exact (containing_word_after _ _ (frame_aligned s 144 Stack ltac:(exists 18;reflexivity)) Above).
Qed.

Theorem view_ext_at : forall (m n : bank) a, m (containing_word a) = n (containing_word a) ->
  view m a = view n a.
Proof. intros * Eq. unfold view. unfold containing_word in Eq. now rewrite Eq. Qed.

Theorem pack_view_ext : forall m a, data_words m -> view (pack (view m)) a = view m a.
Proof. intros * W. apply view_ext_at. exact (pack_view _ _ W (containing_word_aligned _)). Qed.

Theorem saved_view_outside : forall s x y dst m r g a,
  room_for_frames s -> beyond_frames s a -> view (saved_empty s x y dst m r g) a = view m a.
Proof.
  intros * Stack Far. apply view_ext_at.
  pose proof (empty_save_away s x y dst m r g _ _ (containing_word_outside _ _ Stack Far)
    0 ltac:(lia)) as Eq. now rewrite Z.add_0_r in Eq.
Qed.

Theorem copied_view_outside : forall s x y dst m r g a,
  placed_arguments s x y dst -> data_words m -> data_words r -> word g ->
  beyond_frames s a ->
  view (pack (view (saved_empty s x y dst m r g))) a = view m a.
Proof.
  intros * Placed M R G Far. rewrite (pack_view_ext _ _ (saved_machine_words _ _ _ _ _ _ _ Placed M R G)).
  exact (saved_view_outside _ _ _ _ _ _ _ _ (placement_stack _ _ _ _ Placed) Far).
Qed.
