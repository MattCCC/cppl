From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
From CppL Require Import NativeKernelSysvFrames.
Import ListNotations.
Local Open Scope Z_scope.

(* Stack writes of the two decoded prologues. Keep offsets symbolic
   until the guard, register restore and return PC have been read. *)
Definition saved_builder s (m r : bank) guard :=
  put (put (put (put (put (put m (frame_location s 128) (r 15))
    (frame_location s 120) (r 14)) (frame_location s 112) (r 12))
    (frame_location s 104) (r 3)) (frame_location s 96) guard) (frame_location s (-8)) 44.

Definition saved_clone s x y dst (m r : bank) guard :=
  put (put (put (put (put (put (saved_builder s m r guard) (frame_location s (-16)) x)
    (frame_location s (-24)) y) (frame_location s (-32)) (r 13))
    (frame_location s (-40)) (r 12)) (frame_location s (-48)) dst) (frame_location s (-56)) guard.

Definition saved_empty s x y dst m r guard :=
  put (saved_clone s x y dst m r guard) (frame_location s 0) 0.

Theorem builder_save_words : forall s m r g, data_words m -> data_words r -> word g ->
  data_words (saved_builder s m r g).
Proof.
  intros * M R G. unfold saved_builder.
  repeat apply put_words;first [assumption | apply R | unfold word,radix;lia].
Qed.

Theorem empty_save_words : forall s x y dst m r g,
  word x -> word y -> word dst -> data_words m -> data_words r -> word g ->
  data_words (saved_empty s x y dst m r g).
Proof.
  intros * X Y D M R G. pose proof (builder_save_words s _ _ _ M R G).
  unfold saved_empty,saved_clone.
  repeat apply put_words;first [assumption | apply R | unfold word,radix;lia].
Qed.

Theorem empty_save_stack : forall s x y dst m r g,
  let t := saved_empty s x y dst m r g in
  t (frame_location s 0) = 0 /\ t (frame_location s 96) = g /\
  t (frame_location s 104) = r 3 /\ t (frame_location s 112) = r 12 /\
  t (frame_location s 120) = r 14 /\ t (frame_location s 128) = r 15 /\
  t (frame_location s 136) = m (frame_location s 136).
Proof.
  intros s x y dst m r g. cbv zeta. unfold saved_empty,saved_clone,saved_builder,put. rewrite !frame_eqb. repeat split.
Qed.

Theorem empty_save_helper : forall s x y dst m r g,
  let t := saved_empty s x y dst m r g in
  t (frame_location s (-56)) = g /\ t (frame_location s (-48)) = dst /\
  t (frame_location s (-40)) = r 12 /\ t (frame_location s (-32)) = r 13 /\
  t (frame_location s (-24)) = y /\ t (frame_location s (-16)) = x /\
  t (frame_location s (-8)) = 44.
Proof.
  intros s x y dst m r g. cbv zeta. unfold saved_empty,saved_clone,saved_builder,put. rewrite !frame_eqb. repeat split.
Qed.

Theorem saved_away : forall s a width, outside_frames s a width ->
  forall m i k v, 0 <= i < width -> -64 <= k < 144 ->
  put m (frame_location s k) v (a+i) = m (a+i).
Proof.
  intros * Away m i k v InA InS. unfold put.
  now rewrite (proj2 (Z.eqb_neq _ _) (frame_separation _ _ _ _ _ Away InA InS)).
Qed.

Theorem clone_save_away : forall s x y dst m r g a width, outside_frames s a width ->
  forall i, 0 <= i < width -> saved_clone s x y dst m r g (a+i) = m (a+i).
Proof.
  intros * Away i Pos. unfold saved_clone,saved_builder.
  repeat rewrite (saved_away _ _ _ Away _ _ _ _ Pos) by lia. reflexivity.
Qed.

Theorem empty_save_away : forall s x y dst m r g a width, outside_frames s a width ->
  forall i, 0 <= i < width -> saved_empty s x y dst m r g (a+i) = m (a+i).
Proof.
  intros * Away i Pos. unfold saved_empty. rewrite (saved_away _ _ _ Away _ _ _ _ Pos) by lia.
  exact (clone_save_away _ _ _ _ _ _ _ _ _ Away _ Pos).
Qed.
