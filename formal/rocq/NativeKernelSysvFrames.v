From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
Import ListNotations.
Local Open Scope Z_scope.

(* s is the stack pointer after the builder prologue. The helper
   frame starts 64 bytes below s and the caller rsp is s + 136. *)
Definition room_for_frames s := 64 <= s /\ s + 144 < radix /\ (16 | s).
Definition outside_frames s a width := a + width <= s - 64 \/ s + 144 <= a.
Definition frame_location s i := s + i.

Theorem frame_index_word : forall s i, room_for_frames s -> -64 <= i <= 144 ->
  word (frame_location s i).
Proof. intros * [Lower [Upper _]] Size. unfold word,frame_location. lia. Qed.

Theorem frame_offset : forall s i j, room_for_frames s -> -64 <= i+j <= 144 ->
  offset (frame_location s i) j = frame_location s (i+j).
Proof.
  intros * Room Pos. unfold offset. replace (frame_location s i + j) with (frame_location s (i+j))
    by (unfold frame_location;lia). apply Z.mod_small. now apply frame_index_word.
Qed.

Theorem frame_aligned : forall s i, room_for_frames s -> (8 | i) -> (8 | frame_location s i).
Proof.
  intros * [_ [_ [q Eq]]] [m At]. exists (2*q+m). unfold frame_location. lia.
Qed.

Theorem frame_eqb : forall s i j, (frame_location s i =? frame_location s j) = (i =? j).
Proof.
  intros. unfold frame_location. destruct (i =? j) eqn:Test.
  - apply Z.eqb_eq in Test. subst j. apply Z.eqb_refl.
  - apply Z.eqb_neq in Test. apply Z.eqb_neq. lia.
Qed.

Theorem frame_separation : forall s a width i j, outside_frames s a width ->
  0 <= i < width -> -64 <= j < 144 -> a+i <> frame_location s j.
Proof. unfold outside_frames,frame_location. intros. lia. Qed.

Theorem room_for_result : forall s out, room_for_frames s -> outside_frames s out 64 ->
  frame_room s out.
Proof. unfold room_for_frames,outside_frames,frame_room. intros. lia. Qed.

Theorem frames_away_from_rhs : forall s y, outside_frames s y 32 -> separated s y.
Proof. unfold outside_frames,separated. intros. lia. Qed.

Theorem frames_hold_constant : forall s, room_for_frames s -> field_fits s.
Proof. unfold room_for_frames,field_fits. intros s [L [H A]]. repeat split;try assumption;lia. Qed.

Theorem sysv_entry_alignment : forall s, room_for_frames s -> (frame_location s 136) mod 16 = 8.
Proof.
  intros * [_ [_ [q Eq]]]. unfold frame_location.
  replace (s+136) with (8+(q+8)*16) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.
