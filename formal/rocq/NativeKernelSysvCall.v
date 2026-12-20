From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
From CppL Require Import NativeKernelSysvFrames.
From CppL Require Import NativeKernelSysvSave.
Import ListNotations.
Local Open Scope Z_scope.

Definition incoming_at s x y dst r :=
  put (put (put (put r 4 (frame_location s 136)) 7 dst) 6 x) 2 y.

Definition helper_args s x y dst r guard :=
  let p := put (put (put (put (put (incoming_at s x y dst r)
    4 (frame_location s 128)) 4 (frame_location s 120)) 4 (frame_location s 112))
    4 (frame_location s 104)) 4 (frame_location s 0) in
  let q := put (put (put (put p 14 y) 15 x) 3 dst) 0 guard in
  put (put (put q 7 (frame_location s 0)) 2 0) 4 (frame_location s (-8)).

Definition helper_regs s x y dst r guard root :=
  let p := helper_args s x y dst r guard in
  let q := put (put (put (put (put (put p
    4 (frame_location s (-16))) 4 (frame_location s (-24))) 4 (frame_location s (-32)))
    4 (frame_location s (-40))) 4 (frame_location s (-48))) 4 (frame_location s (-64)) in
  put (put (put q 3 (frame_location s 0)) 0 guard) 12 root.

Definition helper_frame s x y dst (m r : bank) guard :=
  Frame (helper_regs s x y dst r guard (m x)) (saved_clone s x y dst m r guard).

Theorem builder_enters_at : forall s x y dst m r tls, room_for_frames s ->
  enter_builder tls (Frame (incoming_at s x y dst r) m) =
  Some (Frame (helper_args s x y dst r (tls 40)) (saved_builder s m r (tls 40))).
Proof.
  intros * Room. destruct builder_prologue as [Code Body].
  unfold enter_builder. rewrite Code,Body.
  cbn [fold_left setup_step push file storage incoming_at put Z.eqb Pos.eqb].
  unfold push. cbn [put Z.eqb Pos.eqb].
  repeat rewrite (frame_offset _ _ _ Room) by lia. reflexivity.
Qed.

Theorem clone_enters_at : forall s x y dst m r tls, room_for_frames s ->
  outside_frames s x 32 ->
  enter_clone tls (Frame (helper_args s x y dst r (tls 40)) (saved_builder s m r (tls 40))) =
  Some (helper_frame s x y dst m r (tls 40), if m x =? 0 then 352 else 46).
Proof.
  intros * Room Away. destruct clone_prologue as [Code Body].
  unfold enter_clone. rewrite Code,Body.
  cbn [fold_left setup_step push file storage helper_args incoming_at put Z.eqb Pos.eqb].
  repeat rewrite (frame_offset _ _ _ Room) by lia.
  assert (Root : saved_clone s x y dst m r (tls 40) x = m x).
  { pose proof (clone_save_away s x y dst m r (tls 40) x 32 Away 0 ltac:(lia)) as Eq.
    now rewrite Z.add_0_r in Eq. }
  change (Some (Frame (helper_regs s x y dst r (tls 40) (saved_clone s x y dst m r (tls 40) x))
      (saved_clone s x y dst m r (tls 40)),
    offset 46 (if saved_clone s x y dst m r (tls 40) x =? 0 then 306 else 0)) =
    Some (helper_frame s x y dst m r (tls 40), if m x =? 0 then 352 else 46)).
  rewrite Root. destruct (m x =? 0);reflexivity.
Qed.

Theorem helper_branch : forall s x y dst m r tls,
  room_for_frames s -> outside_frames s x 32 ->
  exists b, enter_builder tls (Frame (incoming_at s x y dst r) m) = Some b /\
    enter_clone tls b = Some (helper_frame s x y dst m r (tls 40), if m x =? 0 then 352 else 46).
Proof.
  intros * Room Away. eexists. split;[exact (builder_enters_at _ _ _ _ _ _ _ Room)|].
  exact (clone_enters_at _ _ _ _ _ _ _ Room Away).
Qed.
