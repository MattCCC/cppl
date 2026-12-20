From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
From CppL Require Import NativeKernelSysvFrames.
From CppL Require Import NativeKernelSysvSave.
From CppL Require Import NativeKernelSysvCall.
Import ListNotations.
Local Open Scope Z_scope.

Definition helper_exit_code :=
  [(ReadFS 40, 9); (CompareStack 8, 5); (IfDifferent 62, 2); (MoveReg 3 0, 3);
   (AddToStack 16, 4); (PopReg 3, 1); (PopReg 12, 2); (PopReg 13, 2);
   (PopReg 14, 2); (PopReg 15, 2); (NearReturn, 1)].

Definition ready_at s x y dst (r t : bank) :=
  t 3 = dst /\ t 4 = s /\ t 14 = y /\ t 15 = x /\
  t 12 = r 12 /\ t 13 = r 13 /\ t 5 = r 5.

Theorem exit_helper_at : forall s x y dst (r q m tls : bank),
  room_for_frames s -> q 4 = frame_location s (-64) -> q 5 = r 5 ->
  m (frame_location s (-56)) = tls 40 /\ m (frame_location s (-48)) = dst /\
  m (frame_location s (-40)) = r 12 /\ m (frame_location s (-32)) = r 13 /\
  m (frame_location s (-24)) = y /\ m (frame_location s (-16)) = x /\
  m (frame_location s (-8)) = 44 ->
  exists t, finish helper_exit_code 359 tls m q None = Some (Back 44 t) /\
    ready_at s x y dst r t.
Proof.
  intros * Room SP BP (Guard & D & R12 & R13 & Y & X & Return).
  unfold helper_exit_code. cbn [finish put Z.eqb Pos.eqb].
  rewrite SP,(frame_offset _ _ _ Room) by lia.
  change ((-64)+8)%Z with (-56)%Z. rewrite Guard,Z.eqb_refl.
  cbn [finish put Z.eqb Pos.eqb].
  repeat rewrite SP.
  repeat rewrite (frame_offset _ _ _ Room) by lia.
  change ((-64)+16)%Z with (-48)%Z.
  change ((-48)+8)%Z with (-40)%Z.
  change ((-40)+8)%Z with (-32)%Z.
  change ((-32)+8)%Z with (-24)%Z.
  change ((-24)+8)%Z with (-16)%Z.
  change ((-16)+8)%Z with (-8)%Z.
  change ((-8)+8)%Z with 0%Z.
  rewrite Return. eexists. split;[reflexivity|].
  unfold ready_at. cbn [put Z.eqb Pos.eqb].
  rewrite D,R12,R13,Y,X,BP. unfold frame_location. rewrite Z.add_0_r. repeat split.
Qed.

Theorem helper_returns_at : forall s x y dst m r tls, room_for_frames s ->
  exists t, clone_return 352 tls (helper_frame s x y dst m r (tls 40)) =
    Some (Back 44 t,saved_empty s x y dst m r (tls 40)) /\ ready_at s x y dst r t.
Proof.
  intros * Room. destruct clone_body as [Code Body].
  unfold clone_return. rewrite Code. cbn [clone_empty]. cbn [clone_empty skipn] in Body. rewrite Body.
  destruct (exit_helper_at s x y dst r (helper_regs s x y dst r (tls 40) (m x))
    (saved_empty s x y dst m r (tls 40)) tls Room eq_refl eq_refl
    (empty_save_helper _ _ _ _ _ _ _)) as (t & Run & Ready).
  exists t. split;[|assumption].
  change (option_map (fun v => (v,saved_empty s x y dst m r (tls 40)))
    (finish helper_exit_code 359 tls (saved_empty s x y dst m r (tls 40))
      (helper_regs s x y dst r (tls 40) (m x)) None) =
    Some (Back 44 t,saved_empty s x y dst m r (tls 40))).
  rewrite Run. reflexivity.
Qed.

Definition call_trace_at s x y dst tls m r t out :=
  exists b c, enter_builder tls (Frame (incoming_at s x y dst r) m) = Some b /\
    enter_clone tls b = Some (c,352) /\ clone_return 352 tls c = Some (Back 44 t,out).

Theorem empty_clone_at : forall s x y dst tls m r, room_for_frames s ->
  outside_frames s x 32 -> m x = 0 ->
  exists t, call_trace_at s x y dst tls m r t (saved_empty s x y dst m r (tls 40)) /\
    ready_at s x y dst r t.
Proof.
  intros * Room Away Empty.
  destruct (helper_branch s x y dst m r tls Room Away) as (b & Start & Next).
  rewrite Empty in Next.
  destruct (helper_returns_at s x y dst m r tls Room) as (t & Back & Ready).
  exists t. split;[|exact Ready].
  exists b,(helper_frame s x y dst m r (tls 40)). exact (conj Start (conj Next Back)).
Qed.
