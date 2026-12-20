From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
Import ListNotations.
Local Open Scope Z_scope.

(* Separate observations of the platform guard at the two checks.
   Both compare at offset 40. They need not equal other TLS entries. *)
Theorem helper_guard_changed : forall s x y dst m r g (tls : bank),
  room_for_frames s -> tls 40 <> g ->
  clone_return 352 tls (helper_frame s x y dst m r g) =
    Some (GuardFailure 437,saved_empty s x y dst m r g).
Proof.
  intros * Room Change. destruct clone_body as [Code Body].
  unfold clone_return. rewrite Code. cbn [clone_empty]. cbn [clone_empty skipn] in Body. rewrite Body.
  change (option_map (fun v => (v,saved_empty s x y dst m r g))
    (finish helper_exit_code 359 tls (saved_empty s x y dst m r g)
      (helper_regs s x y dst r g (m x)) None) =
    Some (GuardFailure 437,saved_empty s x y dst m r g)).
  pose proof (proj1 (empty_save_helper s x y dst m r g)) as Guard.
  generalize Guard. generalize (saved_empty s x y dst m r g). intros bytes GuardAt.
  unfold helper_exit_code. cbn [finish helper_regs helper_args incoming_at put Pos.eqb Z.eqb].
  rewrite (frame_offset _ _ _ Room) by lia.
  change ((-64)+8)%Z with (-56)%Z.
  rewrite GuardAt,(proj2 (Z.eqb_neq _ _) Change). reflexivity.
Qed.

Theorem helper_guard_match : forall s x y dst m r g (tls : bank),
  room_for_frames s -> tls 40 = g ->
  exists t, clone_return 352 tls (helper_frame s x y dst m r g) =
    Some (Back 44 t,saved_empty s x y dst m r g) /\ ready_at s x y dst r t.
Proof. intros * Room <-. now apply helper_returns_at. Qed.

Theorem helper_guard_back_iff : forall s x y dst m r g (tls : bank),
  room_for_frames s ->
  ((exists pc t out, clone_return 352 tls (helper_frame s x y dst m r g) = Some (Back pc t,out)) <->
    tls 40 = g).
Proof.
  intros * Room. split.
  - intros (pc & t & out & Back). destruct (Z.eq_dec (tls 40) g) as [Eq|Ne];[assumption|].
    rewrite (helper_guard_changed _ _ _ _ _ _ _ _ Room Ne) in Back. discriminate.
  - intro Good. destruct (helper_guard_match s x y dst m r g tls Room Good) as [t [Back Ready]].
    exists 44,t,(saved_empty s x y dst m r g). exact Back.
Qed.

Theorem builder_guard_changed : forall s dst (tls : bank) bytes out saved,
  returned tls bytes out s dst saved ->
  tls 40 <> pack bytes (offset s 96) ->
  run_epilogue 407 tls out saved = Some (GuardFailure 596).
Proof.
  intros * Run Ne. unfold returned in Run. now rewrite (proj2 (Z.eqb_neq _ _) Ne) in Run.
Qed.

Theorem builder_guard_back_iff : forall s dst tls bytes out saved,
  returned tls bytes out s dst saved ->
  ((exists pc t, run_epilogue 407 tls out saved = Some (Back pc t)) <->
    tls 40 = pack bytes (offset s 96)).
Proof.
  intros * Run. split.
  - intros (pc & t & Step). destruct (Z.eq_dec (tls 40) (pack bytes (offset s 96))) as [Eq|Ne];[assumption|].
    rewrite (builder_guard_changed _ _ _ _ _ _ Run Ne) in Step. discriminate.
  - intros Same. unfold returned in Run. rewrite (proj2 (Z.eqb_eq _ _) Same) in Run.
    destruct Run as [t [Back Restored]]. eexists. exists t. exact Back.
Qed.
