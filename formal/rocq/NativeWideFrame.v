(* The address and register conditions for the post-clone comparison
   follow from the decoded prologues on the representative layout. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxLogic NativeKernelLinearState NativeWideSubtract NativeX86Wide NativeX86Linear
  NativeWideMemory NativeX86Copy NativeWideEmpty NativeWideCaller NativeX86Result
  NativeWideImage NativeWideInputs NativeX86Stack NativeWideFinish NativeX86Clone.
Import ListNotations.
Local Open Scope Z_scope.

Lemma put_words : forall m a z, data_words m -> word z -> data_words (put m a z).
Proof. intros m a z W Z x. unfold put. destruct (x =? a); [exact Z|apply W]. Qed.

Lemma clone_words : forall m r g, data_words m -> data_words r -> word g ->
  data_words (cloned m r g).
Proof.
  intros m r g M R G. unfold cloned, clone_saved, caller_saved.
  repeat apply put_words; first [assumption | apply R | unfold word, radix; lia].
Qed.

Definition local_call refuse x y :=
  builder_call refuse (RVal (enc_expression [] x)) (RVal (enc_expression [] y)).

Lemma ready_exit : forall m r g t c o refuse,
  data_words m -> data_words r -> word g -> m 768 = 0 -> ready_regs r t ->
  let d := read_wide m 512 - read_wide m 768 in
  let z := convert (KI 128) d in let ok := in_kind (KI 128) d in
  exit_path (view (cloned m r g)) t c o 0 z ok /\
  pure (local_call refuse (read_wide m 512) (read_wide m 768)) [] 0
    (empty_result [] z ok) only_allocation.
Proof.
  intros m r g t c o refuse M R G E (T3 & T4 & T14 & T15 & _) d z ok.
  set (b := view (cloned m r g)).
  pose proof (viewed_bytes (cloned m r g)) as B.
  pose proof (clone_words m r g M R G) as W.
  assert (Fits : forall p, 0 <= p <= 1024 -> (16 | p) -> field_fits p).
  { unfold field_fits, radix. intros. split; [lia|]. split; [lia|assumption]. }
  assert (S : field_fits (t 4)) by (rewrite T4; apply Fits; [lia | exists 16; reflexivity]).
  assert (P : field_fits (t 15)) by (rewrite T15; apply Fits; [lia | exists 32; reflexivity]).
  assert (Q : field_fits (t 14)) by (rewrite T14; apply Fits; [lia | exists 48; reflexivity]).
  assert (T : result_fits (t 3)) by
    (rewrite T3; split; [apply Fits; [lia | exists 64; reflexivity] | unfold radix; lia]).
  assert (A : separated (t 4) (t 14)) by (unfold separated; lia).
  assert (F : frame_room (t 4) (t 3)) by (unfold frame_room, radix; lia).
  assert (N : pack b (t 14) = 0).
  { unfold b. rewrite T14, pack_view by (first [exact W | exists 96; reflexivity]). exact E. }
  assert (Zs : pack b (t 4) = 0).
  { unfold b. rewrite T4, pack_view by (first [exact W | exists 32; reflexivity]). reflexivity. }
  assert (X : constant_at b (t 15) = read_wide m 512).
  { unfold b. rewrite (constant_view _ _ W P), T15. reflexivity. }
  assert (Y : constant_at b (t 14) = read_wide m 768).
  { unfold b. rewrite (constant_view _ _ W Q), T14. reflexivity. }
  pose proof (builder_image b t c o refuse [] 0
    (RVal (enc_expression [] (read_wide m 512))) (RVal (enc_expression [] (read_wide m 768)))
    [] B S Q P T A N (below_nil _) (f_equal (enc_expression []) (eq_sym X))
    (f_equal (enc_expression []) (eq_sym Y))) as J.
  rewrite X, Y, Zs in J. split; [apply exit_of_image; first [assumption | exact (proj1 J)] | exact (proj2 J)].
Qed.
