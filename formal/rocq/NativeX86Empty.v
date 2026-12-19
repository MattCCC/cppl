(* Compose the decoded copy and test with the branch into the middle of
   constant_code. PCs are relative to the first instruction after the call
   that copies lhs.terms. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeWideSubtract
  NativeX86Wide NativeX86Linear NativeWideMemory NativeX86Copy.
Local Open Scope Z_scope.

Lemma advance : forall pc a b, offset (offset pc a) b = offset pc (a + b).
Proof.
  intros. unfold offset. rewrite Z.add_mod_idemp_l by (unfold radix; lia).
  now rewrite Z.add_assoc.
Qed.

Definition empty_trace pc s u t :=
  execute copy_code pc s = Some (u, offset pc 0xb2) /\
  execute direct_code (offset pc 0xb2) u =
    Some (t, offset pc (if negb (ofl t) then 0x158 else 0xca)).

Theorem empty_execution : forall pc s,
  let r := regs s in let m := mem s in
  data_words m -> field_fits (r 4) -> field_fits (r 14) ->
  separated (r 4) (r 14) -> m (r 14) = 0 ->
  let d := read_wide m (r 15) - read_wide m (r 14) in
  exists u t, empty_trace pc s u t /\
    negb (ofl t) = in_kind (KI 128) d /\
    read_wide (mem t) (r 4) = convert (KI 128) d /\
    data_words (mem t) /\
    (forall a, a <> offset (r 4) 16 -> a <> offset (r 4) 24 -> mem t a = m a).
Proof.
  intros pc s r m W P Q A E d.
  destruct (copy_execution pc s P Q A) as (u & X & M & R4 & R14 & L & H).
  fold r m in X, M, R4, R14. rewrite E in X.
  assert (U : data_words (mem u)) by (rewrite M; apply copied_words, W).
  destruct (direct_execution (offset pc 0xb2) u U L H) as (t & Y & O & V & D & F).
  assert (Diff : read_wide (mem u) (regs u 4) - read_wide (mem u) (regs u 14) = d).
  { rewrite R4, R14, M, (proj2 (untouched_rhs m _ (r 15) _ P Q A)).
    unfold copied. rewrite read_written. reflexivity. }
  rewrite Diff in Y, O, V. rewrite R4 in V, F. rewrite advance in Y.
  exists u, t. split.
  - split; [exact X|]. rewrite O. destruct (in_kind (KI 128) d); exact Y.
  - split; [exact O|]. split; [exact V|]. split; [exact D|].
    intros a N N'. rewrite F, M by assumption. apply write_frame; assumption.
Qed.
