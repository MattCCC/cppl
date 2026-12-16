(* Decimal texts: what std::to_string writes, and what a loop that takes the
   digits of a number from the least one writes backwards, are the model's
   spelling of the number. Nothing here depends on the kernel. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Ascii DecimalString DecimalNat DecimalZ DecimalPos Decimal.
From CppL Require Import Normalize NativeTypeKey NativeCxxMachine.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition put_digit (c : nat) (d : uint) : uint :=
  match c with
  | 0 => D0 d | 1 => D1 d | 2 => D2 d | 3 => D3 d | 4 => D4 d
  | 5 => D5 d | 6 => D6 d | 7 => D7 d | 8 => D8 d | _ => D9 d
  end.
Fixpoint width_of (d : uint) : nat :=
  match d with
  | Nil => 0
  | D0 d | D1 d | D2 d | D3 d | D4 d | D5 d | D6 d | D7 d | D8 d | D9 d => S (width_of d)
  end.
Lemma width_put : forall c d, width_of (put_digit c d) = S (width_of d).
Proof. intros c d. do 10 (destruct c as [|c]; [reflexivity|]). reflexivity. Qed.

Lemma accumulated : forall d acc, Nat.of_uint_acc d acc = acc * 10 ^ width_of d + Nat.of_uint_acc d 0.
Proof.
  induction d; intros acc; cbn [Nat.of_uint_acc width_of]; [cbn; lia | ..];
    rewrite !Nat.tail_mul_spec; change (Nat.of_num_uint 10%uint) with 10;
    match goal with H : forall acc, _ |- Nat.of_uint_acc _ ?x = _ + Nat.of_uint_acc _ ?y => rewrite (H x), (H y) end;
    rewrite Nat.pow_succ_r'; nia.
Qed.
Lemma value_put : forall c d, c < 10 -> Nat.of_uint (put_digit c d) = c * 10 ^ width_of d + Nat.of_uint d.
Proof.
  intros c d H. unfold Nat.of_uint.
  do 10 (destruct c as [|c]; [cbn [put_digit Nat.of_uint_acc]; rewrite accumulated at 1; rewrite !Nat.tail_mul_spec; cbn; lia|]). lia.
Qed.
(* A numeral whose first digit is not 0 is the spelling of its value. *)
Lemma numeral_unique : forall c d, 0 < c < 10 -> Nat.to_uint (Nat.of_uint (put_digit c d)) = put_digit c d.
Proof.
  intros c d H. rewrite DecimalNat.Unsigned.to_of. destruct c as [|c]; [lia|].
  do 9 (destruct c as [|c]; [reflexivity|]). lia.
Qed.
Lemma digit_text : forall c d, c < 10 ->
  NilEmpty.string_of_uint (put_digit c d) = String (ascii_of_N (48 + N.of_nat c)) (NilEmpty.string_of_uint d).
Proof. intros c d H. do 10 (destruct c as [|c]; [reflexivity|]). lia. Qed.

(* std::to_string of a number that is not negative. *)
Lemma to_uint_positive : forall n, n <> 0 -> Z.to_int (Z.of_nat n) = Decimal.Pos (Nat.to_uint n).
Proof.
  assert (V : forall d acc, Z.of_nat (Nat.of_uint_acc d (Pos.to_nat acc)) = Z.pos (Pos.of_uint_acc d acc)).
  { induction d; intros acc; cbn [Nat.of_uint_acc Pos.of_uint_acc]; [apply positive_nat_Z | ..];
      rewrite Nat.tail_mul_spec; change (Nat.of_num_uint 10%uint) with (Pos.to_nat 10);
      match goal with H : forall acc, _ |- context [Pos.of_uint_acc _ ?q] => rewrite <- (H q) end; do 2 f_equal; lia. }
  assert (U : forall d, Z.of_int (Decimal.Pos d) = Z.of_nat (Nat.of_uint d)).
  { unfold Z.of_int, Z.of_uint, Nat.of_uint. induction d; cbn [Pos.of_uint Nat.of_uint_acc]; [reflexivity | ..];
      rewrite ?Nat.tail_mul_spec; change (Nat.of_num_uint 10%uint * 0) with 0.
    1: assumption.
    all: change (Z.of_N (N.pos ?p)) with (Z.pos p); rewrite <- V; reflexivity. }
  intros n H. assert (E : Z.of_nat n = Z.of_int (Decimal.Pos (Nat.to_uint n))) by (rewrite U, DecimalNat.Unsigned.of_to; reflexivity).
  rewrite E, DecimalZ.to_of. cbn [Decimal.norm].
  assert (N0 : unorm (Nat.to_uint n) = Nat.to_uint n) by (rewrite <- DecimalNat.Unsigned.to_of, DecimalNat.Unsigned.of_to; reflexivity).
  rewrite N0. reflexivity.
Qed.
Lemma spelled : forall n, NilZero.string_of_int (Z.to_int (Z.of_nat n)) = decimal_nat n.
Proof.
  intros [|n]; [reflexivity|]. rewrite to_uint_positive by discriminate. reflexivity.
Qed.

(* Digits written from the least one. *)
Lemma reversed_put : forall s c acc, reversed (s ++ String c "") acc = String c (reversed s acc).
Proof. induction s as [|a s IH]; intros c acc; cbn [String.append reversed]; [reflexivity | apply IH]. Qed.
(* The digits written so far are d; rest is what is left of n. *)
Definition digits_of (n rest : nat) (text : string) (d : uint) : Prop :=
  reversed text "" = NilEmpty.string_of_uint d /\ n = rest * 10 ^ width_of d + Nat.of_uint d /\
  (rest = 0 -> d = Nil \/ Nat.to_uint (Nat.of_uint d) = d).
Lemma digits_start : forall n, digits_of n n "" Nil.
Proof. intros n. split; [reflexivity|]. split; [cbn; lia | auto]. Qed.
Lemma digits_step : forall n rest text d, rest <> 0 -> digits_of n rest text d ->
  digits_of n (rest / 10) (text ++ String (ascii_of_N (48 + N.of_nat (rest mod 10))) "") (put_digit (rest mod 10) d).
Proof.
  intros n rest text d H (T & V & _). pose proof (Nat.mod_upper_bound rest 10 ltac:(lia)) as B.
  pose proof (Nat.div_mod rest 10 ltac:(lia)) as E. repeat split.
  - rewrite reversed_put, T, digit_text by exact B. reflexivity.
  - rewrite value_put, width_put, Nat.pow_succ_r' by exact B. nia.
  - intros Z. right. apply numeral_unique. lia.
Qed.
Lemma digits_end : forall n text d, n <> 0 -> digits_of n 0 text d -> reversed text "" = decimal_nat n.
Proof.
  intros n text d H (T & V & U). rewrite T. assert (E : n = Nat.of_uint d) by lia. unfold decimal_nat.
  destruct (U eq_refl) as [-> | D]; [exfalso; apply H; exact E|].
  rewrite E, D. unfold NilZero.string_of_uint. destruct d; [exfalso; apply H; exact E | reflexivity ..].
Qed.
Lemma reversed_nonempty : forall n text d, n <> 0 -> digits_of n 0 text d -> text <> "".
Proof.
  intros n text d H D ->. pose proof (digits_end _ _ _ H D) as E. exact (decimal_nonempty n (eq_sym E)).
Qed.
