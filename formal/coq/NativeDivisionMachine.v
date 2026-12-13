(* Positional quotient/remainder semantics for types.cpp::divide_magnitudes.
   Unlike the earlier prefix-quotient proof, this machine writes a quotient
   bit directly at its final position. All unsigned words have width 128;
   the low branch performs the two uint64_t casts and unsigned / and %.

   The mathematical bit semantics used below are for nonnegative unsigned
   words and the specific masks in this source fragment. They are not a
   compiler verification theorem or semantics of arbitrary C++ expressions. *)
From Coq Require Import ZArith List Bool Lia String.
From Coq Require Import ZArith.Zquot.
From CppL Require Import RestoringDivision NativeSourceFragment.
Import ListNotations.
Local Open Scope Z_scope.

Definition radix (n : nat) : Z := 2 ^ Z.of_nat n.
Definition word128 (x : Z) := x mod radix 128.
Definition bit_at (x : Z) (i : nat) := (x / radix i) mod 2.
Inductive bit_write := BitwiseOr | UnsignedAdd.
Record division_program := DivisionProgram {
  remainder_write : bit_write;
  quotient_write : bit_write
}.
Definition native_division_program := DivisionProgram BitwiseOr BitwiseOr.

(* OR with a single set bit either leaves the word alone or sets the bit.
   The second grammar alternative is useful to demonstrate syntax-directed
   evaluation, rather than a program-identity check followed by an oracle. *)
Definition put_bit mode (i : nat) x := word128
  (match mode with
   | BitwiseOr => if bit_at x i =? 0 then x + radix i else x
   | UnsignedAdd => x + radix i end).
Definition shift_remainder r := word128 (2*r).
Definition next_remainder mode r b :=
  let shifted := shift_remainder r in
  if b =? 0 then shifted else put_bit mode 0 shifted.
Definition division_step p n d (k : nat) (qr : Z*Z) : Z*Z :=
  let '(q,r) := qr in
  let t := next_remainder (remainder_write p) r (bit_at n k) in
  if d <=? t then (put_bit (quotient_write p) k q,t-d) else (q,t).
Fixpoint division_loop p n d (remaining : nat) (qr : Z*Z) : Z*Z :=
  match remaining with
  | O => qr
  | S k => division_loop p n d k (division_step p n d k qr)
  end.
Definition machine_divide p n d : option (Z*Z) :=
  if d =? 0 then None else
  if (n / radix 64 =? 0) && (d / radix 64 =? 0) then
    let lo_n := n mod radix 64 in let lo_d := d mod radix 64 in
    Some (lo_n / lo_d, lo_n mod lo_d)
  else Some (division_loop p n d 128 (0,0)).

Lemma radix_positive : forall k, 0 < radix k.
Proof. intro k. unfold radix. apply Z.pow_pos_nonneg; lia. Qed.
Lemma radix_successor : forall k, radix (S k) = 2 * radix k.
Proof.
  intro k. unfold radix. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity.
Qed.
Lemma bit_at_bounds : forall n k, 0 <= bit_at n k < 2.
Proof. intros. unfold bit_at. apply Z.mod_pos_bound; lia. Qed.
Lemma radix_split : forall n k,
  n mod radix (S k) = bit_at n k * radix k + n mod radix k.
Proof.
  intros n k. rewrite radix_successor. unfold bit_at.
  pose proof (radix_positive k) as P.
  pose proof (Z.div_mod n (radix k) ltac:(lia)) as N.
  pose proof (Z.div_mod (n / radix k) 2 ltac:(lia)) as Q.
  pose proof (Z.mod_pos_bound n (radix k) P) as R.
  pose proof (Z.mod_pos_bound (n/radix k) 2 ltac:(lia)) as B.
  pose proof (Z.div_mod n (2*radix k) ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound n (2*radix k) ltac:(lia)) as M.
  assert (E : n = (n / radix k / 2) * (2 * radix k) +
                    ((n / radix k) mod 2 * radix k + n mod radix k)).
  { rewrite N at 1. rewrite Q at 1. ring. }
  pose proof (div_pair_unique (2*radix k) n (n/radix k/2)
    ((n/radix k) mod 2 * radix k + n mod radix k)
    (n/(2*radix k)) (n mod (2*radix k)) ltac:(lia) ltac:(nia) M E ltac:(nia)) as U.
  inversion U; reflexivity.
Qed.
Lemma aligned_quotient_bit : forall q k,
  q mod radix (S k) = 0 -> bit_at q k = 0 /\
  q mod radix k = 0 /\ (q+radix k) mod radix k = 0.
Proof.
  intros q k A. rewrite radix_successor in A.
  pose proof (radix_positive k) as P.
  pose proof (Z.div_mod q (2*radix k) ltac:(lia)) as Q.
  rewrite A in Q.
  set (j := q / (2*radix k)) in Q.
  assert (E : q = (j*2)*radix k) by nia.
  assert (D : q/radix k = j*2).
  { rewrite E at 1. apply Z.div_mul. lia. }
  split.
  - unfold bit_at. rewrite D. apply Z.mod_mul. lia.
  - split.
    + rewrite E at 1. apply Z.mod_mul. lia.
    + replace (q+radix k) with ((j*2+1)*radix k) by nia.
      apply Z.mod_mul. lia.
Qed.
Lemma put_bit_exact : forall mode k q,
  bit_at q k = 0 -> 0 <= q+radix k < radix 128 ->
  put_bit mode k q = q+radix k.
Proof.
  intros [] k q B R; unfold put_bit, word128; [rewrite B; cbn [Z.eqb]|];
    now apply Z.mod_small.
Qed.
Lemma next_remainder_exact : forall mode r b,
  0 <= r -> 0 <= b < 2 -> 2*r+b < radix 128 ->
  next_remainder mode r b = 2*r+b.
Proof.
  intros mode r b R B M. unfold next_remainder, shift_remainder, word128.
  rewrite (Z.mod_small (2*r) (radix 128)) by lia.
  destruct (Z.eq_dec b 0) as [->|N].
  - cbn [Z.eqb]. lia.
  - assert (b = 1) by lia. subst b. cbn [Z.eqb].
    rewrite put_bit_exact.
    + reflexivity.
    + unfold bit_at. change ((2*r/1) mod 2 = 0). rewrite Z.div_1_r.
      replace (2*r) with (r*2) by ring. apply Z.mod_mul. lia.
    + change (0 <= 2*r+1 < radix 128). lia.
Qed.

(* n is decomposed into the contribution from already-set quotient bits,
   the partial remainder at its current position, and the unconsumed suffix.
   The quotient is aligned at the next bit position, so OR cannot overwrite
   an already-set bit. The proof never assumes an exact division result. *)
Definition positional_invariant n d (k : nat) (qr : Z*Z) : Prop :=
  0 <= fst qr /\ 0 <= snd qr < d /\ fst qr mod radix k = 0 /\
  n = fst qr*d + snd qr*radix k + n mod radix k.
Lemma remainder_shift_safe : forall d r b,
  0 < d <= radix 127 -> 0 <= r < d -> 0 <= b < 2 ->
  2*r+b < radix 128.
Proof.
  intros d r b D R B. change (2*r+b < radix (S 127)). rewrite radix_successor. lia.
Qed.
Theorem positional_step_invariant : forall p n d k qr,
  0 <= n < radix 128 -> 0 < d <= radix 127 ->
  positional_invariant n d (S k) qr ->
  positional_invariant n d k (division_step p n d k qr).
Proof.
  intros p n d k [q r] N D H.
  unfold positional_invariant in H. cbn [fst snd] in H.
  destruct H as [Q [R [Align Sum]]].
  pose proof (radix_positive k) as P.
  pose proof (bit_at_bounds n k) as B.
  pose proof (Z.mod_pos_bound n (radix k) P) as Rem.
  destruct (aligned_quotient_bit q k Align) as [Clear [A0 A1]].
  rewrite (radix_split n k), radix_successor in Sum.
  unfold division_step. rewrite next_remainder_exact by (try lia; eapply remainder_shift_safe; eauto).
  destruct (d <=? 2*r+bit_at n k) eqn:E.
  - apply Z.leb_le in E.
    assert (M : 0 <= q+radix k < radix 128).
    { assert (L : 0 <= (q+radix k)*(d-1)) by (apply Z.mul_nonneg_nonneg; lia).
      assert (R' : 0 <= (2*r+bit_at n k-d)*radix k) by (apply Z.mul_nonneg_nonneg; lia).
      nia. }
    rewrite put_bit_exact by assumption.
    unfold positional_invariant. cbn [fst snd]. repeat split; try assumption; nia.
  - apply Z.leb_gt in E. unfold positional_invariant. cbn [fst snd].
    repeat split; try assumption; nia.
Qed.
Theorem positional_loop_invariant : forall remaining p n d qr,
  0 <= n < radix 128 -> 0 < d <= radix 127 ->
  positional_invariant n d remaining qr ->
  positional_invariant n d 0 (division_loop p n d remaining qr).
Proof.
  induction remaining as [|k IH]; intros p n d qr N D H; cbn [division_loop].
  - exact H.
  - apply IH; try assumption. now apply positional_step_invariant.
Qed.
Theorem positional_division_exact : forall p n d,
  0 <= n < radix 128 -> 0 < d <= radix 127 ->
  division_loop p n d 128 (0,0) = (n/d,n mod d).
Proof.
  intros p n d N D.
  assert (H : positional_invariant n d 128 (0,0)).
  { unfold positional_invariant. cbn [fst snd].
    rewrite Z.mod_0_l by (pose proof (radix_positive 128); lia).
    rewrite Z.mod_small by exact N. repeat split; lia. }
  pose proof (positional_loop_invariant 128 p n d (0,0) N D H) as K.
  destruct (division_loop p n d 128 (0,0)) as [q r] eqn:E.
  unfold positional_invariant in K. cbn [fst snd] in K.
  change (0 <= q /\ 0 <= r < d /\ q mod 1 = 0 /\ n = q*d + r*1 + n mod 1) in K.
  rewrite !Z.mod_1_r in K. destruct K as [_ [R [_ Sum]]].
  pose proof (Z.mod_pos_bound n d ltac:(lia)) as Rem.
  pose proof (Z.div_mod n d ltac:(lia)) as Div.
  apply div_pair_unique with (d:=d) (n:=n); try assumption; nia.
Qed.
Lemma narrow_cast_exact : forall n,
  0 <= n -> n / radix 64 = 0 -> n mod radix 64 = n.
Proof.
  intros n N Q. pose proof (radix_positive 64) as P.
  pose proof (Z.div_mod n (radix 64) ltac:(lia)) as E. rewrite Q in E. lia.
Qed.
Theorem machine_division_exact : forall p n d,
  0 <= n < radix 128 -> 0 < d <= radix 127 ->
  machine_divide p n d = Some (n/d,n mod d).
Proof.
  intros p n d N D. unfold machine_divide.
  assert (NZ : (d =? 0) = false) by (apply Z.eqb_neq; lia). rewrite NZ.
  destruct ((n/radix 64 =? 0) && (d/radix 64 =? 0)) eqn:E.
  - apply andb_true_iff in E as [A B]. apply Z.eqb_eq in A. apply Z.eqb_eq in B.
    rewrite (narrow_cast_exact n ltac:(lia) A), (narrow_cast_exact d ltac:(lia) B). reflexivity.
  - now rewrite positional_division_exact by assumption.
Qed.

(* Parse each line of the fragment grammar. The only variable productions
   are the bit-setting expressions. Other loop bounds, operands, casts,
   initialization and early return must match the admitted grammar exactly. *)
Local Open Scope string_scope.
Definition parse_remainder_write line :=
  if String.eqb line "        rest = (rest << 1) | ((numerator >> bit) & 1);" then Some BitwiseOr
  else if String.eqb line "        rest = (rest << 1) + ((numerator >> bit) & 1);" then Some UnsignedAdd
  else None.
Definition parse_quotient_write line :=
  if String.eqb line "            quotient |= Unsigned{1} << bit;" then Some BitwiseOr
  else if String.eqb line "            quotient += Unsigned{1} << bit;" then Some UnsignedAdd
  else None.
Definition parse_division (src : list string) : option division_program :=
  match src with
  | [header; test; cast_n; cast_d; quotient; remainder; ret; close_fast; blank;
     zero_q; zero_r; loop; update_r; compare; sub; update_q; close_if; close_loop; close_fn] =>
    if String.eqb header "void divide_magnitudes(Unsigned numerator, Unsigned denominator, Unsigned& quotient, Unsigned& rest) {" &&
       String.eqb test "    if ((numerator >> 64) == 0 && (denominator >> 64) == 0) {" &&
       String.eqb cast_n "        const auto low_numerator = static_cast<std::uint64_t>(numerator);" &&
       String.eqb cast_d "        const auto low_denominator = static_cast<std::uint64_t>(denominator);" &&
       String.eqb quotient "        quotient = low_numerator / low_denominator;" &&
       String.eqb remainder "        rest = low_numerator % low_denominator;" &&
       String.eqb ret "        return;" && String.eqb close_fast "    }" && String.eqb blank "" &&
       String.eqb zero_q "    quotient = 0;" && String.eqb zero_r "    rest = 0;" &&
       String.eqb loop "    for (int bit = 127; bit >= 0; --bit) {" &&
       String.eqb compare "        if (rest >= denominator) {" &&
       String.eqb sub "            rest -= denominator;" &&
       String.eqb close_if "        }" && String.eqb close_loop "    }" && String.eqb close_fn "}" then
      match parse_remainder_write update_r, parse_quotient_write update_q with
      | Some r, Some q => Some (DivisionProgram r q)
      | _,_ => None end
    else None
  | _ => None end.
Close Scope string_scope.
Definition execute_division src n d :=
  match parse_division src with Some p => machine_divide p n d | None => None end.
Theorem parsed_division_refines : forall src p n d,
  parse_division src = Some p -> 0 <= n < radix 128 -> 0 < d <= radix 127 ->
  execute_division src n d = Some (n/d,n mod d).
Proof. intros src p n d S N D. unfold execute_division. rewrite S. now apply machine_division_exact. Qed.

(* Signed wrappers of types.cpp: magnitude uses the already proved
   two's-complement conversion, and the final unsigned-to-signed read is
   explicit. Only the representable quotient is considered here. The least
   signed value divided by -1 is not an exact signed quotient. *)
Definition signed_math_pair n d q r : Z*Z :=
  (if xorb (n <? 0) (d <? 0) then -q else q,
   if n <? 0 then -r else r).
Lemma magnitude_sign_split : forall x,
  Z.abs x = if x <? 0 then -x else x.
Proof.
  intro x. destruct (x <? 0) eqn:E.
  - apply Z.ltb_lt in E. apply Z.abs_neq; lia.
  - apply Z.ltb_ge in E. apply Z.abs_eq; lia.
Qed.
Lemma signed_pair_exact : forall n d q r,
  0 <= q -> 0 <= r < Z.abs d -> Z.abs n = q*Z.abs d+r ->
  signed_math_pair n d q r = (Z.quot n d,Z.rem n d).
Proof.
  intros n d q r Q B S. unfold signed_math_pair.
  rewrite (magnitude_sign_split n), (magnitude_sign_split d) in S.
  rewrite (magnitude_sign_split d) in B.
  destruct (n <? 0) eqn:N, (d <? 0) eqn:D; cbn [xorb] in *;
    pose proof (magnitude_sign_split d) as AD; rewrite D in AD;
    first [apply Z.ltb_lt in N | apply Z.ltb_ge in N];
    first [apply Z.ltb_lt in D | apply Z.ltb_ge in D].
  all: match goal with |- (?a,?b) = (Z.quot n d,Z.rem n d) =>
    let R := fresh "R" in let E := fresh "E" in
    assert (R : Zquot.Remainder n d b) by (unfold Zquot.Remainder; rewrite AD; lia);
    assert (E : n = d*a+b) by nia;
    destruct (Zquot_mod_unique_full n d a b R E) as [QR RR]; now rewrite QR, RR
  end.
Qed.
Definition signed_word_read x := if x <? radix 127 then x else x-radix 128.
Definition restore_signed_word neg x :=
  signed_word_read (if neg then word128 (unsigned_complement128 x+1) else x).
Lemma restore_signed_word_exact : forall neg x,
  0 <= x -> -radix 127 <= (if neg then -x else x) < radix 127 ->
  restore_signed_word neg x = if neg then -x else x.
Proof.
  intros [] x X R; unfold restore_signed_word, signed_word_read.
  - cbn [word128].
    replace (unsigned_complement128 x+1) with (radix 128-x) by
      (unfold unsigned_complement128, radix; change (2^128-1-x+1 = 2^128-x); ring).
    pose proof (radix_positive 127) as P.
    assert (W : radix 128 = 2*radix 127) by (change (radix (S 127) = _); apply radix_successor).
    destruct (Z.eq_dec x 0) as [->|NZ].
    + rewrite Z.sub_0_r, Z.mod_same by lia.
      assert (E : (0 <? radix 127) = true) by (apply Z.ltb_lt; lia). now rewrite E.
    + rewrite Z.mod_small by lia.
      assert (E : (radix 128-x <? radix 127) = false) by (apply Z.ltb_ge; lia).
      rewrite E. lia.
  - assert (E : (x <? radix 127) = true) by (apply Z.ltb_lt; lia). now rewrite E.
Qed.
Lemma abs_signed_range : forall x,
  -radix 127 <= x < radix 127 -> 0 <= Z.abs x <= radix 127.
Proof. intros x H. rewrite magnitude_sign_split. destruct (x <? 0) eqn:E;
  [apply Z.ltb_lt in E|apply Z.ltb_ge in E]; lia. Qed.
Definition execute_signed_division src n d :=
  match execute_division src (native_magnitude n) (native_magnitude d) with
  | Some (q,r) => Some (restore_signed_word (xorb (n <? 0) (d <? 0)) q,
                         restore_signed_word (n <? 0) r)
  | None => None end.
Theorem parsed_signed_division_refines : forall src p n d,
  parse_division src = Some p ->
  -radix 127 <= n < radix 127 -> -radix 127 <= d < radix 127 -> d <> 0 ->
  -radix 127 <= Z.quot n d < radix 127 ->
  execute_signed_division src n d = Some (Z.quot n d,Z.rem n d).
Proof.
  intros src p n d Parse N D NZ Qfit.
  pose proof (abs_signed_range n N) as AN.
  pose proof (abs_signed_range d D) as AD.
  assert (DP : 0 < Z.abs d) by (rewrite magnitude_sign_split; destruct (d <? 0) eqn:E;
    [apply Z.ltb_lt in E|apply Z.ltb_ge in E]; lia).
  assert (W : radix 128 = 2*radix 127) by (change (radix (S 127) = _); apply radix_successor).
  pose proof (radix_positive 127) as P.
  unfold execute_signed_division.
  rewrite (native_magnitude_sound n N), (native_magnitude_sound d D).
  rewrite (parsed_division_refines src p (Z.abs n) (Z.abs d) Parse ltac:(lia) ltac:(lia)).
  set (q := Z.abs n / Z.abs d). set (r := Z.abs n mod Z.abs d).
  assert (Q : 0 <= q) by (unfold q; apply Z.div_pos; lia).
  assert (R : 0 <= r < Z.abs d) by (unfold r; apply Z.mod_pos_bound; lia).
  assert (Sum : Z.abs n = q*Z.abs d+r).
  { unfold q,r. pose proof (Z.div_mod (Z.abs n) (Z.abs d) ltac:(lia)). nia. }
  pose proof (signed_pair_exact n d q r Q R Sum) as E.
  unfold signed_math_pair in E.
  assert (EQ : (if xorb (n <? 0) (d <? 0) then -q else q) = Z.quot n d) by congruence.
  assert (ER : (if n <? 0 then -r else r) = Z.rem n d) by congruence.
  rewrite (restore_signed_word_exact (xorb (n <? 0) (d <? 0)) q) by (try exact Q; rewrite EQ; exact Qfit).
  rewrite (restore_signed_word_exact (n <? 0) r) by (try lia; destruct (n <? 0); lia).
  now rewrite EQ, ER.
Qed.

(* The wrapper parser separates the selected register from its sign rule.
   Both actual functions allocate two unsigned locals, call the same loop,
   and reconstruct one selected register with complement plus one. *)
Inductive signed_register := QuotientRegister | RemainderRegister.
Inductive signed_rule := SignDifference | SignNumerator.
Record signed_wrapper := SignedWrapper {
  selected_register : signed_register;
  selected_sign : signed_rule
}.
Local Open Scope string_scope.
Definition parse_signed_return prefix line : option signed_register :=
  if String.eqb line (prefix ++ "~quotient + 1 : quotient);") then Some QuotientRegister
  else if String.eqb line (prefix ++ "~rest + 1 : rest);") then Some RemainderRegister
  else None.
Definition parse_signed_wrapper (src : list string) : option signed_wrapper :=
  match src with
  | [header; q; r; call; negative; ret; close] =>
      if String.eqb header "Wide divide(Wide numerator, Wide denominator) {" &&
         String.eqb q "    Unsigned quotient = 0;" && String.eqb r "    Unsigned rest = 0;" &&
         String.eqb call "    divide_magnitudes(magnitude(numerator), magnitude(denominator), quotient, rest);" &&
         String.eqb negative "    const bool negative = (numerator < 0) != (denominator < 0);" &&
         String.eqb close "}" then
        option_map (fun reg => SignedWrapper reg SignDifference)
          (parse_signed_return "    return static_cast<Wide>(negative ? " ret)
      else None
  | [header; q; r; call; ret; close] =>
      if String.eqb header "Wide remainder(Wide numerator, Wide denominator) {" &&
         String.eqb q "    Unsigned quotient = 0;" && String.eqb r "    Unsigned rest = 0;" &&
         String.eqb call "    divide_magnitudes(magnitude(numerator), magnitude(denominator), quotient, rest);" &&
         String.eqb close "}" then
        option_map (fun reg => SignedWrapper reg SignNumerator)
          (parse_signed_return "    return static_cast<Wide>(numerator < 0 ? " ret)
      else None
  | _ => None end.
Close Scope string_scope.
Definition run_signed_wrapper p n d (qr : Z*Z) :=
  restore_signed_word
    (match selected_sign p with SignDifference => xorb (n <? 0) (d <? 0)
     | SignNumerator => n <? 0 end)
    (match selected_register p with QuotientRegister => fst qr | RemainderRegister => snd qr end).
Definition execute_signed_wrappers division_src quotient_src remainder_src n d :=
  match parse_signed_wrapper quotient_src, parse_signed_wrapper remainder_src with
  | Some q,Some r =>
      match execute_division division_src (native_magnitude n) (native_magnitude d) with
      | Some qr => Some (run_signed_wrapper q n d qr,run_signed_wrapper r n d qr)
      | None => None end
  | _,_ => None end.
Theorem signed_wrappers_refine : forall ds qs rs p n d,
  parse_division ds = Some p ->
  parse_signed_wrapper qs = Some (SignedWrapper QuotientRegister SignDifference) ->
  parse_signed_wrapper rs = Some (SignedWrapper RemainderRegister SignNumerator) ->
  -radix 127 <= n < radix 127 -> -radix 127 <= d < radix 127 -> d <> 0 ->
  -radix 127 <= Z.quot n d < radix 127 ->
  execute_signed_wrappers ds qs rs n d = Some (Z.quot n d,Z.rem n d).
Proof.
  intros ds qs rs p n d P Q R N D NZ F. unfold execute_signed_wrappers.
  rewrite Q,R. change (execute_signed_division ds n d = _).
  eapply parsed_signed_division_refines; eauto.
Qed.
