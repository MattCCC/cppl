(* C++L 1.2.0: arithmetic definedness and explicit arithmetic modes.
   The machine semantics below are partial whenever ISO C++ has undefined
   behavior.  No unproved assumption can turn a failure into Some value. *)
From Stdlib Require Import ZArith Bool List Lia.
From CppL Require Import MachineDefined.
Open Scope Z_scope.

Inductive error : Type :=
| InvalidWidth | OperandOutOfRange | Overflow | DivisionByZero | DivisionOverflow | InvalidShift.
Inductive operation := Add | Subtract | Multiply | Divide | Remainder | ShiftLeft | ShiftRight.

Definition valid_shift (w : nat) (shift : Z) : bool :=
  width_valid w && (0 <=? shift) && (shift <? Z.of_nat w).

Definition binary_value (op : operation) (lhs rhs : Z) : Z :=
  match op with
  | Add => lhs + rhs
  | Subtract => lhs - rhs
  | Multiply => lhs * rhs
  | Divide => Z.quot lhs rhs
  | Remainder => Z.rem lhs rhs
  | ShiftLeft => lhs * 2 ^ rhs
  | ShiftRight => Z.shiftr lhs rhs
  end.

Definition checked_signed_op (w : nat) (op : operation) (lhs rhs : Z) : option Z :=
  match op with
  | Add => checked_signed_add w lhs rhs
  | Subtract => checked_signed_sub w lhs rhs
  | Multiply => checked_signed_mul w lhs rhs
  | Divide => checked_signed_quot w lhs rhs
  | Remainder => checked_signed_rem w lhs rhs
  | ShiftLeft =>
      if signed_fits w lhs && valid_shift w rhs && (0 <=? lhs) &&
         signed_fits w (lhs * 2 ^ rhs)
      then Some (lhs * 2 ^ rhs) else None
  | ShiftRight =>
      (* Negative right-shift arithmetic was implementation-defined in older
         C++; this model admits only nonnegative operands unconditionally. *)
      if signed_fits w lhs && valid_shift w rhs && (0 <=? lhs)
      then Some (Z.shiftr lhs rhs) else None
  end.

Definition checked_unsigned_op (w : nat) (op : operation) (lhs rhs : Z) : option Z :=
  match op with
  | Add | Subtract | Multiply =>
      if unsigned_fits w lhs && unsigned_fits w rhs
      then Some (wrapping_unsigned w (binary_value op lhs rhs)) else None
  | Divide => checked_unsigned_quot w lhs rhs
  | Remainder => checked_unsigned_rem w lhs rhs
  | ShiftLeft =>
      if unsigned_fits w lhs && valid_shift w rhs
      then Some (wrapping_unsigned w (lhs * 2 ^ rhs)) else None
  | ShiftRight =>
      if unsigned_fits w lhs && valid_shift w rhs
      then Some (Z.shiftr lhs rhs) else None
  end.

Lemma valid_shift_width : forall w shift,
    valid_shift w shift = true -> (1 <= w)%nat.
Proof.
  intros w shift H. unfold valid_shift in H.
  apply andb_true_iff in H as [Prefix _].
  apply andb_true_iff in Prefix as [Width _].
  now apply Nat.leb_le.
Qed.

Lemma valid_shift_bounds : forall w shift,
    valid_shift w shift = true -> 0 <= shift < Z.of_nat w.
Proof.
  intros w shift H. unfold valid_shift in H.
  apply andb_true_iff in H as [Prefix High].
  apply andb_true_iff in Prefix as [_ Low].
  apply Z.leb_le in Low. apply Z.ltb_lt in High. lia.
Qed.

Theorem signed_op_exact : forall w op lhs rhs result,
    checked_signed_op w op lhs rhs = Some result ->
    result = binary_value op lhs rhs.
Proof.
  intros w op lhs rhs result H.
  destruct op; simpl in *.
  - apply checked_signed_binary_exact in H. tauto.
  - apply checked_signed_binary_exact in H. tauto.
  - apply checked_signed_binary_exact in H. tauto.
  - apply checked_signed_quot_exact in H. tauto.
  - apply checked_signed_rem_exact in H. tauto.
  - destruct (signed_fits w lhs && valid_shift w rhs && (0 <=? lhs) &&
                signed_fits w (lhs * 2 ^ rhs));
      inversion H; reflexivity.
  - destruct (signed_fits w lhs && valid_shift w rhs && (0 <=? lhs));
      inversion H; reflexivity.
Qed.

Theorem signed_division_is_defined : forall w lhs rhs result,
    checked_signed_op w Divide lhs rhs = Some result ->
    rhs <> 0 /\ ~ (lhs = signed_min w /\ rhs = -1).
Proof.
  intros w lhs rhs result H.
  simpl in H. apply checked_signed_quot_exact in H as [_ [_ Defined]].
  split.
  - exact (signed_division_no_zero _ _ _ Defined).
  - exact (signed_division_no_min_over_minus_one _ _ _ Defined).
Qed.

Theorem unsigned_division_is_defined : forall w lhs rhs result,
    checked_unsigned_op w Divide lhs rhs = Some result -> rhs <> 0.
Proof.
  intros w lhs rhs result H. simpl in H.
  unfold checked_unsigned_quot in H.
  destruct (unsigned_division_defined w lhs rhs && unsigned_fits w (Z.quot lhs rhs)) eqn:B;
    [|discriminate].
  apply andb_true_iff in B as [D _].
  exact (unsigned_division_no_zero _ _ _ D).
Qed.

Theorem checked_mul_no_signed_overflow : forall w lhs rhs result,
    checked_signed_op w Multiply lhs rhs = Some result ->
    signed_fits w result = true /\ result = lhs * rhs.
Proof.
  intros w lhs rhs result H. simpl in H.
  apply checked_signed_binary_exact in H as [Value [_ [_ Fit]]].
  now split.
Qed.

Theorem signed_shift_requires_nonnegative : forall w lhs rhs result,
    checked_signed_op w ShiftLeft lhs rhs = Some result -> 0 <= lhs.
Proof.
  intros w lhs rhs result H. simpl in H.
  destruct (signed_fits w lhs && valid_shift w rhs && (0 <=? lhs) &&
            signed_fits w (lhs * 2 ^ rhs)) eqn:E; [|discriminate].
  apply andb_true_iff in E as [Prefix _].
  apply andb_true_iff in Prefix as [_ Nonnegative].
  now apply Z.leb_le in Nonnegative.
Qed.

(* The unsigned result range is stated for the two operations where its proof
   does not need any implicit conversion or architecture-specific primitive. *)
Theorem unsigned_wrap_result : forall w lhs rhs result,
    checked_unsigned_op w Add lhs rhs = Some result ->
    0 <= result < 2 ^ Z.of_nat w.
Proof.
  intros w lhs rhs result H. simpl in H.
  destruct (unsigned_fits w lhs && unsigned_fits w rhs) eqn:B; [|discriminate].
  inversion H; subst result; clear H.
  now apply wrapping_unsigned_range.
Qed.

Theorem unsigned_shift_guard : forall w lhs rhs result,
    checked_unsigned_op w ShiftRight lhs rhs = Some result ->
    0 <= rhs < Z.of_nat w.
Proof.
  intros w lhs rhs result H. simpl in H.
  destruct (unsigned_fits w lhs && valid_shift w rhs) eqn:B; [|discriminate].
  apply andb_true_iff in B as [_ Shift].
  now apply valid_shift_bounds in Shift.
Qed.
