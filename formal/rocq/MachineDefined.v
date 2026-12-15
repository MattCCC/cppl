(* C++L 1.2.0: the defined-operation fragment of the machine-integer model.

   All operations below are partial where ISO C++ makes them partial.  A
   successful result is the mathematical value, not a wrapped C++ value.
   Separating the definedness predicate from the total value representation
   prevents an arbitrary result being inferred from undefined execution.

   This is a new, source-independent mathematical model.  It does NOT prove
   that the C++ obligation generator implements it; that correspondence is a
   separate obligation for M5/M6 and the front-end. *)
From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Definition width_valid (w : nat) : bool := (1 <=? w)%nat.
Definition signed_min (w : nat) : Z := -(2 ^ Z.of_nat (Nat.pred w)).
Definition signed_max (w : nat) : Z := (2 ^ Z.of_nat (Nat.pred w)) - 1.
Definition unsigned_max (w : nat) : Z := (2 ^ Z.of_nat w) - 1.

Definition signed_fits (w : nat) (x : Z) : bool :=
  width_valid w && (signed_min w <=? x) && (x <=? signed_max w).

Definition unsigned_fits (w : nat) (x : Z) : bool :=
  width_valid w && (0 <=? x) && (x <=? unsigned_max w).

Lemma signed_fits_width : forall w x,
    signed_fits w x = true -> (1 <= w)%nat.
Proof.
  intros w x H. unfold signed_fits in H.
  apply andb_true_iff in H as [Pair _].
  apply andb_true_iff in Pair as [Width _].
  unfold width_valid in Width. now apply Nat.leb_le.
Qed.

Lemma signed_fits_bounds : forall w x,
    signed_fits w x = true -> signed_min w <= x <= signed_max w.
Proof.
  intros w x H. unfold signed_fits in H.
  apply andb_true_iff in H as [H Hhigh].
  apply andb_true_iff in H as [_ Hlow].
  apply Z.leb_le in Hlow. apply Z.leb_le in Hhigh. lia.
Qed.

Lemma unsigned_fits_bounds : forall w x,
    unsigned_fits w x = true -> 0 <= x <= unsigned_max w.
Proof.
  intros w x H. unfold unsigned_fits in H.
  apply andb_true_iff in H as [H Hhigh].
  apply andb_true_iff in H as [_ Hlow].
  apply Z.leb_le in Hlow. apply Z.leb_le in Hhigh. lia.
Qed.

Lemma signed_limits_order : forall w,
    (1 <= w)%nat -> signed_min w <= signed_max w.
Proof.
  intros w _.
  unfold signed_min, signed_max.
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (Nat.pred w)) ltac:(lia) ltac:(lia)).
  lia.
Qed.

Definition checked_signed_binary
    (f : Z -> Z -> Z) (w : nat) (lhs rhs : Z) : option Z :=
  if signed_fits w lhs && signed_fits w rhs && signed_fits w (f lhs rhs)
  then Some (f lhs rhs) else None.

Definition checked_unsigned_binary
    (f : Z -> Z -> Z) (w : nat) (lhs rhs : Z) : option Z :=
  if unsigned_fits w lhs && unsigned_fits w rhs &&
     unsigned_fits w (f lhs rhs)
  then Some (f lhs rhs) else None.

Definition checked_signed_add := checked_signed_binary Z.add.
Definition checked_signed_sub := checked_signed_binary Z.sub.
Definition checked_signed_mul := checked_signed_binary Z.mul.
Definition checked_unsigned_add := checked_unsigned_binary Z.add.
Definition checked_unsigned_sub := checked_unsigned_binary Z.sub.
Definition checked_unsigned_mul := checked_unsigned_binary Z.mul.

Theorem checked_signed_binary_exact : forall f w lhs rhs value,
    checked_signed_binary f w lhs rhs = Some value ->
    value = f lhs rhs /\
    signed_fits w lhs = true /\
    signed_fits w rhs = true /\
    signed_fits w value = true.
Proof.
  intros f w lhs rhs value H.
  unfold checked_signed_binary in H.
  destruct (signed_fits w lhs && signed_fits w rhs && signed_fits w (f lhs rhs))
    eqn:Valid; [|discriminate].
  inversion H; subst value; clear H.
  apply andb_true_iff in Valid as [Prefix Result].
  apply andb_true_iff in Prefix as [Left Right].
  repeat split; try reflexivity; assumption.
Qed.

Theorem checked_unsigned_binary_exact : forall f w lhs rhs value,
    checked_unsigned_binary f w lhs rhs = Some value ->
    value = f lhs rhs /\
    unsigned_fits w lhs = true /\
    unsigned_fits w rhs = true /\
    unsigned_fits w value = true.
Proof.
  intros f w lhs rhs value H.
  unfold checked_unsigned_binary in H.
  destruct (unsigned_fits w lhs && unsigned_fits w rhs && unsigned_fits w (f lhs rhs))
    eqn:Valid; [|discriminate].
  inversion H; subst value; clear H.
  apply andb_true_iff in Valid as [Prefix Last].
  apply andb_true_iff in Prefix as [Left Right].
  repeat split; try reflexivity; assumption.
Qed.

Definition signed_division_defined (w : nat) (lhs rhs : Z) : bool :=
  signed_fits w lhs && signed_fits w rhs &&
  negb (Z.eqb rhs 0) &&
  negb (Z.eqb lhs (signed_min w) && Z.eqb rhs (-1)).

Definition unsigned_division_defined (w : nat) (lhs rhs : Z) : bool :=
  unsigned_fits w lhs && unsigned_fits w rhs && negb (Z.eqb rhs 0).

Definition checked_signed_quot (w : nat) (lhs rhs : Z) : option Z :=
  if signed_division_defined w lhs rhs && signed_fits w (Z.quot lhs rhs)
  then Some (Z.quot lhs rhs) else None.

Definition checked_signed_rem (w : nat) (lhs rhs : Z) : option Z :=
  if signed_division_defined w lhs rhs && signed_fits w (Z.rem lhs rhs)
  then Some (Z.rem lhs rhs) else None.

Definition checked_unsigned_quot (w : nat) (lhs rhs : Z) : option Z :=
  if unsigned_division_defined w lhs rhs && unsigned_fits w (Z.quot lhs rhs)
  then Some (Z.quot lhs rhs) else None.

Definition checked_unsigned_rem (w : nat) (lhs rhs : Z) : option Z :=
  if unsigned_division_defined w lhs rhs && unsigned_fits w (Z.rem lhs rhs)
  then Some (Z.rem lhs rhs) else None.

Lemma signed_division_no_zero : forall w lhs rhs,
    signed_division_defined w lhs rhs = true -> rhs <> 0.
Proof.
  intros w lhs rhs H.
  unfold signed_division_defined in H.
  apply andb_true_iff in H as [Prefix _].
  apply andb_true_iff in Prefix as [_ Nonzero].
  apply negb_true_iff in Nonzero.
  now apply Z.eqb_neq.
Qed.

Lemma unsigned_division_no_zero : forall w lhs rhs,
    unsigned_division_defined w lhs rhs = true -> rhs <> 0.
Proof.
  intros w lhs rhs H.
  unfold unsigned_division_defined in H.
  apply andb_true_iff in H as [_ Nonzero].
  apply negb_true_iff in Nonzero.
  now apply Z.eqb_neq.
Qed.

Lemma signed_division_no_min_over_minus_one : forall w lhs rhs,
    signed_division_defined w lhs rhs = true ->
    ~ (lhs = signed_min w /\ rhs = -1).
Proof.
  intros w lhs rhs H [Min Minus].
  unfold signed_division_defined in H.
  apply andb_true_iff in H as [_ Safe].
  subst lhs rhs.
  rewrite Z.eqb_refl in Safe. simpl in Safe. discriminate.
Qed.

Theorem checked_signed_quot_exact : forall w lhs rhs value,
    checked_signed_quot w lhs rhs = Some value ->
    value = Z.quot lhs rhs /\
    signed_fits w value = true /\
    signed_division_defined w lhs rhs = true.
Proof.
  intros w lhs rhs value H.
  unfold checked_signed_quot in H.
  destruct (signed_division_defined w lhs rhs && signed_fits w (Z.quot lhs rhs))
    eqn:Valid; [|discriminate].
  inversion H; subst value; clear H.
  apply andb_true_iff in Valid as [D F].
  repeat split; try reflexivity; assumption.
Qed.

Theorem checked_signed_rem_exact : forall w lhs rhs value,
    checked_signed_rem w lhs rhs = Some value ->
    value = Z.rem lhs rhs /\
    signed_fits w value = true /\
    signed_division_defined w lhs rhs = true.
Proof.
  intros w lhs rhs value H.
  unfold checked_signed_rem in H.
  destruct (signed_division_defined w lhs rhs && signed_fits w (Z.rem lhs rhs))
    eqn:Valid; [|discriminate].
  inversion H; subst value; clear H.
  apply andb_true_iff in Valid as [D F].
  repeat split; try reflexivity; assumption.
Qed.

Definition checked_machine_cast (source destination : nat) (value : Z) : option Z :=
  if signed_fits source value && signed_fits destination value
  then Some value else None.

Lemma checked_machine_cast_preserves_value : forall source destination value result,
    checked_machine_cast source destination value = Some result ->
    result = value /\ signed_fits destination result = true.
Proof.
  intros source destination value result H.
  unfold checked_machine_cast in H.
  destruct (signed_fits source value && signed_fits destination value)
    eqn:Valid; [|discriminate].
  inversion H; subst result; clear H.
  apply andb_true_iff in Valid as [_ Destination].
  auto.
Qed.

(* Saturating operations are explicit library operations, not the semantics of
   the C++ operators.  The bounds are enforced before any narrowing. *)
Definition clamp_signed (w : nat) (value : Z) : Z :=
  if value <? signed_min w then signed_min w
  else if signed_max w <? value then signed_max w
  else value.

Definition saturating_add (w : nat) (lhs rhs : Z) : Z :=
  clamp_signed w (lhs + rhs).
Definition saturating_sub (w : nat) (lhs rhs : Z) : Z :=
  clamp_signed w (lhs - rhs).
Definition saturating_mul (w : nat) (lhs rhs : Z) : Z :=
  clamp_signed w (lhs * rhs).

Theorem clamp_signed_bounds : forall w value,
    (1 <= w)%nat ->
    signed_min w <= clamp_signed w value <= signed_max w.
Proof.
  intros w value Width.
  pose proof (signed_limits_order w Width) as Limits.
  unfold clamp_signed.
  destruct (value <? signed_min w) eqn:Low.
  - lia.
  - apply Z.ltb_ge in Low.
    destruct (signed_max w <? value) eqn:High.
    + lia.
    + apply Z.ltb_ge in High. lia.
Qed.

Theorem saturating_mul_bounds : forall w lhs rhs,
    (1 <= w)%nat ->
    signed_min w <= saturating_mul w lhs rhs <= signed_max w.
Proof. intros; unfold saturating_mul; now apply clamp_signed_bounds. Qed.

Theorem saturating_add_bounds : forall w lhs rhs,
    (1 <= w)%nat ->
    signed_min w <= saturating_add w lhs rhs <= signed_max w.
Proof. intros; unfold saturating_add; now apply clamp_signed_bounds. Qed.

Theorem saturating_sub_bounds : forall w lhs rhs,
    (1 <= w)%nat ->
    signed_min w <= saturating_sub w lhs rhs <= signed_max w.
Proof. intros; unfold saturating_sub; now apply clamp_signed_bounds. Qed.

(* Unsigned wrapping is a total ring operation; a signed C++ `*` is never
   interpreted by this operation without its separate representability proof. *)
Definition wrapping_unsigned (w : nat) (value : Z) : Z :=
  Z.modulo value (2 ^ Z.of_nat w).
Definition wrapping_add (w : nat) (lhs rhs : Z) : Z :=
  wrapping_unsigned w (lhs + rhs).
Definition wrapping_sub (w : nat) (lhs rhs : Z) : Z :=
  wrapping_unsigned w (lhs - rhs).
Definition wrapping_mul (w : nat) (lhs rhs : Z) : Z :=
  wrapping_unsigned w (lhs * rhs).

Theorem wrapping_unsigned_range : forall w value,
    0 <= wrapping_unsigned w value < 2 ^ Z.of_nat w.
Proof.
  intros w value. unfold wrapping_unsigned.
  apply Z.mod_pos_bound.
  apply Z.pow_pos_nonneg; lia.
Qed.
