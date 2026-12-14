(* Integer boundary contracts for the restricted source semantics in
   NativeSourceFragment.v. No external solver or translator is needed. *)
From Stdlib Require Import ZArith Bool Lia.
From CppL Require Import Syntax Semantics Typing.
Open Scope Z_scope.

(* The native enum has underlying values 0 (signed), 1 (unsigned).
   Invalid enum values must not be accepted as either type. *)
Definition sign_valid (s : nat) : bool := Nat.leb s 1.
Definition signed (s : nat) : bool := Nat.eqb s 0.
Definition machine (w s : nat) : bool := int_ok w && sign_valid s.
Definition unbounded (w s : nat) : bool := Nat.eqb w 0 && signed s.
Definition supported (w s : nat) : bool := machine w s || unbounded w s.

Definition lower (w s : nat) : Z :=
  if machine w s then min_int w (signed s) else 0.
Definition upper (w s : nat) : Z :=
  if machine w s then max_int w (signed s) else 0.
Definition wide_magnitude : Z := 2 ^ 127 - 1.
Definition representable (w s : nat) (x : Z) : bool :=
  if unbounded w s then (-wide_magnitude <=? x) && (x <=? wide_magnitude)
  else machine w s && (lower w s <=? x) && (x <=? upper w s).

(* Mathematical value of the low w bits when interpreted at signedness s.
   The source-fragment semantics uses this reading of the residue. *)
Definition residue_read (w : nat) (s : bool) (x : Z) : Z :=
  let r := x mod 2 ^ Z.of_nat w in
  if s && (2 ^ (Z.of_nat w - 1) <=? r)
  then r - 2 ^ Z.of_nat w else r.
Definition wrapped (w s : nat) (x : Z) : Z :=
  if unbounded w s then x
  else if machine w s then residue_read w (signed s) x else 0.

Lemma supported_core : forall w s,
  supported w s = true -> int_ty_ok w (signed s) = true.
Proof.
  intros w s H. unfold supported, machine, unbounded in H.
  apply orb_true_iff in H as [H|H].
  - apply andb_true_iff in H as [W _]. apply int_ty_ok_machine. exact W.
  - unfold int_ty_ok. rewrite H. apply orb_true_r.
Qed.

Lemma supported_exact_valid_sign : forall w s,
  sign_valid s = true -> supported w s = int_ty_ok w (signed s).
Proof.
  intros w s H. unfold supported, machine, unbounded, int_ty_ok.
  rewrite H, andb_true_r. reflexivity.
Qed.

Lemma representable_core : forall w s x,
  representable w s x = true ->
  int_ty_ok w (signed s) = true /\ tin_range w (signed s) x.
Proof.
  intros w s x H. unfold representable in H.
  destruct (unbounded w s) eqn:U.
  - assert (S : supported w s = true).
    { unfold supported. rewrite U. apply orb_true_r. }
    split. { apply supported_core. exact S. }
    unfold unbounded in U. apply andb_true_iff in U as [W _].
    apply Nat.eqb_eq in W. subst w. simpl. exact I.
  - repeat rewrite andb_true_iff in H. destruct H as [[M L] R].
    assert (S : supported w s = true).
    { unfold supported. rewrite M. reflexivity. }
    split. { apply supported_core. exact S. }
    unfold lower in L. unfold upper in R. rewrite M in L, R.
    apply Z.leb_le in L. apply Z.leb_le in R.
    unfold machine in M. apply andb_true_iff in M as [W _].
    apply int_ok_width in W. apply (proj2 (tin_range_machine w (signed s) x W)).
    split; assumption.
Qed.

Lemma residue_read_core : forall w s x,
  residue_read w s x = wrap w s x.
Proof.
  intros w s x. unfold residue_read, wrap, modulus, max_int.
  destruct s; simpl; [|reflexivity].
  destruct (2 ^ (Z.of_nat w - 1) <=? x mod 2 ^ Z.of_nat w) eqn:A;
  destruct (2 ^ (Z.of_nat w - 1) - 1 <? x mod 2 ^ Z.of_nat w) eqn:B;
  try reflexivity.
  - apply Z.leb_le in A. apply Z.ltb_ge in B. lia.
  - apply Z.leb_gt in A. apply Z.ltb_lt in B. lia.
Qed.

Theorem wrapped_core : forall w s x,
  supported w s = true -> wrapped w s x = twrap w (signed s) x.
Proof.
  intros w s x H. unfold wrapped.
  destruct (unbounded w s) eqn:U.
  - unfold unbounded in U. apply andb_true_iff in U as [W _].
    apply Nat.eqb_eq in W. subst w. reflexivity.
  - unfold supported in H. rewrite U, orb_false_r in H.
    rewrite H, residue_read_core.
    unfold machine in H. apply andb_true_iff in H as [W _].
    apply int_ok_width in W. symmetry. apply twrap_machine. exact W.
Qed.

Theorem wrapped_in_core_range : forall w s x,
  supported w s = true -> tin_range w (signed s) (wrapped w s x).
Proof.
  intros w s x H. rewrite wrapped_core by exact H. apply twrap_in_range.
Qed.

(* The signed input is interpreted in Z, the native magnitude in the unsigned
   128-bit domain. In particular -2^127 has the magnitude 2^127. *)
Definition magnitude_contract (x : Z) : Z := if x <? 0 then -x else x.

Lemma magnitude_contract_abs : forall x, magnitude_contract x = Z.abs x.
Proof.
  intros [|p|p]; reflexivity.
Qed.

Lemma magnitude_contract_bound : forall x,
  - (2 ^ 127) <= x < 2 ^ 127 -> 0 <= magnitude_contract x <= 2 ^ 127.
Proof.
  intros x H. unfold magnitude_contract. destruct (x <? 0) eqn:E.
  - apply Z.ltb_lt in E. lia.
  - apply Z.ltb_ge in E. lia.
Qed.
