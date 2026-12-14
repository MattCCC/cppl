(* The terms the resource rules build and the propositions they owe
   (docs/SPEC.md MEM-017, MEM-020), stated as resource/src/terms.cpp states
   them, and what each means.

   A producer and the checker spell each bound with these functions, so the
   checker compares bounds by spelling. Only the spelling settles a
   comparison: whatever it does not settle is owed as a proposition of the
   kernel's language, which the evidence proves. The lemmas here are what the
   rules' soundness rests on: an owed comparison the spelling settled does
   hold, and an owed proposition, once it holds, gives the comparison. *)

From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From CppL Require Import Syntax Semantics.

Open Scope Z_scope.

(* z, the mathematical integers: width 0, signed (kMathInteger). *)
Definition zty : ty := TInt 0 true.

(* Literal folding stops at this bound, so a folded literal never leaves the
   range of the kernel's 128-bit literals (kFoldBound). *)
Definition fold_bound : Z := 2 ^ 62.

Definition foldable (z : Z) : bool := (- fold_bound <=? z) && (z <=? fold_bound).

Definition integer (z : Z) : term := Lit 0 true z.

Definition integer_value (t : term) : option Z :=
  match t with
  | Lit 0 true z => Some z
  | _ => None
  end.

(* Both literals, and both within the folding bound. *)
Definition both_foldable (a b : term) : option (Z * Z) :=
  match integer_value a, integer_value b with
  | Some x, Some y => if foldable x && foldable y then Some (x, y) else None
  | _, _ => None
  end.

Definition literal_is (t : term) (z : Z) : bool :=
  match integer_value t with
  | Some x => x =? z
  | None => false
  end.

(* terms.cpp `plus`: fold two literals, drop an addend 0, else add. *)
Definition plus (a b : term) : term :=
  match both_foldable a b with
  | Some (x, y) => integer (x + y)
  | None =>
      if literal_is b 0 then a
      else if literal_is a 0 then b
      else Prim AddWrap 0 true [a; b]
  end.

(* terms.cpp `times`: fold two literals, drop a factor 1, else multiply. *)
Definition times (a b : term) : term :=
  match both_foldable a b with
  | Some (x, y) => integer (x * y)
  | None =>
      if literal_is b 1 then a
      else if literal_is a 1 then b
      else Prim MulWrap 0 true [a; b]
  end.

Definition compares (o : op) (a b : term) : prop := PEq u1 (Prim o 0 true [a; b]) (Lit 1 false 1).

Definition at_most (a b : term) : prop := compares OLe a b.
Definition below (a b : term) : prop := compares OLt a b.
Definition equal (a b : term) : prop := PEq zty a b.

Definition owe_at_most (a b : term) : option prop :=
  if term_eqb a b then None
  else match integer_value a, integer_value b with
       | Some x, Some y => if x <=? y then None else Some (at_most a b)
       | _, _ => Some (at_most a b)
       end.

Definition owe_below (a b : term) : option prop :=
  match integer_value a, integer_value b with
  | Some x, Some y => if x <? y then None else Some (below a b)
  | _, _ => Some (below a b)
  end.

Definition owe_equal (a b : term) : option prop := if term_eqb a b then None else Some (equal a b).

Section Meaning.

Variable Abs : Type.
Variable I : interp Abs.

Abbreviation val := (val Abs).
Abbreviation eval := (eval Abs I).
Abbreviation holds := (holds Abs I).

(* A term the checker typed at z evaluates to an integer: its value. *)
Definition integral (rho : list val) (t : term) : Prop := exists z, eval rho t = VZ z.

Definition value (rho : list val) (t : term) : Z := zv Abs (eval rho t).

Lemma integer_value_some : forall t z, integer_value t = Some z -> t = integer z.
Proof.
  intros t z H. destruct t as [| w s v | | | | | |]; try discriminate.
  destruct w; try discriminate. destruct s; try discriminate. now inversion H.
Qed.

Lemma value_integer : forall rho z, value rho (integer z) = z.
Proof. reflexivity. Qed.

Lemma twrap_z : forall z, twrap 0 true z = z.
Proof. reflexivity. Qed.

Lemma both_foldable_some : forall a b x y,
  both_foldable a b = Some (x, y) -> a = integer x /\ b = integer y.
Proof.
  intros a b x y H. unfold both_foldable in H.
  destruct (integer_value a) as [x'|] eqn:Ia; destruct (integer_value b) as [y'|] eqn:Ib; try discriminate.
  destruct (foldable x' && foldable y'); try discriminate. inversion H. subst.
  split; now apply integer_value_some.
Qed.

Lemma literal_is_true : forall t z, literal_is t z = true -> t = integer z.
Proof.
  intros t z H. unfold literal_is in H.
  destruct (integer_value t) as [x|] eqn:It; try discriminate.
  apply Z.eqb_eq in H. subst. now apply integer_value_some.
Qed.

Lemma eval_integer : forall rho z, eval rho (integer z) = VZ z.
Proof. reflexivity. Qed.

Lemma plus_value : forall rho a b,
  integral rho a -> integral rho b ->
  eval rho (plus a b) = VZ (value rho a + value rho b).
Proof.
  intros rho a b [x Ha] [y Hb]. unfold value. rewrite Ha, Hb. cbn [zv]. unfold plus.
  destruct (both_foldable a b) as [[x' y']|] eqn:F.
  - apply both_foldable_some in F. destruct F. subst a b.
    rewrite eval_integer in Ha, Hb. inversion Ha. inversion Hb. subst. reflexivity.
  - destruct (literal_is b 0) eqn:B.
    + apply literal_is_true in B. subst b. rewrite eval_integer in Hb. inversion Hb. subst.
      rewrite Ha. f_equal. lia.
    + destruct (literal_is a 0) eqn:A.
      * apply literal_is_true in A. subst a. rewrite eval_integer in Ha. inversion Ha. subst.
        rewrite Hb. reflexivity.
      * cbn [eval map]. rewrite Ha, Hb. reflexivity.
Qed.

Lemma plus_integral : forall rho a b, integral rho a -> integral rho b -> integral rho (plus a b).
Proof. intros rho a b Ha Hb. eexists. now apply plus_value. Qed.

Lemma value_plus : forall rho a b,
  integral rho a -> integral rho b -> value rho (plus a b) = value rho a + value rho b.
Proof. intros rho a b Ha Hb. unfold value at 1. now rewrite plus_value. Qed.

Lemma times_value : forall rho a b,
  integral rho a -> integral rho b ->
  eval rho (times a b) = VZ (value rho a * value rho b).
Proof.
  intros rho a b [x Ha] [y Hb]. unfold value. rewrite Ha, Hb. cbn [zv]. unfold times.
  destruct (both_foldable a b) as [[x' y']|] eqn:F.
  - apply both_foldable_some in F. destruct F. subst a b.
    rewrite eval_integer in Ha, Hb. inversion Ha. inversion Hb. subst. reflexivity.
  - destruct (literal_is b 1) eqn:B.
    + apply literal_is_true in B. subst b. rewrite eval_integer in Hb. inversion Hb. subst.
      rewrite Ha. f_equal. lia.
    + destruct (literal_is a 1) eqn:A.
      * apply literal_is_true in A. subst a. rewrite eval_integer in Ha. inversion Ha. subst.
        rewrite Hb. f_equal. lia.
      * cbn [eval map]. rewrite Ha, Hb. reflexivity.
Qed.

Lemma times_integral : forall rho a b, integral rho a -> integral rho b -> integral rho (times a b).
Proof. intros rho a b Ha Hb. eexists. now apply times_value. Qed.

Lemma integer_integral : forall rho z, integral rho (integer z).
Proof. intros. now exists z. Qed.

Lemma at_most_holds : forall rho a b,
  integral rho a -> integral rho b -> holds rho (at_most a b) <-> value rho a <= value rho b.
Proof.
  intros rho a b [x Ha] [y Hb]. unfold value. simpl. rewrite Ha, Hb. simpl.
  unfold b2v. destruct (x <=? y) eqn:E; split; intros H;
    first [lia | reflexivity | discriminate H | (inversion H; lia)].
Qed.

Lemma below_holds : forall rho a b,
  integral rho a -> integral rho b -> holds rho (below a b) <-> value rho a < value rho b.
Proof.
  intros rho a b [x Ha] [y Hb]. unfold value. simpl. rewrite Ha, Hb. simpl.
  unfold b2v. destruct (x <? y) eqn:E; split; intros H;
    first [lia | reflexivity | discriminate H | (inversion H; lia)].
Qed.

Lemma equal_holds : forall rho a b,
  integral rho a -> integral rho b -> holds rho (equal a b) <-> value rho a = value rho b.
Proof.
  intros rho a b [x Ha] [y Hb]. unfold value. simpl. rewrite Ha, Hb. simpl.
  split; intros H; [now inversion H | now subst].
Qed.

(* What the rules owe: met by the spelling, or owed and then holding. *)
Definition owed_holds (rho : list val) (o : option prop) : Prop :=
  match o with
  | None => True
  | Some P => holds rho P
  end.

Lemma owe_at_most_sound : forall rho a b,
  integral rho a -> integral rho b -> owed_holds rho (owe_at_most a b) -> value rho a <= value rho b.
Proof.
  intros rho a b Ia Ib. unfold owe_at_most.
  destruct (term_eqb a b) eqn:E.
  - apply term_eqb_eq in E. subst. lia.
  - destruct (integer_value a) as [x|] eqn:Va; destruct (integer_value b) as [y|] eqn:Vb;
      try (simpl; now apply at_most_holds).
    destruct (x <=? y) eqn:L; simpl; [| now apply at_most_holds].
    apply integer_value_some in Va. apply integer_value_some in Vb. subst.
    rewrite !value_integer. apply Z.leb_le in L. lia.
Qed.

Lemma owe_below_sound : forall rho a b,
  integral rho a -> integral rho b -> owed_holds rho (owe_below a b) -> value rho a < value rho b.
Proof.
  intros rho a b Ia Ib. unfold owe_below.
  destruct (integer_value a) as [x|] eqn:Va; destruct (integer_value b) as [y|] eqn:Vb;
    try (simpl; now apply below_holds).
  destruct (x <? y) eqn:L; simpl; [| now apply below_holds].
  apply integer_value_some in Va. apply integer_value_some in Vb. subst.
  rewrite !value_integer. apply Z.ltb_lt in L. lia.
Qed.

Lemma owe_equal_sound : forall rho a b,
  integral rho a -> integral rho b -> owed_holds rho (owe_equal a b) -> value rho a = value rho b.
Proof.
  intros rho a b Ia Ib. unfold owe_equal.
  destruct (term_eqb a b) eqn:E.
  - apply term_eqb_eq in E. now subst.
  - simpl. now apply equal_holds.
Qed.

End Meaning.
