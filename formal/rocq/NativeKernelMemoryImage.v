(* Read the integer and enumeration fields in structural order.
   Each field carries its own bytes, including every leading zero.
   Endianness changes byte order within a field, never field order. *)
From Stdlib Require Import List Bool ZArith Lia Setoid.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Definition octet b := (0 <=? b) && (b <? 256).

Definition decode_integer (low : bool) (k : ikind) (bs : list Z) :=
  let n := spelled (if low then bs else rev bs) in
  let bits := 8 * Z.of_nat (length bs) in
  if forallb octet bs then
    match k with
    | KBool => if Nat.eqb (length bs) 1 && (n <? 2) then Some n else None
    | KChar => if Nat.eqb (length bs) 1 then Some (signed_value 8 n) else None
    | KI w => if (bits =? w) && (0 <? w) then Some (signed_value w n) else None
    | KU w => if bits =? w then Some n else None
    | KLiteral => None
    end
  else None.

Lemma octets_exact : forall bs, forallb octet bs = true <-> Forall byte_value bs.
Proof.
  intros bs. rewrite forallb_forall, Forall_forall. unfold octet, byte_value.
  setoid_rewrite andb_true_iff. setoid_rewrite Z.leb_le. setoid_rewrite Z.ltb_lt. reflexivity.
Qed.

Lemma decode_exact : forall low k bs z,
  decode_integer low k bs = Some z <-> spells low k bs z.
Proof.
  intros low k bs z. unfold decode_integer, spells.
  rewrite <- octets_exact. destruct (forallb octet bs); [|split; [discriminate|intros [H _]; discriminate]].
  destruct k; cbv zeta;
    repeat match goal with
    | |- context [if ?b then Some _ else None] => destruct b eqn:Test
    end;
    repeat match goal with
    | T : (_ && _) = true |- _ => apply andb_true_iff in T as [? ?]
    | T : (_ && _) = false |- _ => apply andb_false_iff in T as [T|T]
    | T : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in T
    | T : Nat.eqb _ _ = false |- _ => apply Nat.eqb_neq in T
    | T : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in T
    | T : Z.eqb _ _ = false |- _ => apply Z.eqb_neq in T
    | T : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in T
    | T : Z.ltb _ _ = false |- _ => apply Z.ltb_ge in T
    end; (split; [intros Got; try discriminate; injection Got as <-; auto | intros Valid; intuition (try congruence; try lia)]).
Qed.

Lemma decoded_in_range : forall low k bs z,
  decode_integer low k bs = Some z -> in_kind k z = true.
Proof. intros. eapply spells_in_kind. apply decode_exact in H. exact H. Qed.

Fixpoint matches {A B} (test : A -> B -> bool) (xs : list A) (ys : list B) :=
  match xs, ys with
  | [], [] => true
  | x::xs, y::ys => test x y && matches test xs ys
  | _, _ => false
  end.

Lemma matches_exact : forall A B (test : A -> B -> bool) (R : A -> B -> Prop),
  (forall x y, test x y = true <-> R x y) ->
  forall xs ys, matches test xs ys = true <-> Forall2 R xs ys.
Proof.
  intros A B test R Eq xs. induction xs as [|x xs IH]; intros [|y ys]; cbn [matches].
  - split; [constructor|reflexivity].
  - split; [discriminate|intros H; inversion H].
  - split; [discriminate|intros H; inversion H].
  - rewrite andb_true_iff, Eq, IH. split; [intros [H T]; now constructor|intros H; inversion H; auto].
Qed.

Lemma matches_exists : forall A B (test : A -> B -> bool) xs,
  (exists ys, matches test xs ys = true) <-> Forall (fun x => exists y, test x y = true) xs.
Proof.
  intros A B test xs. induction xs as [|x xs IH].
  - split; [constructor|now exists []].
  - split.
    + intros [[|y ys] H]; [discriminate|]. cbn [matches] in H. apply andb_true_iff in H as [Head Tail].
      constructor; [now exists y|apply IH; now exists ys].
    + intros H. apply Forall_cons_iff in H as [[y Head] Tail]. apply IH in Tail as [ys Tail].
      exists (y::ys). cbn [matches]. now rewrite Head, Tail.
Qed.

Inductive field_read :=
| Scalar (kind : ikind) (number : Z)
| Unavailable.

Definition reads_field low f bs :=
  match f with
  | Scalar k z => match decode_integer low k bs with Some v => v =? z | None => false end
  | Unavailable => false
  end.

Definition readable low f := exists bs, reads_field low f bs = true.

Lemma readable_scalar : forall low k z,
  readable low (Scalar k z) <-> exists bs, spells low k bs z.
Proof.
  intros low k z. split.
  - intros [bs R]. exists bs. apply decode_exact. cbn [reads_field] in R.
    destruct (decode_integer low k bs); [apply Z.eqb_eq in R; congruence|discriminate].
  - intros [bs R]. exists bs. apply decode_exact in R. cbn [reads_field]. now rewrite R, Z.eqb_refl.
Qed.

Fixpoint scalar_fields (under : sym -> ikind) (v : value) : list field_read :=
  let fields := fix fields (fs : list (sym * value)) :=
    match fs with [] => [] | (_,w)::fs => scalar_fields under w ++ fields fs end in
  let items := fix items (vs : list value) :=
    match vs with [] => [] | w::vs => scalar_fields under w ++ items vs end in
  let rows := fix rows (rs : list (value * value)) :=
    match rs with [] => [] | (a,b)::rs => scalar_fields under a ++ scalar_fields under b ++ rows rs end in
  match v with
  | VInt k z => [Scalar k z]
  | VEnum e z => [Scalar (under e) z]
  | VObj _ fs => fields fs
  | VVec _ vs => items vs
  | VOpt _ (Some w) | VExp _ _ _ w | VAlt _ w | VUniq (Some w) => scalar_fields under w
  | VMap _ _ _ rs => rows rs
  | VInit _ | VUnexpected _ | VMoved | VUninit _ => [Unavailable]
  | _ => []
  end.

Lemma no_read : forall low, ~ Forall (readable low) [Unavailable].
Proof. intros low H. apply Forall_cons_iff in H as [[bs R] _]. discriminate. Qed.

Theorem fields_exact : forall low under v,
  Forall (readable low) (scalar_fields under v) <-> written low under v.
Proof.
  intros low under. apply (value_parts (fun v =>
    Forall (readable low) (scalar_fields under v) <-> written low under v)).
  - intros c fs H. cbn [scalar_fields written]. induction H as [|[f w] fs T _ IH].
    + split; constructor.
    + cbn [snd] in T. cbn. now rewrite Forall_app, T, IH.
  - intros t vs H. cbn [scalar_fields written]. induction H as [|w vs T _ IH].
    + split; constructor.
    + cbn. now rewrite Forall_app, T, IH.
  - intros t v H. exact H.
  - intros t e g v H. exact H.
  - intros i v H. exact H.
  - intros v H. exact H.
  - intros o k t rs H. cbn [scalar_fields written]. induction H as [|[a b] rs [A B] _ IH].
    + split; constructor.
    + cbn [fst snd] in A,B. cbn. now rewrite !Forall_app, A, B, IH.
  - intros vs. exact (conj (no_read low) (False_ind _)).
  - intros v. exact (conj (no_read low) (False_ind _)).
  - intros [k z|e z|s| | |t [v|]| | | |[v|]|o| |p|p|p f c|p i|c| | | |k]; try exact I;
      cbn [scalar_fields written]; try solve [split; constructor];
      try exact (conj (no_read low) (False_ind _));
      rewrite Forall_cons_iff, readable_scalar; intuition constructor.
Qed.

Theorem bytes_exact : forall low under owners,
  (exists image, matches (reads_field low) (flat_map (scalar_fields under) owners) image = true) <->
  Forall (written low under) owners.
Proof.
  intros low under owners. rewrite matches_exists. fold (readable low).
  induction owners as [|v vs IH]; [split; constructor|].
  cbn [flat_map]. now rewrite Forall_app, fields_exact, IH, Forall_cons_iff.
Qed.
