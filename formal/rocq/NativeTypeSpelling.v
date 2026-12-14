(* A decoder for the exact describe(Type) spelling used by Normalize.
   Integer spellings are not prefix free (i1 versus i16). The continuation
   must begin with a non-digit or be empty. Nominal identities are consumed
   by byte count, never by scanning for a closing bracket. *)
From Stdlib Require Import List String Ascii Bool Arith Lia Decimal DecimalString DecimalNat.
From CppL Require Import Syntax Normalize.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition spelling_digit (a : ascii) : bool :=
  match DecimalString.uint_of_char a (Some Decimal.Nil) with
  | Some _ => true | None => false end.
Definition spelling_boundary (s : string) : bool :=
  match s with EmptyString => true | String a _ => negb (spelling_digit a) end.

Fixpoint spelling_uint (s : string) : Decimal.uint * string :=
  match s with
  | EmptyString => (Decimal.Nil, EmptyString)
  | String a tail =>
      if spelling_digit a then
        let '(d,rest) := spelling_uint tail in
        match DecimalString.uint_of_char a (Some d) with
        | Some n => (n,rest) | None => (Decimal.Nil,s) end
      else (Decimal.Nil,s)
  end.
Definition spelling_number (s : string) : nat * string :=
  let '(d,rest) := spelling_uint s in (Nat.of_uint d,rest).

Lemma spelling_uint_stop : forall s, spelling_boundary s = true ->
  spelling_uint s = (Decimal.Nil,s).
Proof.
  intros [|a s] H; [reflexivity|]. cbn [spelling_boundary] in H.
  apply negb_true_iff in H. cbn [spelling_uint]. now rewrite H.
Qed.
Lemma spelling_uint_digits : forall d rest,
  spelling_boundary rest = true ->
  spelling_uint (DecimalString.NilEmpty.string_of_uint d ++ rest) = (d,rest).
Proof.
  induction d; intros rest H; cbn [DecimalString.NilEmpty.string_of_uint String.append];
    try (now apply spelling_uint_stop).
  all: cbn [spelling_uint spelling_digit DecimalString.uint_of_char]; rewrite IHd by exact H; reflexivity.
Qed.
Lemma spelling_nat_digits : forall n rest,
  spelling_boundary rest = true -> spelling_number (decimal_nat n ++ rest) = (n,rest).
Proof.
  intros n rest H. unfold spelling_number, decimal_nat.
  pose proof (DecimalNat.Unsigned.of_to n) as N.
  destruct (Nat.to_uint n) eqn:E; try rewrite E in N;
    cbn [DecimalString.NilZero.string_of_uint].
  all: try solve [rewrite spelling_uint_digits by exact H; now rewrite N].
  cbn [String.append spelling_uint spelling_digit DecimalString.uint_of_char].
  rewrite spelling_uint_stop by exact H. change ((Nat.of_uint Decimal.Nil,rest) = (n,rest)).
  now rewrite N.
Qed.

Lemma spelling_nat_not_n : forall n rest,
  match decimal_nat n ++ rest with String "n"%char _ => false | _ => true end = true.
Proof. intros. unfold decimal_nat. destruct (Nat.to_uint n); reflexivity. Qed.
Lemma spelling_append_assoc : forall a b c, (a ++ b) ++ c = a ++ (b ++ c).
Proof. induction a; simpl; intros; [reflexivity|now rewrite IHa]. Qed.
Lemma spelling_append_empty : forall a, a ++ "" = a.
Proof. induction a; simpl; congruence. Qed.
Lemma spelling_length_append : forall a b, String.length (a ++ b) = String.length a + String.length b.
Proof. induction a; intros; simpl; [reflexivity|now rewrite IHa]. Qed.

Fixpoint spelling_strip (prefix s : string) : option string :=
  match prefix,s with
  | EmptyString,_ => Some s
  | String a p,String b r => if Ascii.eqb a b then spelling_strip p r else None
  | _,EmptyString => None end.
Lemma spelling_strip_exact : forall p s, spelling_strip p (p ++ s) = Some s.
Proof. induction p; intros; simpl; [reflexivity|]. rewrite Ascii.eqb_refl. apply IHp. Qed.

Fixpoint spelling_take (n : nat) (s : string) : option (string * string) :=
  match n with
  | O => Some (EmptyString,s)
  | S k => match s with
    | EmptyString => None
    | String a tail => match spelling_take k tail with
      | Some (p,r) => Some (String a p,r) | None => None end end
  end.
Lemma spelling_take_exact : forall p r,
  spelling_take (String.length p) (p ++ r) = Some (p,r).
Proof. induction p; intros; simpl; [reflexivity|now rewrite IHp]. Qed.

Inductive spelling_head :=
| HeadInt : nat -> bool -> spelling_head
| HeadFloat : fmt -> spelling_head
| HeadIndexed : nat -> spelling_head
| HeadValue : string -> spelling_head.

Definition spelling_header (t : ty) : spelling_head :=
  match t with
  | TInt w s => HeadInt w s | TFloat F => HeadFloat F
  | TIndexed _ k => HeadIndexed k | TValue id _ => HeadValue id end.
Fixpoint spelling_fields (ts : list ty) : string :=
  match ts with [] => "" | t::rest => type_order_key t ++ (";" ++ spelling_fields rest) end.
Definition spelling_body (t : ty) : string :=
  match t with
  | TIndexed U _ => type_order_key U ++ "}"
  | TValue _ ts => spelling_fields ts ++ "}"
  | _ => "" end.

(* The parsed header consumes the complete scalar spelling or the opening
   delimiter of a recursive type. It deliberately leaves every child and the
   caller's continuation untouched. *)
Definition spelling_read_header (s : string) : option (spelling_head * string) :=
  match s with
  | String "z"%char rest => Some (HeadInt 0 true,rest)
  | String "i"%char (String "n"%char rest) =>
      match spelling_strip "dexed[" rest with
      | Some digits => let '(k,tail) := spelling_number digits in
          option_map (fun r => (HeadIndexed k,r)) (spelling_strip "]{" tail)
      | None => None end
  | String "i"%char rest => let '(w,tail) := spelling_number rest in Some (HeadInt w true,tail)
  | String "u"%char rest => let '(w,tail) := spelling_number rest in Some (HeadInt w false,tail)
  | String "f"%char rest =>
      match spelling_strip "loat(binary32)" rest with
      | Some tail => Some (HeadFloat Binary32,tail)
      | None => option_map (fun tail => (HeadFloat Binary64,tail))
                  (spelling_strip "loat(binary64)" rest) end
  | String "v"%char rest =>
      match spelling_strip "alue[" rest with
      | Some digits => let '(n,tail) := spelling_number digits in
          match spelling_strip ":" tail with
          | Some name => match spelling_take n name with
            | Some (id,after) => option_map (fun r => (HeadValue id,r)) (spelling_strip "]{" after)
            | None => None end
          | None => None end
      | None => None end
  | _ => None end.

Lemma spelling_fields_unfold : forall ts,
  ((fix go (xs : list ty) : string :=
      match xs with [] => "" | U::us => type_order_key U ++ (";" ++ go us) end) ts) = spelling_fields ts.
Proof. reflexivity. Qed.

Lemma spelling_read_signed : forall w tail,
  spelling_boundary tail = true ->
  spelling_read_header (String "i"%char (decimal_nat w ++ tail)) = Some (HeadInt w true,tail).
Proof.
  intros w tail B. pose proof (spelling_nat_digits w tail B) as R.
  unfold decimal_nat in R |- *. destruct (Nat.to_uint w) eqn:E; try rewrite E in R;
    cbn [DecimalString.NilZero.string_of_uint] in R |- *;
    match type of R with
    | spelling_number ?input = _ =>
      change ((let '(n,r) := spelling_number input in Some (HeadInt n true,r)) = Some (HeadInt w true,tail));
      now rewrite R
    end.
Qed.

Theorem spelling_header_exact : forall T rest,
  spelling_boundary rest = true ->
  spelling_read_header (type_order_key T ++ rest) = Some (spelling_header T,spelling_body T ++ rest).
Proof.
  intros T rest B. destruct T as [w s|id ts|U k|F].
  - destruct s; destruct w as [|w].
    + reflexivity.
    + change (spelling_read_header (String "i"%char (decimal_nat (S w) ++ rest)) = Some (HeadInt (S w) true,rest)).
      now apply spelling_read_signed.
    + change ((let '(n,r) := spelling_number (decimal_nat 0 ++ rest) in Some (HeadInt n false,r)) = Some (HeadInt 0 false,rest)).
      now rewrite spelling_nat_digits.
    + change ((let '(n,r) := spelling_number (decimal_nat (S w) ++ rest) in Some (HeadInt n false,r)) = Some (HeadInt (S w) false,rest)).
      now rewrite spelling_nat_digits.
  - cbn [type_order_key spelling_header spelling_body]. rewrite spelling_fields_unfold.
    rewrite !spelling_append_assoc.
    change (match spelling_number (decimal_nat (String.length id) ++ (":" ++ id ++ "]{" ++ spelling_fields ts ++ "}" ++ rest)) with
      | (n,tail) => match spelling_strip ":" tail with
        | Some name => match spelling_take n name with
          | Some (i,after) => option_map (fun r => (HeadValue i,r)) (spelling_strip "]{" after)
          | None => None end | None => None end end = Some (HeadValue id, spelling_fields ts ++ "}" ++ rest)).
    rewrite spelling_nat_digits by reflexivity. rewrite spelling_strip_exact, spelling_take_exact, spelling_strip_exact.
    reflexivity.
  - cbn [type_order_key spelling_header spelling_body]. rewrite !spelling_append_assoc.
    change ((let '(n,tail) := spelling_number (decimal_nat k ++ ("]{" ++ type_order_key U ++ "}" ++ rest)) in
      option_map (fun r => (HeadIndexed n,r)) (spelling_strip "]{" tail)) = Some (HeadIndexed k,type_order_key U ++ "}" ++ rest)).
    rewrite spelling_nat_digits by reflexivity. rewrite spelling_strip_exact. reflexivity.
  - destruct F; reflexivity.
Qed.

(* Child comparisons always have a delimiter. A complete scalar spelling
   cannot consume any byte of that delimiter, and arbitrary embedded bytes
   in a nominal identity have already been consumed by its declared length. *)
Definition spelling_prefix_property (a : ty) : Prop := forall b l r,
  spelling_boundary l = true -> spelling_boundary r = true ->
  type_order_key a ++ l = type_order_key b ++ r -> a=b /\ l=r.
Lemma spelling_fields_exact : forall xs,
  Forall spelling_prefix_property xs -> forall ys l r,
  spelling_fields xs ++ ("}" ++ l) = spelling_fields ys ++ ("}" ++ r) -> xs=ys /\ l=r.
Proof.
  intros xs H. induction H as [|x xs P H IH]; intros [|y ys] l r E.
  - cbn [spelling_fields String.append] in E. split; congruence.
  - cbn [spelling_fields] in E. rewrite !spelling_append_assoc in E.
    destruct y as [w s|id ts|u k|f]; cbn [type_order_key String.append] in E;
      try discriminate; try (destruct f; discriminate); destruct (Nat.eqb w 0 && s); destruct s; discriminate.
  - cbn [spelling_fields] in E. rewrite !spelling_append_assoc in E.
    destruct x as [w s|id ts|u k|f]; cbn [type_order_key String.append] in E;
      try discriminate; try (destruct f; discriminate); destruct (Nat.eqb w 0 && s); destruct s; discriminate.
  - cbn [spelling_fields] in E. rewrite !spelling_append_assoc in E.
    unfold spelling_prefix_property in P.
    destruct (P y (";" ++ spelling_fields xs ++ "}" ++ l)
      (";" ++ spelling_fields ys ++ "}" ++ r) eq_refl eq_refl E) as [-> R].
    change (String ";"%char (spelling_fields xs ++ "}" ++ l) = String ";"%char (spelling_fields ys ++ "}" ++ r)) in R.
    injection R as R. destruct (IH ys l r R) as [-> ->]. auto.
Qed.
Theorem spelling_prefix_unique : forall a, spelling_prefix_property a.
Proof.
  induction a as [w s|id xs All|u k IH|F] using ty_ind';
    unfold spelling_prefix_property in *; intros b l r L R E;
    match type of E with type_order_key ?a ++ _ = _ =>
      pose proof (spelling_header_exact a l L) as A end;
    pose proof (spelling_header_exact b r R) as B;
    rewrite E in A; rewrite B in A;
    destruct b as [v t|name ys|v j|G]; cbn [spelling_header spelling_body] in A;
    try discriminate;
    match type of A with
    | Some (?h,?body) = Some (?h',?body') =>
        assert (Headers : h'=h) by congruence;
        assert (Bodies : body'=body) by congruence
    end;
    cbn [String.append] in Bodies; try solve [split; congruence].
  - assert (id=name) by congruence. subst name. rewrite !spelling_append_assoc in Bodies.
    destruct (spelling_fields_exact xs All ys l r Bodies) as [-> ->]. auto.
  - assert (k=j) by congruence. subst j. rewrite !spelling_append_assoc in Bodies.
    destruct (IH v ("}" ++ l) ("}" ++ r) eq_refl eq_refl Bodies) as [-> Rest].
    cbn [String.append] in Rest. split; [reflexivity|congruence].
Qed.
Theorem type_order_key_injective : forall a b, type_order_key a = type_order_key b -> a=b.
Proof.
  intros a b E. pose proof (spelling_prefix_unique a b "" "" eq_refl eq_refl) as U.
  rewrite !spelling_append_empty in U. exact (proj1 (U E)).
Qed.

Example spelling_identity_delimiters :
  spelling_read_header (type_order_key (TValue "]{;:123" [TInt 16 true])) =
  Some (HeadValue "]{;:123", "i16;}").
Proof. vm_compute. reflexivity. Qed.
Example spelling_indexed_nested :
  spelling_read_header (type_order_key (TIndexed (TValue "a" []) 123)) =
  Some (HeadIndexed 123, "value[1:a]{}}").
Proof. vm_compute. reflexivity. Qed.
Example spelling_value_with_embedded_nul :
  let id := String (Ascii.ascii_of_nat 0) "]{;:" in
  spelling_read_header (type_order_key (TValue id [TFloat Binary32])) =
  Some (HeadValue id, "float(binary32);}").
Proof. vm_compute. reflexivity. Qed.
Example spelling_width_followed_by_digit_is_not_boundary : spelling_boundary "6}" = false.
Proof. reflexivity. Qed.
Example spelling_width_followed_by_delimiter_is_boundary : spelling_boundary ";6}" = true.
Proof. reflexivity. Qed.
