(* A partial inverse for the actual description grammar used by Normalize.
   Identities are byte-counted, not split at punctuation. The parser is only
   proof infrastructure; the production comparator is unchanged. *)
From Stdlib Require Import List Bool Arith Lia String Ascii DecimalString DecimalNat.
From CppL Require Import Syntax Normalize.
Import ListNotations.
Local Open Scope string_scope.

Lemma key_app_assoc : forall a b c, (a ++ b) ++ c = a ++ (b ++ c).
Proof. induction a; intros; cbn [String.append]; congruence. Qed.
Fixpoint consume (prefix input : string) : option string :=
  match prefix,input with
  | EmptyString,_ => Some input
  | String a p,String b s => if Ascii.eqb a b then consume p s else None
  | _,_ => None
  end.
Lemma consume_exact : forall p r, consume p (p ++ r) = Some r.
Proof. induction p; intros r; cbn [consume String.append]; [reflexivity|]. now rewrite Ascii.eqb_refl, IHp. Qed.
Fixpoint take_bytes (n : nat) (input : string) : option (string * string) :=
  match n,input with
  | O,_ => Some (EmptyString,input)
  | S k,String a s => match take_bytes k s with
                      | Some (p,r) => Some (String a p,r) | None => None end
  | _,_ => None
  end.
Lemma take_bytes_exact : forall name r,
  take_bytes (String.length name) (name ++ r) = Some (name,r).
Proof. induction name; intros r; cbn [String.length String.append take_bytes]; [reflexivity|]. now rewrite IHname. Qed.
Definition is_digit (c : ascii) : bool :=
  Nat.leb 48 (Ascii.nat_of_ascii c) && Nat.leb (Ascii.nat_of_ascii c) 57.
Definition digit_boundary (r : string) : bool :=
  match r with EmptyString => true | String a _ => negb (is_digit a) end.
Fixpoint digit_prefix (input : string) : string * string :=
  match input with
  | EmptyString => (EmptyString,EmptyString)
  | String a s => if is_digit a then let '(p,r) := digit_prefix s in (String a p,r)
                  else (EmptyString,input)
  end.
Lemma digit_prefix_stop : forall r, digit_boundary r = true -> digit_prefix r = (EmptyString,r).
Proof.
  intros [|a r] H; cbn [digit_boundary digit_prefix] in *; [reflexivity|].
  apply negb_true_iff in H. now rewrite H.
Qed.
Lemma digit_prefix_uint : forall d r, digit_boundary r = true ->
  digit_prefix (DecimalString.NilEmpty.string_of_uint d ++ r) =
  (DecimalString.NilEmpty.string_of_uint d,r).
Proof.
  induction d; intros r B; cbn [DecimalString.NilEmpty.string_of_uint String.append digit_prefix];
    try (apply digit_prefix_stop; exact B).
  all: rewrite IHd by exact B; reflexivity.
Qed.
Lemma digit_prefix_decimal : forall n r, digit_boundary r = true ->
  digit_prefix (decimal_nat n ++ r) = (decimal_nat n,r).
Proof.
  intros n r B. unfold decimal_nat, DecimalString.NilZero.string_of_uint.
  destruct (Nat.to_uint n) eqn:E; try apply digit_prefix_uint; try exact B.
  all: try (change (digit_prefix (String "0" r) = ("0",r)); cbn [digit_prefix];
    rewrite digit_prefix_stop by exact B; reflexivity).
Qed.
Definition read_decimal (input : string) : option (nat * string) :=
  let '(d,r) := digit_prefix input in
  match DecimalString.NilZero.uint_of_string d with
  | Some u => Some (Nat.of_uint u,r) | None => None end.
Lemma decimal_decode_exact : forall n,
  option_map Nat.of_uint (DecimalString.NilZero.uint_of_string (decimal_nat n)) = Some n.
Proof.
  intro n. unfold decimal_nat. pose proof (DecimalNat.Unsigned.of_to n) as R.
  destruct (Nat.to_uint n) eqn:E; try rewrite E in R.
  { rewrite DecimalString.NilZero.usu_nil. cbn [option_map].
    change (Some (Nat.of_uint Decimal.Nil) = Some n). now rewrite R. }
  all: rewrite DecimalString.NilZero.usu by discriminate; cbn [option_map]; now rewrite R.
Qed.
Lemma read_decimal_exact : forall n r, digit_boundary r = true ->
  read_decimal (decimal_nat n ++ r) = Some (n,r).
Proof.
  intros n r B. unfold read_decimal. rewrite digit_prefix_decimal by exact B.
  pose proof (decimal_decode_exact n) as D.
  destruct (DecimalString.NilZero.uint_of_string (decimal_nat n)); cbn [option_map] in D;
    try discriminate. inversion D. reflexivity.
Qed.

(* The delimiter belongs to the enclosing grammar, never the identity. *)
Definition key_bind {A B} (x : option A) (f : A -> option B) : option B :=
  match x with Some y => f y | None => None end.
Definition parse_integer (signedness : bool) (input : string) : option (ty * string) :=
  key_bind (read_decimal input) (fun '(w,r) => Some (TInt w signedness,r)).
Lemma indexed_prefix_is_not_integer : forall suffix,
  parse_integer true ("ndexed[" ++ suffix) = None.
Proof. reflexivity. Qed.
Fixpoint parse_key (fuel : nat) (input : string) {struct fuel} : option (ty * string) :=
  match fuel with
  | O => None
  | S n =>
      match input with
      | String "z" r => Some (TInt 0 true,r)
      | String "u" r => parse_integer false r
      | String "i" r =>
          match parse_integer true r with
          | Some out => Some out
          | None => key_bind (consume "ndexed[" r) (fun s =>
              key_bind (read_decimal s) (fun '(k,s) =>
                key_bind (consume "]{" s) (fun s =>
                  key_bind (parse_key n s) (fun '(t,s) =>
                    key_bind (consume "}" s) (fun s => Some (TIndexed t k,s))))))
          end
      | String "v" r => key_bind (consume "alue[" r) (fun s =>
          key_bind (read_decimal s) (fun '(k,s) =>
            key_bind (consume ":" s) (fun s =>
              key_bind (take_bytes k s) (fun '(name,s) =>
                key_bind (consume "]{" s) (fun s =>
                  key_bind (parse_observations n s) (fun '(ts,s) => Some (TValue name ts,s)))))))
      | String "f" r =>
          match consume "loat(binary32)" r with
          | Some s => Some (TFloat Binary32,s)
          | None => key_bind (consume "loat(binary64)" r) (fun s => Some (TFloat Binary64,s))
          end
      | _ => None
      end
  end
with parse_observations (fuel : nat) (input : string) {struct fuel} : option (list ty * string) :=
  match fuel with
  | O => None
  | S n =>
      match consume "}" input with
      | Some r => Some ([],r)
      | None => key_bind (parse_key n input) (fun '(t,s) =>
               key_bind (consume ";" s) (fun s =>
                 key_bind (parse_observations n s) (fun '(ts,r) => Some (t::ts,r))))
      end
  end.

Fixpoint key_height (T : ty) : nat :=
  match T with
  | TInt _ _ | TFloat _ => 1%nat
  | TIndexed U _ => S (key_height U)
  | TValue _ ts => S ((fix go xs :=
      match xs with [] => 1%nat | x::rest => S (Nat.max (key_height x) (go rest)) end) ts)
  end.
Fixpoint observations_height (ts : list ty) : nat :=
  match ts with [] => 1%nat | x::rest => S (Nat.max (key_height x) (observations_height rest)) end.
Fixpoint observations_key (ts : list ty) : string :=
  match ts with [] => EmptyString | t::rest => type_order_key t ++ (";" ++ observations_key rest) end.
Lemma key_height_value : forall name ts,
  key_height (TValue name ts) = S (observations_height ts).
Proof. reflexivity. Qed.
Lemma key_value_spelling : forall name ts,
  type_order_key (TValue name ts) =
    "value[" ++ (decimal_nat (String.length name) ++ (":" ++ (name ++ ("]{" ++ (observations_key ts ++ "}"))))).
Proof. reflexivity. Qed.
Lemma key_indexed_spelling : forall t k,
  type_order_key (TIndexed t k) = "indexed[" ++ (decimal_nat k ++ ("]{" ++ (type_order_key t ++ "}"))).
Proof. reflexivity. Qed.
Lemma decimal_nonempty : forall n, decimal_nat n <> EmptyString.
Proof.
  intro n. intro E. pose proof (decimal_decode_exact n) as D. rewrite E in D. discriminate.
Qed.
Lemma key_not_closing : forall t r, consume "}" (type_order_key t ++ r) = None.
Proof. intros [w s|name ts|t k|F] r; try (destruct F; reflexivity); try reflexivity.
  destruct s, (Nat.eqb w 0) eqn:E; cbn [type_order_key]; try rewrite E; reflexivity.
Qed.
Definition type_key_roundtrip fuel := forall t r,
  (key_height t <= fuel)%nat -> digit_boundary r = true ->
  parse_key fuel (type_order_key t ++ r) = Some (t,r).
Definition observations_roundtrip fuel := forall ts r,
  (observations_height ts <= fuel)%nat ->
  parse_observations fuel (observations_key ts ++ ("}" ++ r)) = Some (ts,r).

Theorem key_parser_roundtrip : forall fuel,
  type_key_roundtrip fuel /\ observations_roundtrip fuel.
Proof.
  induction fuel as [|n [IHt IHo]].
  - split; [intros [w s|name ts|t k|F] r H B|intros [|t ts] r H];
      cbn [key_height observations_height] in H; lia.
  - split.
    + intros [w s|name ts|t k|F] r H B.
      * destruct s, (Nat.eqb w 0) eqn:W.
        -- apply Nat.eqb_eq in W. subst w. reflexivity.
        -- cbn [type_order_key]. try rewrite W.
           cbn [andb String.append parse_key]. unfold parse_integer, key_bind.
           now rewrite read_decimal_exact by exact B.
        -- cbn [type_order_key]. try rewrite W. cbn [andb String.append parse_key]. unfold parse_integer, key_bind.
           now rewrite read_decimal_exact by exact B.
        -- cbn [type_order_key]. try rewrite W. cbn [andb String.append parse_key]. unfold parse_integer, key_bind.
           now rewrite read_decimal_exact by exact B.
      * rewrite key_height_value in H. rewrite key_value_spelling.
        repeat rewrite key_app_assoc. cbn [String.append parse_key consume Ascii.eqb Bool.eqb].
        cbn [key_bind]. rewrite read_decimal_exact by reflexivity. cbn [key_bind String.append consume Ascii.eqb Bool.eqb].
        rewrite take_bytes_exact. cbn [key_bind String.append consume Ascii.eqb Bool.eqb].
        specialize (IHo ts r ltac:(lia)). cbn [String.append] in IHo.
        rewrite IHo. reflexivity.
      * cbn [key_height] in H. rewrite key_indexed_spelling.
        repeat rewrite key_app_assoc. cbn [String.append parse_key].
        (* The first byte after the i is n; the integer parser refuses. *)
        pose proof (indexed_prefix_is_not_integer (decimal_nat k ++ ("]{" ++ (type_order_key t ++ ("}" ++ r))))) as I.
        cbn [String.append] in I. rewrite I. cbn [consume key_bind String.append Ascii.eqb Bool.eqb].
        rewrite read_decimal_exact by reflexivity.
        specialize (IHt t ("}" ++ r) ltac:(lia) eq_refl). cbn [String.append] in IHt.
        cbn [key_bind String.append consume Ascii.eqb Bool.eqb]. rewrite IHt.
        reflexivity.
      * destruct F; reflexivity.
    + intros [|t ts] r H; [reflexivity|].
      cbn [observations_height] in H. cbn [observations_key].
      repeat rewrite key_app_assoc.
      assert (D : digit_boundary (";" ++ (observations_key ts ++ ("}" ++ r))) = true) by reflexivity.
      specialize (IHt t (";" ++ (observations_key ts ++ ("}" ++ r)))) as T.
      assert (A : (key_height t <= n)%nat) by lia.
      specialize (T A D).
      specialize (IHo ts r) as O. assert (C : (observations_height ts <= n)%nat) by lia.
      specialize (O C).
      cbn [parse_observations]. rewrite key_not_closing, T.
      cbn [String.append] in O. cbn [key_bind String.append consume Ascii.eqb Bool.eqb]. rewrite O. reflexivity.
Qed.

Theorem type_order_key_injective : forall a b, type_order_key a = type_order_key b -> a=b.
Proof.
  intros a b E. pose (fuel := Nat.max (key_height a) (key_height b)).
  destruct (key_parser_roundtrip fuel) as [P _].
  pose proof (P a EmptyString (Nat.le_max_l _ _) eq_refl) as A.
  pose proof (P b EmptyString (Nat.le_max_r _ _) eq_refl) as B.
  rewrite E in A. congruence.
Qed.

Definition unusual_identity := String (Ascii.ascii_of_nat 0)
  (String (Ascii.ascii_of_nat 255) ":;]}{").
Example unusual_identity_roundtrip :
  parse_key 20 (type_order_key (TValue unusual_identity
    [TIndexed (TFloat Binary64) 12; TValue "a:b" [TInt 8 true]])) =
  Some (TValue unusual_identity [TIndexed (TFloat Binary64) 12; TValue "a:b" [TInt 8 true]], EmptyString).
Proof. vm_compute. reflexivity. Qed.
