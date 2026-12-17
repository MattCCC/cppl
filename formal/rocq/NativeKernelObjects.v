(* Every object of the kernel's syntax classes, malformed or not.

   Syntax.v has only well-formed shapes: an operation is one of the known
   ones, a projection has one argument, a signedness is one of two. An object
   of the C++ classes need not be: an enumeration holds any value of its
   underlying type and a vector any number of elements. What a caller hands to
   the kernel is therefore one of the trees here, and `decode_*` says which
   tree of the model it stands for, if any. NativeTypeAdmission.raw_type is
   the same for types. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Checker Certificate CheckedSubstitution NativeTypeAdmission.
Import ListNotations.
Local Open Scope nat_scope.

#[warnings="-register-all"]
Inductive native_term : Type :=
| NVar (i : nat)
| NLit (w s : nat) (v : Z)
| NCall (d : nat) (ts : list native_term)
| NPrim (o w s : nat) (ts : list native_term)
| NProj (D : raw_type) (i : nat) (ts : list native_term)
| NElem (D : raw_type) (ts : list native_term)
| NFLit (F : nat) (b : Z)
| NFPrim (o : nat) (T : raw_type) (ts : list native_term).

Inductive native_prop : Type :=
| NEq (T : raw_type) (a b : native_term)
| NAll (T : raw_type) (P : native_prop)
| NImp (P Q : native_prop)
| NAnd (P Q : native_prop)
| NOr (P Q : native_prop)
| NFalse
| NEx (T : raw_type) (P : native_prop).

#[warnings="-register-all"]
Inductive native_evid : Type :=
| NERefl
| NEAllI (T : raw_type) (e : native_evid)
| NEAllE (P : native_prop) (e : native_evid) (t : native_term)
| NEHyp (k : nat)
| NEImpI (P : native_prop) (e : native_evid)
| NEImpE (P : native_prop) (e1 e2 : native_evid)
| NEEqE (T : raw_type) (a b : native_term) (C : native_prop) (e1 e2 : native_evid)
| NECond (T : raw_type) (c t f : native_term) (M : native_prop) (e1 e2 : native_evid)
| NELin (fs : list (native_prop * native_evid)) (k : certificate)
| NEAndI (e1 e2 : native_evid)
| NEAndE (P : native_prop) (e : native_evid) (right : bool)
| NEOrI (e : native_evid) (right : bool)
| NEOrE (P : native_prop) (e e1 e2 : native_evid)
| NEFalseE (e : native_evid)
| NEInd (T : raw_type) (e1 e2 : native_evid)
| NEExI (T : raw_type) (t : native_term) (P : native_prop) (e : native_evid)
| NEExE (P : native_prop) (e1 e2 : native_evid)
| NEFloat (k : nat) (ts : list raw_type)
| NEInt (k : nat) (ts : list raw_type).

(* Induction that reaches into the argument lists. *)
Section TypeInd.
  Variable P : raw_type -> Prop.
  Hypothesis HInt : forall w s, P (RawInt w s).
  Hypothesis HValue : forall i ts, Forall P ts -> P (RawValue i ts).
  Hypothesis HIndexed : forall k ts, Forall P ts -> P (RawIndexed k ts).
  Hypothesis HFloat : forall F, P (RawFloat F).
  Hypothesis HInvalid : P RawInvalid.
  Fixpoint raw_type_ind' (T : raw_type) : P T :=
    let fix go (l : list raw_type) : Forall P l :=
      match l with [] => @Forall_nil _ P | x :: xs => @Forall_cons _ P x xs (raw_type_ind' x) (go xs) end in
    match T with
    | RawInt w s => HInt w s | RawValue i ts => HValue i ts (go ts)
    | RawIndexed k ts => HIndexed k ts (go ts) | RawFloat F => HFloat F | RawInvalid => HInvalid
    end.
End TypeInd.
Section NativeTermInd.
  Variable P : native_term -> Prop.
  Hypothesis HVar : forall i, P (NVar i).
  Hypothesis HLit : forall w s v, P (NLit w s v).
  Hypothesis HCall : forall d ts, Forall P ts -> P (NCall d ts).
  Hypothesis HPrim : forall o w s ts, Forall P ts -> P (NPrim o w s ts).
  Hypothesis HProj : forall D i ts, Forall P ts -> P (NProj D i ts).
  Hypothesis HElem : forall D ts, Forall P ts -> P (NElem D ts).
  Hypothesis HFLit : forall F b, P (NFLit F b).
  Hypothesis HFPrim : forall o T ts, Forall P ts -> P (NFPrim o T ts).
  Fixpoint native_term_ind' (t : native_term) : P t :=
    let fix go (l : list native_term) : Forall P l :=
      match l with [] => @Forall_nil _ P | x :: xs => @Forall_cons _ P x xs (native_term_ind' x) (go xs) end in
    match t with
    | NVar i => HVar i | NLit w s v => HLit w s v | NCall d ts => HCall d ts (go ts)
    | NPrim o w s ts => HPrim o w s ts (go ts) | NProj D i ts => HProj D i ts (go ts)
    | NElem D ts => HElem D ts (go ts) | NFLit F b => HFLit F b | NFPrim o T ts => HFPrim o T ts (go ts)
    end.
End NativeTermInd.

(* What the members of the objects can hold: 8-bit enumerations, 16-bit
   widths, 32-bit indices, 128-bit values, and vectors and strings no longer
   than an address space can hold. Every live object satisfies this; a variant
   left without a value by a failed assignment is not one. *)
Definition fits_byte (n : nat) : Prop := (Z.of_nat n < 2 ^ 8)%Z.
Definition fits_width (n : nat) : Prop := (Z.of_nat n < 2 ^ 16)%Z.
Definition fits_index (n : nat) : Prop := (Z.of_nat n < 2 ^ 32)%Z.
Definition fits_size (n : nat) : Prop := (Z.of_nat n < 2 ^ 63)%Z.
Definition fits_wide (z : Z) : Prop := (- 2 ^ 127 <= z < 2 ^ 127)%Z.
Definition fits_long (z : Z) : Prop := (- 2 ^ 63 <= z < 2 ^ 63)%Z.
Definition fits_word (z : Z) : Prop := (0 <= z < 2 ^ 64)%Z.

Definition every {A} (P : A -> Prop) : list A -> Prop :=
  fix every (l : list A) := match l with [] => True | x :: l => P x /\ every l end.
Lemma every_forall : forall A (P : A -> Prop) l, every P l <-> Forall P l.
Proof.
  induction l as [|x l IH]; cbn [every]; split; intros H; auto.
  - destruct H. constructor; tauto.
  - inversion H; subst. tauto.
Qed.
Lemma every_nth : forall A (P : A -> Prop) l i x, every P l -> nth_error l i = Some x -> P x.
Proof. intros A P l i x H E. apply every_forall in H. rewrite Forall_forall in H. eapply H, nth_error_In, E. Qed.

Fixpoint fits_type (T : raw_type) : Prop :=
  match T with
  | RawInt w s => fits_width w /\ fits_byte s
  | RawValue i ts => fits_size (String.length i) /\ fits_size (List.length ts) /\ every fits_type ts
  | RawIndexed k ts => fits_wide k /\ fits_size (List.length ts) /\ every fits_type ts
  | RawFloat F => fits_byte F
  | RawInvalid => False
  end.
Fixpoint fits_term (t : native_term) : Prop :=
  match t with
  | NVar i => fits_index i
  | NLit w s v => fits_width w /\ fits_byte s /\ fits_wide v
  | NCall d ts => fits_index d /\ fits_size (List.length ts) /\ every fits_term ts
  | NPrim o w s ts => fits_byte o /\ fits_width w /\ fits_byte s /\ fits_size (List.length ts) /\ every fits_term ts
  | NProj D i ts => fits_type D /\ fits_index i /\ fits_size (List.length ts) /\ every fits_term ts
  | NElem D ts => fits_type D /\ fits_size (List.length ts) /\ every fits_term ts
  | NFLit F b => fits_byte F /\ fits_word b
  | NFPrim o T ts => fits_byte o /\ fits_type T /\ fits_size (List.length ts) /\ every fits_term ts
  end.
Fixpoint fits_prop (P : native_prop) : Prop :=
  match P with
  | NEq T a b => fits_type T /\ fits_term a /\ fits_term b
  | NAll T P | NEx T P => fits_type T /\ fits_prop P
  | NImp P Q | NAnd P Q | NOr P Q => fits_prop P /\ fits_prop Q
  | NFalse => True
  end.
Fixpoint fits_certificate (k : certificate) : Prop :=
  match k with
  | FarkasSum ms => fits_size (List.length ms) /\ every (fun m => fits_index (fst m) /\ fits_wide (snd m)) ms
  | IntegerSplit ts c a b =>
      fits_size (List.length ts) /\ every (fun m => fits_index (fst m) /\ fits_long (snd m)) ts /\ fits_long c
      /\ fits_certificate a /\ fits_certificate b
  | DisjunctionCases i a b => fits_index i /\ fits_certificate a /\ fits_certificate b
  end.
Fixpoint fits_evid (e : native_evid) : Prop :=
  match e with
  | NERefl => True
  | NEAllI T e => fits_type T /\ fits_evid e
  | NEAllE P e t => fits_prop P /\ fits_evid e /\ fits_term t
  | NEHyp k => fits_index k
  | NEImpI P e => fits_prop P /\ fits_evid e
  | NEImpE P e1 e2 => fits_prop P /\ fits_evid e1 /\ fits_evid e2
  | NEEqE T a b C e1 e2 =>
      fits_type T /\ fits_term a /\ fits_term b /\ fits_prop C /\ fits_evid e1 /\ fits_evid e2
  | NECond T c t f M e1 e2 =>
      fits_type T /\ fits_term c /\ fits_term t /\ fits_term f /\ fits_prop M /\ fits_evid e1 /\ fits_evid e2
  | NELin fs k => fits_size (List.length fs) /\ every (fun f => fits_prop (fst f) /\ fits_evid (snd f)) fs /\ fits_certificate k
  | NEAndI e1 e2 => fits_evid e1 /\ fits_evid e2
  | NEAndE P e _ => fits_prop P /\ fits_evid e
  | NEOrI e _ => fits_evid e
  | NEOrE P e e1 e2 => fits_prop P /\ fits_evid e /\ fits_evid e1 /\ fits_evid e2
  | NEFalseE e => fits_evid e
  | NEInd T e1 e2 => fits_type T /\ fits_evid e1 /\ fits_evid e2
  | NEExI T t P e => fits_type T /\ fits_term t /\ fits_prop P /\ fits_evid e
  | NEExE P e1 e2 => fits_prop P /\ fits_evid e1 /\ fits_evid e2
  | NEFloat k ts | NEInt k ts => fits_index k /\ fits_size (List.length ts) /\ every fits_type ts
  end.

(* The model's trees among them. *)
Definition sign_number (s : bool) : nat := if s then 0 else 1.
Definition fmt_number (F : fmt) : nat := match F with Binary32 => 0 | Binary64 => 1 end.
Definition op_number (o : op) : nat :=
  match o with
  | AddWrap => 0 | OEq => 1 | ONe => 2 | OLt => 3 | OLe => 4 | OGt => 5 | OGe => 6 | ONot => 7 | OSelect => 8
  | SubWrap => 9 | MulWrap => 10 | AddFits => 11 | SubFits => 12 | MulFits => 13 | OQuot => 14 | ORem => 15
  | OConvert => 16
  end.
Definition fop_number (o : fop) : nat :=
  match o with
  | FAdd => 0 | FSub => 1 | FMul => 2 | FDiv => 3 | FNeg => 4 | FEq => 5 | FLt => 6 | FLe => 7 | FUnord => 8
  | IsNan => 9 | IsInf => 10 | IsFinite => 11 | Signbit => 12 | FOfInt => 13 | FTrunc => 14 | FConvert => 15
  end.
Fixpoint native_of_term (t : term) : native_term :=
  match t with
  | Var i => NVar i
  | Lit w s v => NLit w (sign_number s) v
  | Call d ts => NCall d (map native_of_term ts)
  | Prim o w s ts => NPrim (op_number o) w (sign_number s) (map native_of_term ts)
  | Proj D i u => NProj (encode_native_type D) i [native_of_term u]
  | Elem D u x => NElem (encode_native_type D) [native_of_term u; native_of_term x]
  | FLit F b => NFLit (fmt_number F) b
  | FPrim o T ts => NFPrim (fop_number o) (encode_native_type T) (map native_of_term ts)
  end.
Fixpoint native_of_prop (P : prop) : native_prop :=
  match P with
  | PEq T a b => NEq (encode_native_type T) (native_of_term a) (native_of_term b)
  | PAll T P => NAll (encode_native_type T) (native_of_prop P)
  | PEx T P => NEx (encode_native_type T) (native_of_prop P)
  | PImp P Q => NImp (native_of_prop P) (native_of_prop Q)
  | PAnd P Q => NAnd (native_of_prop P) (native_of_prop Q)
  | POr P Q => NOr (native_of_prop P) (native_of_prop Q)
  | PFalse => NFalse
  end.

Definition sign_of (n : nat) : option bool := match n with 0 => Some true | 1 => Some false | _ => None end.
Definition fmt_of (n : nat) : option fmt := match n with 0 => Some Binary32 | 1 => Some Binary64 | _ => None end.
Definition op_of (n : nat) : option op :=
  nth_error [AddWrap; OEq; ONe; OLt; OLe; OGt; OGe; ONot; OSelect; SubWrap; MulWrap; AddFits; SubFits; MulFits;
             OQuot; ORem; OConvert] n.
Definition fop_of (n : nat) : option fop :=
  nth_error [FAdd; FSub; FMul; FDiv; FNeg; FEq; FLt; FLe; FUnord; IsNan; IsInf; IsFinite; Signbit; FOfInt; FTrunc;
             FConvert] n.
Fixpoint type_of_native (T : raw_type) : option ty :=
  match T with
  | RawInt w s => option_map (TInt w) (sign_of s)
  | RawValue i ts => option_map (TValue i) (collect (map type_of_native ts))
  | RawIndexed k [T] => if (k <? 0)%Z then None else option_map (fun T => TIndexed T (Z.to_nat k)) (type_of_native T)
  | RawFloat F => option_map TFloat (fmt_of F)
  | _ => None
  end.
Fixpoint term_of_native (t : native_term) : option term :=
  match t with
  | NVar i => Some (Var i)
  | NLit w s v => option_map (fun s => Lit w s v) (sign_of s)
  | NCall d ts => option_map (Call d) (collect (map term_of_native ts))
  | NPrim o w s ts =>
      match op_of o, sign_of s, collect (map term_of_native ts) with
      | Some o, Some s, Some ts => Some (Prim o w s ts) | _, _, _ => None end
  | NProj D i [u] => match type_of_native D, term_of_native u with Some D, Some u => Some (Proj D i u) | _, _ => None end
  | NElem D [u; x] =>
      match type_of_native D, term_of_native u, term_of_native x with
      | Some D, Some u, Some x => Some (Elem D u x) | _, _, _ => None end
  | NProj _ _ _ | NElem _ _ => None
  | NFLit F b => option_map (fun F => FLit F b) (fmt_of F)
  | NFPrim o T ts =>
      match fop_of o, type_of_native T, collect (map term_of_native ts) with
      | Some o, Some T, Some ts => Some (FPrim o T ts) | _, _, _ => None end
  end.
Fixpoint prop_of_native (P : native_prop) : option prop :=
  match P with
  | NEq T a b => match type_of_native T, term_of_native a, term_of_native b with
                 | Some T, Some a, Some b => Some (PEq T a b) | _, _, _ => None end
  | NAll T P => match type_of_native T, prop_of_native P with Some T, Some P => Some (PAll T P) | _, _ => None end
  | NEx T P => match type_of_native T, prop_of_native P with Some T, Some P => Some (PEx T P) | _, _ => None end
  | NImp P Q => match prop_of_native P, prop_of_native Q with Some P, Some Q => Some (PImp P Q) | _, _ => None end
  | NAnd P Q => match prop_of_native P, prop_of_native Q with Some P, Some Q => Some (PAnd P Q) | _, _ => None end
  | NOr P Q => match prop_of_native P, prop_of_native Q with Some P, Some Q => Some (POr P Q) | _, _ => None end
  | NFalse => Some PFalse
  end.

Lemma sign_of_number : forall s, sign_of (sign_number s) = Some s.
Proof. intros [|]; reflexivity. Qed.
Lemma fmt_of_number : forall F, fmt_of (fmt_number F) = Some F.
Proof. intros [|]; reflexivity. Qed.
Lemma op_of_number : forall o, op_of (op_number o) = Some o.
Proof. intros []; reflexivity. Qed.
Lemma fop_of_number : forall o, fop_of (fop_number o) = Some o.
Proof. intros []; reflexivity. Qed.
Lemma collect_map_some : forall A B C (f : B -> option C) (g : A -> B) (h : A -> C) l,
  Forall (fun a => f (g a) = Some (h a)) l -> collect (map f (map g l)) = Some (map h l).
Proof.
  intros A B C f g h l H. induction H as [|x xs Hx _ IH]; [reflexivity|]. cbn [map collect]. rewrite Hx, IH. reflexivity.
Qed.
Lemma collect_identity : forall A B (f : B -> option A) (g : A -> B) l,
  Forall (fun a => f (g a) = Some a) l -> collect (map f (map g l)) = Some l.
Proof. intros A B f g l H. rewrite (collect_map_some _ _ _ f g (fun a => a)) by exact H. now rewrite map_id. Qed.

Theorem type_of_encoded : forall T, type_of_native (encode_native_type T) = Some T.
Proof.
  induction T as [w s | i ts H | e k IH | F] using ty_ind'; cbn [encode_native_type type_of_native].
  - pose proof (sign_of_number s) as S. unfold sign_number in S. rewrite S. reflexivity.
  - rewrite collect_identity by exact H. reflexivity.
  - replace (Z.of_nat k <? 0)%Z with false by (symmetry; apply Z.ltb_ge; lia). rewrite IH. cbn [option_map].
    rewrite Nat2Z.id. reflexivity.
  - destruct F; reflexivity.
Qed.
Theorem term_of_encoded : forall t, term_of_native (native_of_term t) = Some t.
Proof.
  apply term_ind'; intros; cbn [native_of_term term_of_native];
    rewrite ?sign_of_number, ?fmt_of_number, ?op_of_number, ?fop_of_number, ?type_of_encoded;
    try (rewrite collect_identity by assumption); try reflexivity.
  - rewrite H. reflexivity.
  - rewrite H, H0. reflexivity.
Qed.
Theorem prop_of_encoded : forall P, prop_of_native (native_of_prop P) = Some P.
Proof.
  induction P; cbn [native_of_prop prop_of_native]; rewrite ?type_of_encoded, ?term_of_encoded, ?IHP, ?IHP1, ?IHP2; reflexivity.
Qed.

Lemma collect_maps : forall A B (f : A -> option B) (g : B -> A) l,
  Forall (fun a => forall b, f a = Some b -> g b = a) l -> forall r, collect (map f l) = Some r -> map g r = l.
Proof.
  intros A B f g l H. induction H as [|x xs Hx _ IH]; intros r E; cbn [map collect] in E; [injection E as <-; reflexivity|].
  destruct (f x) as [y|] eqn:Ex; [|discriminate]. destruct (collect (map f xs)) as [ys|]; [|discriminate].
  injection E as <-. cbn [map]. rewrite (Hx _ eq_refl), (IH _ eq_refl). reflexivity.
Qed.
Lemma sign_of_some : forall n s, sign_of n = Some s -> sign_number s = n.
Proof. intros [|[|n]] s E; inversion E; reflexivity. Qed.
Lemma fmt_of_some : forall n F, fmt_of n = Some F -> fmt_number F = n.
Proof. intros [|[|n]] F E; inversion E; reflexivity. Qed.
Lemma op_of_some : forall n o, op_of n = Some o -> op_number o = n.
Proof. intros n o E. do 17 (destruct n; [injection E as <-; reflexivity|]). destruct n; discriminate E. Qed.
Lemma fop_of_some : forall n o, fop_of n = Some o -> fop_number o = n.
Proof. intros n o E. do 16 (destruct n; [injection E as <-; reflexivity|]). destruct n; discriminate E. Qed.

(* Decoding loses nothing: what stands for a tree of the model is exactly the
   object that tree is encoded as. *)
Theorem encoded_type : forall T U, type_of_native T = Some U -> encode_native_type U = T.
Proof.
  induction T as [w s | i ts H | k ts H | F |] using raw_type_ind'; intros U E; cbn [type_of_native] in E.
  - destruct (sign_of s) eqn:S; [|discriminate]. injection E as <-. apply sign_of_some in S. cbn. now subst.
  - destruct (collect (map type_of_native ts)) as [Us|] eqn:C; [|discriminate]. injection E as <-.
    cbn [encode_native_type]. f_equal. exact (collect_maps _ _ _ _ _ H _ C).
  - destruct ts as [|T [|? ?]]; try discriminate. destruct (Z.ltb_spec k 0); [discriminate|].
    destruct (type_of_native T) as [V|] eqn:C; [|discriminate]. injection E as <-.
    cbn [encode_native_type]. inversion H; subst. rewrite (H3 _ C), Z2Nat.id by assumption. reflexivity.
  - destruct (fmt_of F) as [G|] eqn:C; [|discriminate]. injection E as <-. apply fmt_of_some in C. cbn. now subst.
  - discriminate.
Qed.
Theorem encoded_term : forall t u, term_of_native t = Some u -> native_of_term u = t.
Proof.
  induction t as [i | w s v | d ts H | o w s ts H | D i ts H | D ts H | F b | o T ts H] using native_term_ind';
    intros u E; cbn [term_of_native] in E.
  - injection E as <-. reflexivity.
  - destruct (sign_of s) eqn:S; [|discriminate]. injection E as <-. apply sign_of_some in S. cbn. now subst.
  - destruct (collect (map term_of_native ts)) as [us|] eqn:C; [|discriminate]. injection E as <-.
    cbn [native_of_term]. f_equal. exact (collect_maps _ _ _ _ _ H _ C).
  - destruct (op_of o) eqn:O; [|discriminate]. destruct (sign_of s) eqn:S; [|discriminate].
    destruct (collect (map term_of_native ts)) as [us|] eqn:C; [|discriminate]. injection E as <-.
    cbn [native_of_term]. apply op_of_some in O. apply sign_of_some in S. subst. f_equal. exact (collect_maps _ _ _ _ _ H _ C).
  - destruct ts as [|t [|? ?]]; try discriminate. destruct (type_of_native D) as [U|] eqn:T; [|discriminate].
    destruct (term_of_native t) as [x|] eqn:X; [|discriminate]. injection E as <-. inversion H; subst.
    cbn [native_of_term]. rewrite (encoded_type _ _ T), (H2 _ X). reflexivity.
  - destruct ts as [|t [|t' [|? ?]]]; try discriminate. destruct (type_of_native D) as [U|] eqn:T; [|discriminate].
    destruct (term_of_native t) as [x|] eqn:X; [|discriminate]. destruct (term_of_native t') as [y|] eqn:Y; [|discriminate].
    injection E as <-. inversion H as [|? ? H1 H2]; subst. inversion H2; subst.
    cbn [native_of_term]. rewrite (encoded_type _ _ T), (H1 _ X), (H4 _ Y). reflexivity.
  - destruct (fmt_of F) as [G|] eqn:C; [|discriminate]. injection E as <-. apply fmt_of_some in C. cbn. now subst.
  - destruct (fop_of o) eqn:O; [|discriminate]. destruct (type_of_native T) as [U|] eqn:ET; [|discriminate].
    destruct (collect (map term_of_native ts)) as [us|] eqn:C; [|discriminate]. injection E as <-.
    cbn [native_of_term]. apply fop_of_some in O. rewrite (encoded_type _ _ ET). subst. f_equal. exact (collect_maps _ _ _ _ _ H _ C).
Qed.
Theorem encoded_prop : forall P Q, prop_of_native P = Some Q -> native_of_prop Q = P.
Proof.
  induction P as [T a b | T P IH | P IHP Q IHQ | P IHP Q IHQ | P IHP Q IHQ | | T P IH]; intros R E; cbn [prop_of_native] in E.
  - destruct (type_of_native T) eqn:ET; [|discriminate]. destruct (term_of_native a) eqn:Ea; [|discriminate].
    destruct (term_of_native b) eqn:Eb; [|discriminate]. injection E as <-.
    cbn [native_of_prop]. rewrite (encoded_type _ _ ET), (encoded_term _ _ Ea), (encoded_term _ _ Eb). reflexivity.
  - destruct (type_of_native T) eqn:ET; [|discriminate]. destruct (prop_of_native P); [|discriminate]. injection E as <-.
    cbn [native_of_prop]. rewrite (encoded_type _ _ ET), (IH _ eq_refl). reflexivity.
  - destruct (prop_of_native P); [|discriminate]. destruct (prop_of_native Q); [|discriminate]. injection E as <-.
    cbn [native_of_prop]. rewrite (IHP _ eq_refl), (IHQ _ eq_refl). reflexivity.
  - destruct (prop_of_native P); [|discriminate]. destruct (prop_of_native Q); [|discriminate]. injection E as <-.
    cbn [native_of_prop]. rewrite (IHP _ eq_refl), (IHQ _ eq_refl). reflexivity.
  - destruct (prop_of_native P); [|discriminate]. destruct (prop_of_native Q); [|discriminate]. injection E as <-.
    cbn [native_of_prop]. rewrite (IHP _ eq_refl), (IHQ _ eq_refl). reflexivity.
  - injection E as <-. reflexivity.
  - destruct (type_of_native T) eqn:ET; [|discriminate]. destruct (prop_of_native P); [|discriminate]. injection E as <-.
    cbn [native_of_prop]. rewrite (encoded_type _ _ ET), (IH _ eq_refl). reflexivity.
Qed.
