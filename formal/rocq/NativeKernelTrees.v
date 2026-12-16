(* The model's own trees among the kernel's objects: what the object of a
   type, a term or a proposition looks like, what its members can hold, and
   that copying and comparing such objects is copying and comparing trees. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeTypeAdmission NativeCxxSyntax NativeCxxValue
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues.
Import ListNotations.
Local Open Scope nat_scope.

Abbreviation V_types ts := (VVec (RClass C_Type) (map enc_ty ts)) (only parsing).
Abbreviation V_terms ts := (VVec (RClass C_Term) (map enc_of_term ts)) (only parsing).
Abbreviation V_int w s := (enc_int w (sign_number s)).

(* The object of each form. *)
Lemma enc_ty_int : forall w s, enc_ty (TInt w s) = VObj C_Type [(F_node, VAlt 0 (V_int w s))].
Proof. intros w [|]; reflexivity. Qed.
Lemma enc_ty_value : forall i ts, enc_ty (TValue i ts) =
  VObj C_Type [(F_node, VAlt 1 (VObj C_ValueType [(F_identity, VStr i); (F_projections, V_types ts)]))].
Proof. intros. unfold enc_ty, enc_type. cbn [encode_native_type enc_type_node]. rewrite map_map. reflexivity. Qed.
Lemma enc_ty_indexed : forall U k, enc_ty (TIndexed U k) =
  VObj C_Type [(F_node, VAlt 2 (VObj C_IndexedType [(F_element, VVec (RClass C_Type) [enc_ty U]); (F_extent, V_wide (Z.of_nat k))]))].
Proof. reflexivity. Qed.
Lemma enc_ty_float : forall F, enc_ty (TFloat F) =
  VObj C_Type [(F_node, VAlt 3 (VObj C_FloatType [(F_format, VEnum E_FloatFormat (Z.of_nat (fmt_number F)))]))].
Proof. reflexivity. Qed.

Lemma enc_term_var : forall i, enc_of_term (Var i) =
  VObj C_Term [(F_node, VAlt 0 (VObj C_Var [(F_index, VObj C_VarIndex [(F_value, V_index i)])]))].
Proof. reflexivity. Qed.
Lemma enc_term_lit : forall w s v, enc_of_term (Lit w s v) =
  VObj C_Term [(F_node, VAlt 1 (VObj C_Literal [(F_type, V_int w s); (F_value, V_wide v)]))].
Proof. reflexivity. Qed.
Lemma enc_term_call : forall d ts, enc_of_term (Call d ts) =
  VObj C_Term [(F_node, VAlt 2 (VObj C_Call [(F_callee, VObj C_DefId [(F_value, V_index d)]); (F_arguments, V_terms ts)]))].
Proof. intros. unfold enc_of_term, enc_term. cbn [native_of_term enc_term_node]. rewrite map_map. reflexivity. Qed.
Lemma enc_term_prim : forall o w s ts, enc_of_term (Prim o w s ts) =
  VObj C_Term [(F_node, VAlt 3 (VObj C_Prim [(F_op, VEnum E_PrimOp (Z.of_nat (op_number o))); (F_type, V_int w s); (F_arguments, V_terms ts)]))].
Proof. intros. unfold enc_of_term, enc_term. cbn [native_of_term enc_term_node]. rewrite map_map. reflexivity. Qed.
Lemma enc_term_proj : forall D i u, enc_of_term (Proj D i u) =
  VObj C_Term [(F_node, VAlt 4 (VObj C_Projection [(F_domain, enc_ty D); (F_index, V_index i); (F_arguments, VVec (RClass C_Term) [enc_of_term u])]))].
Proof. reflexivity. Qed.
Lemma enc_term_elem : forall D u x, enc_of_term (Elem D u x) =
  VObj C_Term [(F_node, VAlt 5 (VObj C_Element [(F_domain, enc_ty D); (F_arguments, VVec (RClass C_Term) [enc_of_term u; enc_of_term x])]))].
Proof. reflexivity. Qed.
Lemma enc_term_flit : forall F b, enc_of_term (FLit F b) =
  VObj C_Term [(F_node, VAlt 6 (VObj C_FloatLiteral [(F_format, VEnum E_FloatFormat (Z.of_nat (fmt_number F))); (F_bits, VInt (KU 64) b)]))].
Proof. reflexivity. Qed.
Lemma enc_term_fprim : forall o T ts, enc_of_term (FPrim o T ts) =
  VObj C_Term [(F_node, VAlt 7 (VObj C_FloatPrim [(F_op, VEnum E_FloatOp (Z.of_nat (fop_number o))); (F_type, enc_ty T); (F_arguments, V_terms ts)]))].
Proof. intros. unfold enc_of_term, enc_term. cbn [native_of_term enc_term_node]. rewrite map_map. reflexivity. Qed.

Lemma enc_prop_eq : forall T a b, enc_of_prop (PEq T a b) =
  VObj C_Proposition [(F_node, VAlt 0 (VObj C_Eq [(F_type, enc_ty T); (F_lhs, enc_of_term a); (F_rhs, enc_of_term b)]))].
Proof. reflexivity. Qed.
Lemma enc_prop_all : forall T P, enc_of_prop (PAll T P) =
  VObj C_Proposition [(F_node, VAlt 1 (VObj C_Forall [(F_binder, enc_ty T); (F_body, box (enc_of_prop P))]))].
Proof. reflexivity. Qed.
Lemma enc_prop_imp : forall P Q, enc_of_prop (PImp P Q) =
  VObj C_Proposition [(F_node, VAlt 2 (VObj C_Implies [(F_premise, box (enc_of_prop P)); (F_conclusion, box (enc_of_prop Q))]))].
Proof. reflexivity. Qed.
Lemma enc_prop_and : forall P Q, enc_of_prop (PAnd P Q) =
  VObj C_Proposition [(F_node, VAlt 3 (VObj C_And [(F_left, box (enc_of_prop P)); (F_right, box (enc_of_prop Q))]))].
Proof. reflexivity. Qed.
Lemma enc_prop_or : forall P Q, enc_of_prop (POr P Q) =
  VObj C_Proposition [(F_node, VAlt 4 (VObj C_Or [(F_left, box (enc_of_prop P)); (F_right, box (enc_of_prop Q))]))].
Proof. reflexivity. Qed.
Lemma enc_prop_false : enc_of_prop PFalse = VObj C_Proposition [(F_node, VAlt 5 (VObj C_Falsity []))].
Proof. reflexivity. Qed.
Lemma enc_prop_ex : forall T P, enc_of_prop (PEx T P) =
  VObj C_Proposition [(F_node, VAlt 6 (VObj C_Exists [(F_binder, enc_ty T); (F_body, box (enc_of_prop P))]))].
Proof. reflexivity. Qed.

Create Rewrite HintDb trees.
#[export] Hint Rewrite enc_ty_int enc_ty_value enc_ty_indexed enc_ty_float enc_term_var enc_term_lit enc_term_call enc_term_prim
  enc_term_proj enc_term_elem enc_term_flit enc_term_fprim enc_prop_eq enc_prop_all enc_prop_imp enc_prop_and enc_prop_or
  enc_prop_false enc_prop_ex : trees.

(* The first number that is not an index. It is never computed as a numeral in
   unary. *)
Lemma index_bound_exists : {m | Z.of_nat m = (2 ^ 32)%Z}.
Proof. exists (Z.to_nat (2 ^ 32)). apply Z2Nat.id. discriminate. Qed.
Definition index_bound : nat := proj1_sig index_bound_exists.
Lemma index_bound_value : Z.of_nat index_bound = 4294967296%Z.
Proof. exact (proj2_sig index_bound_exists). Qed.

(* What the members can hold. *)
Fixpoint ty_fits (T : ty) : Prop :=
  match T with
  | TInt w _ => fits_width w
  | TValue i ts => fits_size (String.length i) /\ fits_size (List.length ts) /\ every ty_fits ts
  | TIndexed U k => fits_wide (Z.of_nat k) /\ ty_fits U
  | TFloat _ => True
  end.
Fixpoint term_fits (t : term) : Prop :=
  match t with
  | Var i => fits_index i
  | Lit w _ v => fits_width w /\ fits_wide v
  | Call d ts => fits_index d /\ fits_size (List.length ts) /\ every term_fits ts
  | Prim _ w _ ts => fits_width w /\ fits_size (List.length ts) /\ every term_fits ts
  | Proj D i u => ty_fits D /\ fits_index i /\ term_fits u
  | Elem D u x => ty_fits D /\ term_fits u /\ term_fits x
  | FLit _ b => fits_word b
  | FPrim _ T ts => ty_fits T /\ fits_size (List.length ts) /\ every term_fits ts
  end.
Fixpoint prop_fits (P : prop) : Prop :=
  match P with
  | PEq T a b => ty_fits T /\ term_fits a /\ term_fits b
  | PAll T P | PEx T P => ty_fits T /\ prop_fits P
  | PImp P Q | PAnd P Q | POr P Q => prop_fits P /\ prop_fits Q
  | PFalse => True
  end.

Lemma every_map : forall A B (f : A -> B) (P : B -> Prop) (Q : A -> Prop) l,
  Forall (fun a => P (f a) <-> Q a) l -> (every P (map f l) <-> every Q l).
Proof. intros A B f P Q l H. induction H as [|a l Ha _ IH]; cbn [map every]; tauto. Qed.
Lemma byte_sign : forall s, fits_byte (sign_number s).
Proof. intros [|]; reflexivity. Qed.
Lemma byte_fmt : forall F, fits_byte (fmt_number F).
Proof. intros [|]; reflexivity. Qed.
Lemma byte_op : forall o, fits_byte (op_number o).
Proof. intros []; reflexivity. Qed.
Lemma byte_fop : forall o, fits_byte (fop_number o).
Proof. intros []; reflexivity. Qed.
Lemma ty_fits_iff : forall T, fits_type (encode_native_type T) <-> ty_fits T.
Proof.
  induction T as [w s | i ts H | e k IH | F] using ty_ind'; cbn [encode_native_type fits_type ty_fits].
  - pose proof (byte_sign s) as B. unfold sign_number in B. tauto.
  - rewrite length_map, (every_map _ _ _ fits_type ty_fits) by exact H. tauto.
  - cbn [every List.length]. rewrite IH. assert (S : fits_size 1) by reflexivity. tauto.
  - pose proof (byte_fmt F) as B. unfold fmt_number in B. tauto.
Qed.
Lemma term_fits_iff : forall t, fits_term (native_of_term t) <-> term_fits t.
Proof.
  apply term_ind'; intros; cbn [native_of_term fits_term term_fits every];
    rewrite ?length_map, ?ty_fits_iff; try (rewrite (every_map _ _ _ fits_term term_fits) by assumption);
    repeat match goal with
    | |- context [fits_byte (sign_number ?s)] => generalize (byte_sign s); generalize (fits_byte (sign_number s)); intros
    | |- context [fits_byte (fmt_number ?F)] => generalize (byte_fmt F); generalize (fits_byte (fmt_number F)); intros
    | |- context [fits_byte (op_number ?o)] => generalize (byte_op o); generalize (fits_byte (op_number o)); intros
    | |- context [fits_byte (fop_number ?o)] => generalize (byte_fop o); generalize (fits_byte (fop_number o)); intros
    end;
    cbn [List.length]; assert (S1 : fits_size 1) by reflexivity; assert (S2 : fits_size 2) by reflexivity; tauto.
Qed.
Lemma prop_fits_iff : forall P, fits_prop (native_of_prop P) <-> prop_fits P.
Proof. induction P; cbn [native_of_prop fits_prop prop_fits]; rewrite ?ty_fits_iff, ?term_fits_iff; tauto. Qed.

(* Copies and ==. *)
Lemma ty_copies : forall T, ty_fits T -> copying (enc_ty T) = CopyOk.
Proof. intros T H. apply type_copies, ty_fits_iff, H. Qed.
Lemma tree_copies : forall t, term_fits t -> copying (enc_of_term t) = CopyOk.
Proof. intros t H. apply term_copies, term_fits_iff, H. Qed.
Lemma statement_copies : forall P, prop_fits P -> copying (enc_of_prop P) = CopyOk.
Proof. intros P H. apply prop_copies, prop_fits_iff, H. Qed.
Lemma boxed_statement_copies : forall P, prop_fits P -> copying (box (enc_of_prop P)) = CopyOk.
Proof. intros P H. apply copies_box; [reflexivity | apply statement_copies, H]. Qed.
Lemma tys_copy : forall ts, every ty_fits ts -> copying (V_types ts) = CopyOk.
Proof. intros. eapply copies_vector_all; [apply ty_copies | assumption]. Qed.
Lemma trees_copy : forall ts, every term_fits ts -> copying (V_terms ts) = CopyOk.
Proof. intros. eapply copies_vector_all; [apply tree_copies | assumption]. Qed.

Lemma native_ty_injective : forall T U, encode_native_type T = encode_native_type U -> T = U.
Proof. intros T U H. apply (f_equal type_of_native) in H. rewrite !type_of_encoded in H. congruence. Qed.
Lemma native_term_injective : forall t u, native_of_term t = native_of_term u -> t = u.
Proof. intros t u H. apply (f_equal term_of_native) in H. rewrite !term_of_encoded in H. congruence. Qed.
Lemma native_prop_injective : forall P Q, native_of_prop P = native_of_prop Q -> P = Q.
Proof. intros P Q H. apply (f_equal prop_of_native) in H. rewrite !prop_of_encoded in H. congruence. Qed.
Lemma ty_compares : forall T U, ty_fits T -> ty_fits U -> decides (same_value (enc_ty T) (enc_ty U)) (T = U).
Proof.
  intros T U HT HU. eapply decides_iff; [apply type_compares; apply ty_fits_iff; assumption|].
  split; [apply native_ty_injective | intros ->; reflexivity].
Qed.
Lemma tree_compares : forall t u, term_fits t -> term_fits u -> decides (same_value (enc_of_term t) (enc_of_term u)) (t = u).
Proof.
  intros t u HT HU. eapply decides_iff; [apply term_compares; apply term_fits_iff; assumption|].
  split; [apply native_term_injective | intros ->; reflexivity].
Qed.
Lemma statement_compares : forall P Q, prop_fits P -> prop_fits Q -> decides (same_value (enc_of_prop P) (enc_of_prop Q)) (P = Q).
Proof.
  intros P Q HP HQ. eapply decides_iff; [apply prop_compares; apply prop_fits_iff; assumption|].
  split; [apply native_prop_injective | intros ->; reflexivity].
Qed.
(* An object of any shape compared with one of a tree of the model. *)
Lemma ty_compares_any : forall T U, ty_fits T -> fits_type U -> decides (same_value (enc_ty T) (enc_type U)) (encode_native_type T = U).
Proof. intros T U HT HU. apply type_compares; [apply ty_fits_iff, HT | exact HU]. Qed.
Lemma any_type_compares : forall T U, fits_type T -> ty_fits U -> decides (same_value (enc_type T) (enc_ty U)) (T = encode_native_type U).
Proof. intros T U HT HU. apply type_compares; [exact HT | apply ty_fits_iff, HU]. Qed.
