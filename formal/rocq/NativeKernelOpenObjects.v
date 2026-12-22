(* Every object a caller can hand to `check`, the incomplete ones included.

   NativeKernelEncoding gives the objects of trees: every variant holds one of
   its alternatives and every Box an object. Two more states are objects of
   the same classes. A std::variant whose assignment threw is left without a
   value ([variant.status]), and a Box that was moved from holds nothing:
   Box's move members are defaulted (box.hpp, lines 32 and 33), they move the
   only member, and a std::unique_ptr that was moved from is null
   ([unique.ptr.single.ctor]). The empty Box is therefore every value a Box is
   left with by a move, and NativeKernelBoxes.empty_box is it. Neither state
   is the object of a tree, so the registered statements say nothing of a call
   that is given one (the `empty-box` row of residual_trust.tsv, which does
   not name the variant).

   `any_term`, `any_prop`, `any_certificate` and `any_evid` are the trees with
   those two gaps: a constructor more for the variant without a value, and an
   option where a Box stands. A type has no Box, and the tree of
   NativeTypeAdmission has the node that is none of the four alternatives
   already (`RawInvalid`), so `any_type` is that tree. `enc_any_*` is the
   object of such a tree, `any_of_*` the tree of a native one.

   The variant without a value is `VValueless`: an alternative that holds no
   object of a class. std::holds_alternative answers false of it and
   std::get_if a null pointer, as the standard has it, for every alternative
   of the kernel's variants, which are classes. The machine's `visit` and
   `index` are not faithful on it: the standard has the first throw and the
   second return variant_npos. The value is therefore fit for a text that
   asks only those two questions before anything else, which is what the
   walks of RFC 0069 do, and for no statement about the pinned text on such
   an object.

   `walk_*` are the five walks of the candidate (NativeKernelGuardText,
   `check_guard`), alternative for alternative and conjunct for conjunct.
   `filled_*` is the tree that is left when every gap is closed with the
   smallest tree. The theorems: an object a walk passes is the registered
   object of its filled tree (`walked_*`), hence one of the objects the
   registered statements speak of (`walk_*_whole`).

   Not here: that the lambdas of the guarded text compute `walk_*` and leave
   the store as it was. That is a run of the guarded program and is open; see
   NativeKernelOpenCoverage. Nothing in this module has been compiled. *)
From Stdlib Require Import String List ZArith Bool.
From CppL Require Import Syntax Certificate NativeTypeAdmission NativeKernelObjects NativeCxxValue NativeCxxMachine
  NativeCxxSemantics NativeKernelProgram NativeKernelEncoding NativeKernelBoxes.
Import ListNotations.
Local Open Scope string_scope.

(* ------------------------------------------------------------------------ *)
(* The two gaps.                                                             *)

Definition VValueless : value := VAlt 0 VUnit.
Definition valueless_by_exception (v : value) : bool :=
  match v with VAlt _ VUnit => true | _ => false end.

Lemma valueless_is : valueless_by_exception VValueless = true.
Proof. reflexivity. Qed.
(* It holds no alternative that is a class. *)
Lemma valueless_holds_no_class : forall c, has_type (RClass c) VUnit = false.
Proof. intros c. reflexivity. Qed.
(* No object of a tree is one. *)
Lemma type_has_value : forall T, valueless_by_exception (enc_type_node T) = false.
Proof. intros []; reflexivity. Qed.
Lemma term_has_value : forall t, valueless_by_exception (enc_term_node t) = false.
Proof. intros []; reflexivity. Qed.
Lemma prop_has_value : forall P, valueless_by_exception (enc_prop_node P) = false.
Proof. intros []; reflexivity. Qed.
Lemma certificate_has_value : forall k, valueless_by_exception (enc_certificate_node k) = false.
Proof. intros []; reflexivity. Qed.
Lemma evid_has_value : forall e, valueless_by_exception (enc_evid_node e) = false.
Proof. intros []; reflexivity. Qed.

(* A Box is its pointer. *)
Definition enc_box (o : option value) : value := VObj C_Box [(F_own, VUniq o)].
Lemma box_full : forall v, enc_box (Some v) = box v.
Proof. intros v. reflexivity. Qed.
Lemma box_empty : enc_box None = empty_box.
Proof. reflexivity. Qed.
(* Whatever a Box held, moving its member leaves the empty Box. *)
Lemma box_moved_from : forall o, VObj C_Box [(F_own, moved_from (VUniq o))] = empty_box.
Proof. intros o. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* The trees.                                                                *)

Abbreviation any_type := raw_type (only parsing).

Inductive any_term : Type :=
| AnyVar (i : nat)
| AnyLit (w s : nat) (v : Z)
| AnyCall (d : nat) (ts : list any_term)
| AnyPrim (o w s : nat) (ts : list any_term)
| AnyProj (D : any_type) (i : nat) (ts : list any_term)
| AnyElem (D : any_type) (ts : list any_term)
| AnyFLit (F : nat) (b : Z)
| AnyFPrim (o : nat) (T : any_type) (ts : list any_term)
| NoTerm.

Inductive any_prop : Type :=
| AnyEq (T : any_type) (a b : any_term)
| AnyAll (T : any_type) (P : option any_prop)
| AnyImp (P Q : option any_prop)
| AnyAnd (P Q : option any_prop)
| AnyOr (P Q : option any_prop)
| AnyFalse
| AnyEx (T : any_type) (P : option any_prop)
| NoProp.

Inductive any_certificate : Type :=
| AnyFarkas (ms : list (nat * Z))
| AnySplit (ts : list (nat * Z)) (c : Z) (a b : option any_certificate)
| AnyCases (i : nat) (a b : option any_certificate)
| NoCertificate.

Inductive any_evid : Type :=
| AnyRefl
| AnyAllI (T : any_type) (e : option any_evid)
| AnyAllE (P : option any_prop) (e : option any_evid) (t : any_term)
| AnyHyp (k : nat)
| AnyImpI (P : option any_prop) (e : option any_evid)
| AnyImpE (P : option any_prop) (e1 e2 : option any_evid)
| AnyEqE (T : any_type) (a b : any_term) (C : option any_prop) (e1 e2 : option any_evid)
| AnyCond (T : any_type) (c t f : any_term) (M : option any_prop) (e1 e2 : option any_evid)
| AnyLin (fs : list (any_prop * option any_evid)) (k : any_certificate)
| AnyAndI (e1 e2 : option any_evid)
| AnyAndE (P : option any_prop) (e : option any_evid) (right : bool)
| AnyOrI (e : option any_evid) (right : bool)
| AnyOrE (P : option any_prop) (e e1 e2 : option any_evid)
| AnyFalseE (e : option any_evid)
| AnyInd (T : any_type) (e1 e2 : option any_evid)
| AnyExI (T : any_type) (t : any_term) (P : option any_prop) (e : option any_evid)
| AnyExE (P : option any_prop) (e1 e2 : option any_evid)
| AnyFloat (k : nat) (ts : list any_type)
| AnyInt (k : nat) (ts : list any_type)
| NoEvid.

(* Induction that reaches into the argument lists and the Boxes. *)
Definition in_box {A : Type} (Q : A -> Prop) (o : option A) : Prop :=
  match o with Some a => Q a | None => True end.

Section AnyTermInd.
  Variable P : any_term -> Prop.
  Hypothesis HVar : forall i, P (AnyVar i).
  Hypothesis HLit : forall w s v, P (AnyLit w s v).
  Hypothesis HCall : forall d ts, Forall P ts -> P (AnyCall d ts).
  Hypothesis HPrim : forall o w s ts, Forall P ts -> P (AnyPrim o w s ts).
  Hypothesis HProj : forall D i ts, Forall P ts -> P (AnyProj D i ts).
  Hypothesis HElem : forall D ts, Forall P ts -> P (AnyElem D ts).
  Hypothesis HFLit : forall F b, P (AnyFLit F b).
  Hypothesis HFPrim : forall o T ts, Forall P ts -> P (AnyFPrim o T ts).
  Hypothesis HGap : P NoTerm.
  Fixpoint any_term_ind' (t : any_term) : P t :=
    let fix go (l : list any_term) : Forall P l :=
      match l with [] => @Forall_nil _ P | x :: xs => @Forall_cons _ P x xs (any_term_ind' x) (go xs) end in
    match t with
    | AnyVar i => HVar i | AnyLit w s v => HLit w s v | AnyCall d ts => HCall d ts (go ts)
    | AnyPrim o w s ts => HPrim o w s ts (go ts) | AnyProj D i ts => HProj D i ts (go ts)
    | AnyElem D ts => HElem D ts (go ts) | AnyFLit F b => HFLit F b | AnyFPrim o T ts => HFPrim o T ts (go ts)
    | NoTerm => HGap
    end.
End AnyTermInd.

Section AnyPropInd.
  Variable Q : any_prop -> Prop.
  Hypothesis HEq : forall T a b, Q (AnyEq T a b).
  Hypothesis HAll : forall T B, in_box Q B -> Q (AnyAll T B).
  Hypothesis HImp : forall A B, in_box Q A -> in_box Q B -> Q (AnyImp A B).
  Hypothesis HAnd : forall A B, in_box Q A -> in_box Q B -> Q (AnyAnd A B).
  Hypothesis HOr : forall A B, in_box Q A -> in_box Q B -> Q (AnyOr A B).
  Hypothesis HFalse : Q AnyFalse.
  Hypothesis HEx : forall T B, in_box Q B -> Q (AnyEx T B).
  Hypothesis HGap : Q NoProp.
  Fixpoint any_prop_ind' (P : any_prop) : Q P :=
    let held (o : option any_prop) : in_box Q o :=
      match o as o' return in_box Q o' with Some B => any_prop_ind' B | None => I end in
    match P with
    | AnyEq T a b => HEq T a b
    | AnyAll T B => HAll T B (held B)
    | AnyImp A B => HImp A B (held A) (held B)
    | AnyAnd A B => HAnd A B (held A) (held B)
    | AnyOr A B => HOr A B (held A) (held B)
    | AnyFalse => HFalse
    | AnyEx T B => HEx T B (held B)
    | NoProp => HGap
    end.
End AnyPropInd.

Section AnyCertificateInd.
  Variable Q : any_certificate -> Prop.
  Hypothesis HFarkas : forall ms, Q (AnyFarkas ms).
  Hypothesis HSplit : forall ts c a b, in_box Q a -> in_box Q b -> Q (AnySplit ts c a b).
  Hypothesis HCases : forall i a b, in_box Q a -> in_box Q b -> Q (AnyCases i a b).
  Hypothesis HGap : Q NoCertificate.
  Fixpoint any_certificate_ind' (k : any_certificate) : Q k :=
    let held (o : option any_certificate) : in_box Q o :=
      match o as o' return in_box Q o' with Some a => any_certificate_ind' a | None => I end in
    match k with
    | AnyFarkas ms => HFarkas ms
    | AnySplit ts c a b => HSplit ts c a b (held a) (held b)
    | AnyCases i a b => HCases i a b (held a) (held b)
    | NoCertificate => HGap
    end.
End AnyCertificateInd.

Section AnyEvidInd.
  Variable Q : any_evid -> Prop.
  Hypothesis HRefl : Q AnyRefl.
  Hypothesis HAllI : forall T e, in_box Q e -> Q (AnyAllI T e).
  Hypothesis HAllE : forall P e t, in_box Q e -> Q (AnyAllE P e t).
  Hypothesis HHyp : forall k, Q (AnyHyp k).
  Hypothesis HImpI : forall P e, in_box Q e -> Q (AnyImpI P e).
  Hypothesis HImpE : forall P e1 e2, in_box Q e1 -> in_box Q e2 -> Q (AnyImpE P e1 e2).
  Hypothesis HEqE : forall T a b C e1 e2, in_box Q e1 -> in_box Q e2 -> Q (AnyEqE T a b C e1 e2).
  Hypothesis HCond : forall T c t f M e1 e2, in_box Q e1 -> in_box Q e2 -> Q (AnyCond T c t f M e1 e2).
  Hypothesis HLin : forall fs k, Forall (fun f => in_box Q (snd f)) fs -> Q (AnyLin fs k).
  Hypothesis HAndI : forall e1 e2, in_box Q e1 -> in_box Q e2 -> Q (AnyAndI e1 e2).
  Hypothesis HAndE : forall P e r, in_box Q e -> Q (AnyAndE P e r).
  Hypothesis HOrI : forall e r, in_box Q e -> Q (AnyOrI e r).
  Hypothesis HOrE : forall P e e1 e2, in_box Q e -> in_box Q e1 -> in_box Q e2 -> Q (AnyOrE P e e1 e2).
  Hypothesis HFalseE : forall e, in_box Q e -> Q (AnyFalseE e).
  Hypothesis HInd : forall T e1 e2, in_box Q e1 -> in_box Q e2 -> Q (AnyInd T e1 e2).
  Hypothesis HExI : forall T t P e, in_box Q e -> Q (AnyExI T t P e).
  Hypothesis HExE : forall P e1 e2, in_box Q e1 -> in_box Q e2 -> Q (AnyExE P e1 e2).
  Hypothesis HFloat : forall k ts, Q (AnyFloat k ts).
  Hypothesis HInt : forall k ts, Q (AnyInt k ts).
  Hypothesis HGap : Q NoEvid.
  Fixpoint any_evid_ind' (e : any_evid) : Q e :=
    let held (o : option any_evid) : in_box Q o :=
      match o as o' return in_box Q o' with Some a => any_evid_ind' a | None => I end in
    match e with
    | AnyRefl => HRefl
    | AnyAllI T a => HAllI T a (held a)
    | AnyAllE P a t => HAllE P a t (held a)
    | AnyHyp k => HHyp k
    | AnyImpI P a => HImpI P a (held a)
    | AnyImpE P a b => HImpE P a b (held a) (held b)
    | AnyEqE T x y C a b => HEqE T x y C a b (held a) (held b)
    | AnyCond T c t f M a b => HCond T c t f M a b (held a) (held b)
    | AnyLin fs k =>
        HLin fs k
          ((fix go (l : list (any_prop * option any_evid)) : Forall (fun f => in_box Q (snd f)) l :=
              match l with
              | [] => @Forall_nil _ (fun f => in_box Q (snd f))
              | x :: xs => @Forall_cons _ (fun f => in_box Q (snd f)) x xs (held (snd x)) (go xs)
              end) fs)
    | AnyAndI a b => HAndI a b (held a) (held b)
    | AnyAndE P a r => HAndE P a r (held a)
    | AnyOrI a r => HOrI a r (held a)
    | AnyOrE P a b c => HOrE P a b c (held a) (held b) (held c)
    | AnyFalseE a => HFalseE a (held a)
    | AnyInd T a b => HInd T a b (held a) (held b)
    | AnyExI T t P a => HExI T t P a (held a)
    | AnyExE P a b => HExE P a b (held a) (held b)
    | AnyFloat k ts => HFloat k ts
    | AnyInt k ts => HInt k ts
    | NoEvid => HGap
    end.
End AnyEvidInd.

(* ------------------------------------------------------------------------ *)
(* The tree of a native one: no gap but the type that is no alternative.     *)

Fixpoint any_of_term (t : native_term) : any_term :=
  match t with
  | NVar i => AnyVar i
  | NLit w s v => AnyLit w s v
  | NCall d ts => AnyCall d (map any_of_term ts)
  | NPrim o w s ts => AnyPrim o w s (map any_of_term ts)
  | NProj D i ts => AnyProj D i (map any_of_term ts)
  | NElem D ts => AnyElem D (map any_of_term ts)
  | NFLit F b => AnyFLit F b
  | NFPrim o T ts => AnyFPrim o T (map any_of_term ts)
  end.
Fixpoint any_of_prop (P : native_prop) : any_prop :=
  match P with
  | NEq T a b => AnyEq T (any_of_term a) (any_of_term b)
  | NAll T Q => AnyAll T (Some (any_of_prop Q))
  | NImp A B => AnyImp (Some (any_of_prop A)) (Some (any_of_prop B))
  | NAnd A B => AnyAnd (Some (any_of_prop A)) (Some (any_of_prop B))
  | NOr A B => AnyOr (Some (any_of_prop A)) (Some (any_of_prop B))
  | NFalse => AnyFalse
  | NEx T Q => AnyEx T (Some (any_of_prop Q))
  end.
Fixpoint any_of_certificate (k : certificate) : any_certificate :=
  match k with
  | FarkasSum ms => AnyFarkas ms
  | IntegerSplit ts c a b => AnySplit ts c (Some (any_of_certificate a)) (Some (any_of_certificate b))
  | DisjunctionCases i a b => AnyCases i (Some (any_of_certificate a)) (Some (any_of_certificate b))
  end.
Fixpoint any_of_evid (e : native_evid) : any_evid :=
  match e with
  | NERefl => AnyRefl
  | NEAllI T a => AnyAllI T (Some (any_of_evid a))
  | NEAllE P a t => AnyAllE (Some (any_of_prop P)) (Some (any_of_evid a)) (any_of_term t)
  | NEHyp k => AnyHyp k
  | NEImpI P a => AnyImpI (Some (any_of_prop P)) (Some (any_of_evid a))
  | NEImpE P a b => AnyImpE (Some (any_of_prop P)) (Some (any_of_evid a)) (Some (any_of_evid b))
  | NEEqE T x y C a b =>
      AnyEqE T (any_of_term x) (any_of_term y) (Some (any_of_prop C)) (Some (any_of_evid a)) (Some (any_of_evid b))
  | NECond T c t f M a b =>
      AnyCond T (any_of_term c) (any_of_term t) (any_of_term f) (Some (any_of_prop M)) (Some (any_of_evid a))
        (Some (any_of_evid b))
  | NELin fs k => AnyLin (map (fun f => (any_of_prop (fst f), Some (any_of_evid (snd f)))) fs) (any_of_certificate k)
  | NEAndI a b => AnyAndI (Some (any_of_evid a)) (Some (any_of_evid b))
  | NEAndE P a r => AnyAndE (Some (any_of_prop P)) (Some (any_of_evid a)) r
  | NEOrI a r => AnyOrI (Some (any_of_evid a)) r
  | NEOrE P a b c =>
      AnyOrE (Some (any_of_prop P)) (Some (any_of_evid a)) (Some (any_of_evid b)) (Some (any_of_evid c))
  | NEFalseE a => AnyFalseE (Some (any_of_evid a))
  | NEInd T a b => AnyInd T (Some (any_of_evid a)) (Some (any_of_evid b))
  | NEExI T t P a => AnyExI T (any_of_term t) (Some (any_of_prop P)) (Some (any_of_evid a))
  | NEExE P a b => AnyExE (Some (any_of_prop P)) (Some (any_of_evid a)) (Some (any_of_evid b))
  | NEFloat k ts => AnyFloat k ts
  | NEInt k ts => AnyInt k ts
  end.

(* ------------------------------------------------------------------------ *)
(* The objects. Each is NativeKernelEncoding's, with the two gaps.           *)

Fixpoint enc_any_type_node (T : any_type) : value :=
  match T with
  | RawInt w s => VAlt 0 (enc_int w s)
  | RawValue i ts => VAlt 1 (VObj C_ValueType
      [(F_identity, VStr i);
       (F_projections, VVec (RClass C_Type) (map (fun T => VObj C_Type [(F_node, enc_any_type_node T)]) ts))])
  | RawIndexed k ts => VAlt 2 (VObj C_IndexedType
      [(F_element, VVec (RClass C_Type) (map (fun T => VObj C_Type [(F_node, enc_any_type_node T)]) ts));
       (F_extent, V_wide k)])
  | RawFloat F => VAlt 3 (VObj C_FloatType [(F_format, VEnum E_FloatFormat (Z.of_nat F))])
  | RawInvalid => VValueless
  end.
Definition enc_any_type (T : any_type) : value := VObj C_Type [(F_node, enc_any_type_node T)].

Fixpoint enc_any_term_node (t : any_term) : value :=
  let vector ts := VVec (RClass C_Term) (map (fun t => VObj C_Term [(F_node, enc_any_term_node t)]) ts) in
  match t with
  | AnyVar i => VAlt 0 (VObj C_Var [(F_index, VObj C_VarIndex [(F_value, V_index i)])])
  | AnyLit w s v => VAlt 1 (VObj C_Literal [(F_type, enc_int w s); (F_value, V_wide v)])
  | AnyCall d ts => VAlt 2 (VObj C_Call [(F_callee, VObj C_DefId [(F_value, V_index d)]); (F_arguments, vector ts)])
  | AnyPrim o w s ts => VAlt 3 (VObj C_Prim
      [(F_op, VEnum E_PrimOp (Z.of_nat o)); (F_type, enc_int w s); (F_arguments, vector ts)])
  | AnyProj D i ts => VAlt 4 (VObj C_Projection
      [(F_domain, enc_any_type D); (F_index, V_index i); (F_arguments, vector ts)])
  | AnyElem D ts => VAlt 5 (VObj C_Element [(F_domain, enc_any_type D); (F_arguments, vector ts)])
  | AnyFLit F b => VAlt 6 (VObj C_FloatLiteral
      [(F_format, VEnum E_FloatFormat (Z.of_nat F)); (F_bits, VInt (KU 64) b)])
  | AnyFPrim o T ts => VAlt 7 (VObj C_FloatPrim
      [(F_op, VEnum E_FloatOp (Z.of_nat o)); (F_type, enc_any_type T); (F_arguments, vector ts)])
  | NoTerm => VValueless
  end.
Definition enc_any_term (t : any_term) : value := VObj C_Term [(F_node, enc_any_term_node t)].

Fixpoint enc_any_prop_node (P : any_prop) : value :=
  let boxed o :=
    match o with Some Q => box (VObj C_Proposition [(F_node, enc_any_prop_node Q)]) | None => empty_box end in
  match P with
  | AnyEq T a b => VAlt 0 (VObj C_Eq [(F_type, enc_any_type T); (F_lhs, enc_any_term a); (F_rhs, enc_any_term b)])
  | AnyAll T Q => VAlt 1 (VObj C_Forall [(F_binder, enc_any_type T); (F_body, boxed Q)])
  | AnyImp A B => VAlt 2 (VObj C_Implies [(F_premise, boxed A); (F_conclusion, boxed B)])
  | AnyAnd A B => VAlt 3 (VObj C_And [(F_left, boxed A); (F_right, boxed B)])
  | AnyOr A B => VAlt 4 (VObj C_Or [(F_left, boxed A); (F_right, boxed B)])
  | AnyFalse => VAlt 5 (VObj C_Falsity [])
  | AnyEx T Q => VAlt 6 (VObj C_Exists [(F_binder, enc_any_type T); (F_body, boxed Q)])
  | NoProp => VValueless
  end.
Definition enc_any_prop (P : any_prop) : value := VObj C_Proposition [(F_node, enc_any_prop_node P)].

Fixpoint enc_any_certificate_node (k : any_certificate) : value :=
  let boxed o :=
    match o with
    | Some held => box (VObj C_ArithmeticCertificate [(F_node, enc_any_certificate_node held)])
    | None => empty_box
    end in
  match k with
  | AnyFarkas ms => VAlt 0 (VObj C_FarkasSum
      [(F_multipliers, VVec (RPair (RInt (KU 32)) (RInt (KI 128))) (map (enc_row (KI 128)) ms))])
  | AnySplit ts c a b => VAlt 1 (VObj C_IntegerSplit
      [(F_terms, VVec (RPair (RInt (KU 32)) (RInt (KI 64))) (map (enc_row (KI 64)) ts)); (F_constant, VInt (KI 64) c);
       (F_at_most_zero, boxed a); (F_at_least_one, boxed b)])
  | AnyCases i a b => VAlt 2 (VObj C_DisjunctionCases
      [(F_disjunction, V_index i); (F_first, boxed a); (F_second, boxed b)])
  | NoCertificate => VValueless
  end.
Definition enc_any_certificate (k : any_certificate) : value :=
  VObj C_ArithmeticCertificate [(F_node, enc_any_certificate_node k)].

Fixpoint enc_any_evid_node (e : any_evid) : value :=
  let boxed o :=
    match o with Some held => box (VObj C_ProofTerm [(F_node, enc_any_evid_node held)]) | None => empty_box end in
  let stated o := match o with Some P => box (enc_any_prop P) | None => empty_box end in
  match e with
  | AnyRefl => VAlt 0 (VObj C_Reflexivity [])
  | AnyAllI T a => VAlt 1 (VObj C_ForallIntroduction [(F_binder, enc_any_type T); (F_body, boxed a)])
  | AnyAllE P a t => VAlt 2 (VObj C_ForallElimination
      [(F_quantified, stated P); (F_evidence, boxed a); (F_argument, enc_any_term t)])
  | AnyHyp k => VAlt 3 (VObj C_Hypothesis [(F_index, VObj C_HypothesisIndex [(F_value, V_index k)])])
  | AnyImpI P a => VAlt 4 (VObj C_ImplicationIntroduction [(F_premise, stated P); (F_body, boxed a)])
  | AnyImpE P a b => VAlt 5 (VObj C_ImplicationElimination
      [(F_implication, stated P); (F_evidence, boxed a); (F_premise, boxed b)])
  | AnyEqE T x y C a b => VAlt 6 (VObj C_EqualityElimination
      [(F_type, enc_any_type T); (F_lhs, enc_any_term x); (F_rhs, enc_any_term y); (F_motive, stated C);
       (F_equality, boxed a); (F_evidence, boxed b)])
  | AnyCond T c t f M a b => VAlt 7 (VObj C_ConditionalElimination
      [(F_type, enc_any_type T); (F_condition, enc_any_term c); (F_when_true, enc_any_term t);
       (F_when_false, enc_any_term f); (F_motive, stated M); (F_true_case, boxed a); (F_false_case, boxed b)])
  | AnyLin fs k => VAlt 8 (VObj C_LinearArithmetic
      [(F_facts, VVec (RClass C_ArithmeticFact) (map (fun f => VObj C_ArithmeticFact
          [(F_proposition, enc_any_prop (fst f)); (F_evidence, boxed (snd f))]) fs));
       (F_certificate, enc_any_certificate k)])
  | AnyAndI a b => VAlt 9 (VObj C_ConjunctionIntroduction [(F_left, boxed a); (F_right, boxed b)])
  | AnyAndE P a r => VAlt 10 (VObj C_ConjunctionElimination
      [(F_conjunction, stated P); (F_evidence, boxed a); (F_right, VBool r)])
  | AnyOrI a r => VAlt 11 (VObj C_DisjunctionIntroduction [(F_evidence, boxed a); (F_right, VBool r)])
  | AnyOrE P a b c => VAlt 12 (VObj C_DisjunctionElimination
      [(F_disjunction, stated P); (F_evidence, boxed a); (F_left_case, boxed b); (F_right_case, boxed c)])
  | AnyFalseE a => VAlt 13 (VObj C_FalsityElimination [(F_evidence, boxed a)])
  | AnyInd T a b => VAlt 14 (VObj C_UnsignedInduction
      [(F_binder, enc_any_type T); (F_base, boxed a); (F_step, boxed b)])
  | AnyExI T t P a => VAlt 15 (VObj C_ExistentialIntroduction
      [(F_binder, enc_any_type T); (F_witness, enc_any_term t); (F_body, stated P); (F_evidence, boxed a)])
  | AnyExE P a b => VAlt 16 (VObj C_ExistentialElimination
      [(F_existential, stated P); (F_evidence, boxed a); (F_consequence, boxed b)])
  | AnyFloat k ts =>
      VAlt 17 (VObj C_FloatFact [(F_row, V_index k); (F_types, VVec (RClass C_Type) (map enc_any_type ts))])
  | AnyInt k ts =>
      VAlt 18 (VObj C_IntFact [(F_row, V_index k); (F_types, VVec (RClass C_Type) (map enc_any_type ts))])
  | NoEvid => VValueless
  end.
Definition enc_any_evid (e : any_evid) : value := VObj C_ProofTerm [(F_node, enc_any_evid_node e)].

(* ------------------------------------------------------------------------ *)
(* The five walks of the guarded text.                                       *)

(* whole_type: an integer or a float type; an indexed type whose elements
   pass; a value type whose projections pass; nothing else. *)
Fixpoint walk_type (T : any_type) : bool :=
  match T with
  | RawInt _ _ | RawFloat _ => true
  | RawIndexed _ ts | RawValue _ ts => forallb walk_type ts
  | RawInvalid => false
  end.
(* whole_term. *)
Fixpoint walk_term (t : any_term) : bool :=
  match t with
  | AnyVar _ | AnyLit _ _ _ | AnyFLit _ _ => true
  | AnyCall _ ts | AnyPrim _ _ _ ts => forallb walk_term ts
  | AnyProj D _ ts | AnyElem D ts | AnyFPrim _ D ts => walk_type D && forallb walk_term ts
  | NoTerm => false
  end.
(* whole_proposition: `boxed` is its lambda of that name. *)
Fixpoint walk_prop (P : any_prop) : bool :=
  let boxed o := match o with Some Q => walk_prop Q | None => false end in
  match P with
  | AnyFalse => true
  | AnyEq T a b => walk_type T && walk_term a && walk_term b
  | AnyAll T Q | AnyEx T Q => walk_type T && boxed Q
  | AnyImp A B | AnyAnd A B | AnyOr A B => boxed A && boxed B
  | NoProp => false
  end.
(* whole_certificate. *)
Fixpoint walk_certificate (k : any_certificate) : bool :=
  let boxed o := match o with Some held => walk_certificate held | None => false end in
  match k with
  | AnyFarkas _ => true
  | AnySplit _ _ a b | AnyCases _ a b => boxed a && boxed b
  | NoCertificate => false
  end.
(* whole_proof: `stated` and `boxed` are its lambdas of those names. *)
Fixpoint walk_evid (e : any_evid) : bool :=
  let boxed o := match o with Some held => walk_evid held | None => false end in
  let stated o := match o with Some P => walk_prop P | None => false end in
  match e with
  | AnyRefl | AnyHyp _ => true
  | AnyAllI T a => walk_type T && boxed a
  | AnyAllE P a t => stated P && boxed a && walk_term t
  | AnyImpI P a => stated P && boxed a
  | AnyImpE P a b => stated P && boxed a && boxed b
  | AnyAndI a b => boxed a && boxed b
  | AnyAndE P a _ => stated P && boxed a
  | AnyOrI a _ => boxed a
  | AnyOrE P a b c => stated P && boxed a && boxed b && boxed c
  | AnyFalseE a => boxed a
  | AnyInd T a b => walk_type T && boxed a && boxed b
  | AnyExI T t P a => walk_type T && walk_term t && stated P && boxed a
  | AnyExE P a b => stated P && boxed a && boxed b
  | AnyEqE T x y C a b => walk_type T && walk_term x && walk_term y && stated C && boxed a && boxed b
  | AnyCond T c t f M a b =>
      walk_type T && walk_term c && walk_term t && walk_term f && stated M && boxed a && boxed b
  | AnyLin fs k => forallb (fun f => walk_prop (fst f) && boxed (snd f)) fs && walk_certificate k
  | AnyFloat _ ts | AnyInt _ ts => forallb walk_type ts
  | NoEvid => false
  end.

(* ------------------------------------------------------------------------ *)
(* The tree with every gap closed by the smallest tree.                      *)

Fixpoint filled_term (t : any_term) : native_term :=
  match t with
  | AnyVar i => NVar i
  | AnyLit w s v => NLit w s v
  | AnyCall d ts => NCall d (map filled_term ts)
  | AnyPrim o w s ts => NPrim o w s (map filled_term ts)
  | AnyProj D i ts => NProj D i (map filled_term ts)
  | AnyElem D ts => NElem D (map filled_term ts)
  | AnyFLit F b => NFLit F b
  | AnyFPrim o T ts => NFPrim o T (map filled_term ts)
  | NoTerm => NVar 0
  end.
Fixpoint filled_prop (P : any_prop) : native_prop :=
  let boxed o := match o with Some Q => filled_prop Q | None => NFalse end in
  match P with
  | AnyEq T a b => NEq T (filled_term a) (filled_term b)
  | AnyAll T Q => NAll T (boxed Q)
  | AnyImp A B => NImp (boxed A) (boxed B)
  | AnyAnd A B => NAnd (boxed A) (boxed B)
  | AnyOr A B => NOr (boxed A) (boxed B)
  | AnyFalse | NoProp => NFalse
  | AnyEx T Q => NEx T (boxed Q)
  end.
Fixpoint filled_certificate (k : any_certificate) : certificate :=
  let boxed o := match o with Some held => filled_certificate held | None => FarkasSum [] end in
  match k with
  | AnyFarkas ms => FarkasSum ms
  | AnySplit ts c a b => IntegerSplit ts c (boxed a) (boxed b)
  | AnyCases i a b => DisjunctionCases i (boxed a) (boxed b)
  | NoCertificate => FarkasSum []
  end.
Fixpoint filled_evid (e : any_evid) : native_evid :=
  let boxed o := match o with Some held => filled_evid held | None => NERefl end in
  let stated o := match o with Some P => filled_prop P | None => NFalse end in
  match e with
  | AnyRefl | NoEvid => NERefl
  | AnyAllI T a => NEAllI T (boxed a)
  | AnyAllE P a t => NEAllE (stated P) (boxed a) (filled_term t)
  | AnyHyp k => NEHyp k
  | AnyImpI P a => NEImpI (stated P) (boxed a)
  | AnyImpE P a b => NEImpE (stated P) (boxed a) (boxed b)
  | AnyEqE T x y C a b => NEEqE T (filled_term x) (filled_term y) (stated C) (boxed a) (boxed b)
  | AnyCond T c t f M a b =>
      NECond T (filled_term c) (filled_term t) (filled_term f) (stated M) (boxed a) (boxed b)
  | AnyLin fs k => NELin (map (fun f => (filled_prop (fst f), boxed (snd f))) fs) (filled_certificate k)
  | AnyAndI a b => NEAndI (boxed a) (boxed b)
  | AnyAndE P a r => NEAndE (stated P) (boxed a) r
  | AnyOrI a r => NEOrI (boxed a) r
  | AnyOrE P a b c => NEOrE (stated P) (boxed a) (boxed b) (boxed c)
  | AnyFalseE a => NEFalseE (boxed a)
  | AnyInd T a b => NEInd T (boxed a) (boxed b)
  | AnyExI T t P a => NEExI T (filled_term t) (stated P) (boxed a)
  | AnyExE P a b => NEExE (stated P) (boxed a) (boxed b)
  | AnyFloat k ts => NEFloat k ts
  | AnyInt k ts => NEInt k ts
  end.

(* A whole object: one of those the registered statements speak of. *)
Definition whole_type (T : any_type) : Prop := enc_any_type T = enc_type T.
Definition whole_term (t : any_term) : Prop := exists x, enc_any_term t = enc_term x.
Definition whole_prop (P : any_prop) : Prop := exists x, enc_any_prop P = enc_prop x.
Definition whole_certificate (k : any_certificate) : Prop := exists x, enc_any_certificate k = enc_certificate x.
Definition whole_evid (e : any_evid) : Prop := exists x, enc_any_evid e = enc_evid x.

(* ------------------------------------------------------------------------ *)
(* What a walk passes is the object of its filled tree.                      *)

Lemma map_walked : forall (A C : Type) (walk : A -> bool) (e e' : A -> C) l,
  Forall (fun a => walk a = true -> e a = e' a) l -> forallb walk l = true -> map e l = map e' l.
Proof.
  intros A C walk e e' l H. induction H as [|a l Ha Hl IH]; cbn [forallb map]; intros G; [reflexivity|].
  apply andb_true_iff in G as [Ga Gl]. rewrite (Ha Ga), (IH Gl). reflexivity.
Qed.

Lemma types_walked : forall ts,
  Forall (fun T => walk_type T = true -> enc_type_node T = enc_any_type_node T) ts -> forallb walk_type ts = true ->
  map (fun T => VObj C_Type [(F_node, enc_type_node T)]) ts
  = map (fun T => VObj C_Type [(F_node, enc_any_type_node T)]) ts.
Proof.
  intros ts H G. apply (map_walked _ _ walk_type); [|exact G].
  eapply Forall_impl; [|exact H]. intros T IH W. cbv beta. rewrite (IH W). reflexivity.
Qed.
Theorem walked_type : forall T, walk_type T = true -> enc_type_node T = enc_any_type_node T.
Proof.
  induction T as [w s | i ts H | k ts H | F |] using raw_type_ind'; cbn [walk_type]; intros G.
  - reflexivity.
  - cbn [enc_type_node enc_any_type_node]. rewrite (types_walked ts H G). reflexivity.
  - cbn [enc_type_node enc_any_type_node]. rewrite (types_walked ts H G). reflexivity.
  - reflexivity.
  - discriminate G.
Qed.
Lemma walked_type_object : forall T, walk_type T = true -> enc_type T = enc_any_type T.
Proof. intros T G. unfold enc_type, enc_any_type. rewrite (walked_type T G). reflexivity. Qed.
Lemma walked_types : forall ts, forallb walk_type ts = true -> map enc_type ts = map enc_any_type ts.
Proof.
  intros ts G. apply (map_walked _ _ walk_type); [|exact G].
  apply Forall_forall. intros T _. exact (walked_type_object T).
Qed.

Lemma terms_walked : forall ts,
  Forall (fun t => walk_term t = true -> enc_term_node (filled_term t) = enc_any_term_node t) ts ->
  forallb walk_term ts = true ->
  map (fun t => VObj C_Term [(F_node, enc_term_node t)]) (map filled_term ts)
  = map (fun t => VObj C_Term [(F_node, enc_any_term_node t)]) ts.
Proof.
  intros ts H G. rewrite map_map. apply (map_walked _ _ walk_term); [|exact G].
  eapply Forall_impl; [|exact H]. intros t IH W. cbv beta. rewrite (IH W). reflexivity.
Qed.
Theorem walked_term : forall t, walk_term t = true -> enc_term_node (filled_term t) = enc_any_term_node t.
Proof.
  induction t as [i | w s v | d ts H | o w s ts H | D i ts H | D ts H | F b | o T ts H |] using any_term_ind';
    cbn [walk_term]; intros G; cbn [filled_term enc_term_node enc_any_term_node].
  - reflexivity.
  - reflexivity.
  - rewrite (terms_walked ts H G). reflexivity.
  - rewrite (terms_walked ts H G). reflexivity.
  - apply andb_true_iff in G as [GD G]. rewrite (walked_type_object D GD), (terms_walked ts H G). reflexivity.
  - apply andb_true_iff in G as [GD G]. rewrite (walked_type_object D GD), (terms_walked ts H G). reflexivity.
  - reflexivity.
  - apply andb_true_iff in G as [GT G]. rewrite (walked_type_object T GT), (terms_walked ts H G). reflexivity.
  - discriminate G.
Qed.
Lemma walked_term_object : forall t, walk_term t = true -> enc_term (filled_term t) = enc_any_term t.
Proof. intros t G. unfold enc_term, enc_any_term. rewrite (walked_term t G). reflexivity. Qed.

Theorem walked_prop : forall P, walk_prop P = true -> enc_prop_node (filled_prop P) = enc_any_prop_node P.
Proof.
  induction P as [T a b | T B IH | A B IHA IHB | A B IHA IHB | A B IHA IHB | | T B IH |] using any_prop_ind';
    intros G.
  - cbn [walk_prop] in G. apply andb_true_iff in G as [G Gb]. apply andb_true_iff in G as [GT Ga].
    cbn [filled_prop enc_prop_node enc_any_prop_node].
    rewrite (walked_type_object T GT), (walked_term_object a Ga), (walked_term_object b Gb). reflexivity.
  - destruct B as [B|]; cbn [walk_prop] in G; apply andb_true_iff in G as [GT G]; [|discriminate G].
    cbn [filled_prop enc_prop_node enc_any_prop_node]. rewrite (walked_type_object T GT), (IH G). reflexivity.
  - destruct A as [A|], B as [B|]; cbn [walk_prop] in G; apply andb_true_iff in G as [GA GB];
      try discriminate GA; try discriminate GB.
    cbn [filled_prop enc_prop_node enc_any_prop_node]. rewrite (IHA GA), (IHB GB). reflexivity.
  - destruct A as [A|], B as [B|]; cbn [walk_prop] in G; apply andb_true_iff in G as [GA GB];
      try discriminate GA; try discriminate GB.
    cbn [filled_prop enc_prop_node enc_any_prop_node]. rewrite (IHA GA), (IHB GB). reflexivity.
  - destruct A as [A|], B as [B|]; cbn [walk_prop] in G; apply andb_true_iff in G as [GA GB];
      try discriminate GA; try discriminate GB.
    cbn [filled_prop enc_prop_node enc_any_prop_node]. rewrite (IHA GA), (IHB GB). reflexivity.
  - reflexivity.
  - destruct B as [B|]; cbn [walk_prop] in G; apply andb_true_iff in G as [GT G]; [|discriminate G].
    cbn [filled_prop enc_prop_node enc_any_prop_node]. rewrite (walked_type_object T GT), (IH G). reflexivity.
  - cbn [walk_prop] in G. discriminate G.
Qed.
Lemma walked_prop_object : forall P, walk_prop P = true -> enc_prop (filled_prop P) = enc_any_prop P.
Proof. intros P G. unfold enc_prop, enc_any_prop. rewrite (walked_prop P G). reflexivity. Qed.

Theorem walked_certificate : forall k,
  walk_certificate k = true -> enc_certificate_node (filled_certificate k) = enc_any_certificate_node k.
Proof.
  induction k as [ms | ts c a b IHa IHb | i a b IHa IHb |] using any_certificate_ind'; intros G.
  - reflexivity.
  - destruct a as [a|], b as [b|]; cbn [walk_certificate] in G; apply andb_true_iff in G as [Ga Gb];
      try discriminate Ga; try discriminate Gb.
    cbn [filled_certificate enc_certificate_node enc_any_certificate_node]. rewrite (IHa Ga), (IHb Gb). reflexivity.
  - destruct a as [a|], b as [b|]; cbn [walk_certificate] in G; apply andb_true_iff in G as [Ga Gb];
      try discriminate Ga; try discriminate Gb.
    cbn [filled_certificate enc_certificate_node enc_any_certificate_node]. rewrite (IHa Ga), (IHb Gb). reflexivity.
  - cbn [walk_certificate] in G. discriminate G.
Qed.
Lemma walked_certificate_object : forall k,
  walk_certificate k = true -> enc_certificate (filled_certificate k) = enc_any_certificate k.
Proof. intros k G. unfold enc_certificate, enc_any_certificate. rewrite (walked_certificate k G). reflexivity. Qed.

(* The facts of linear arithmetic: a proposition and a Box of evidence each. *)
Lemma facts_walked : forall fs,
  Forall (fun f => in_box (fun e => walk_evid e = true -> enc_evid_node (filled_evid e) = enc_any_evid_node e)
                     (snd f)) fs ->
  forallb (fun f => walk_prop (fst f) && match snd f with Some held => walk_evid held | None => false end) fs = true ->
  map (fun f => VObj C_ArithmeticFact
         [(F_proposition, enc_prop (fst f)); (F_evidence, box (VObj C_ProofTerm [(F_node, enc_evid_node (snd f))]))])
    (map (fun f => (filled_prop (fst f), match snd f with Some held => filled_evid held | None => NERefl end)) fs)
  = map (fun f => VObj C_ArithmeticFact
           [(F_proposition, enc_any_prop (fst f));
            (F_evidence, match snd f with
                         | Some held => box (VObj C_ProofTerm [(F_node, enc_any_evid_node held)])
                         | None => empty_box
                         end)]) fs.
Proof.
  intros fs H G. rewrite map_map.
  apply (map_walked _ _
           (fun f => walk_prop (fst f) && match snd f with Some held => walk_evid held | None => false end));
    [|exact G].
  eapply Forall_impl; [|exact H].
  intros [P [a|]] IH W; cbn [fst snd] in W; apply andb_true_iff in W as [WP Wa]; [|discriminate Wa].
  cbn [fst snd]. rewrite (walked_prop_object P WP), (IH Wa). reflexivity.
Qed.

Local Ltac walk_in G := cbn [walk_evid] in G.
Local Ltac evid_nodes := cbn [filled_evid enc_evid_node enc_any_evid_node].

Theorem walked_evid : forall e, walk_evid e = true -> enc_evid_node (filled_evid e) = enc_any_evid_node e.
Proof.
  induction e as [ | T a IHa | P a t IHa | k | P a IHa | P a b IHa IHb | T x y C a b IHa IHb
                 | T c t f M a b IHa IHb | fs k IH | a b IHa IHb | P a r IHa | a r IHa | P a b c IHa IHb IHc
                 | a IHa | T a b IHa IHb | T t P a IHa | P a b IHa IHb | k ts | k ts | ] using any_evid_ind';
    intros G.
  - reflexivity.
  - destruct a as [a|]; walk_in G; apply andb_true_iff in G as [GT Ga]; [|discriminate Ga].
    evid_nodes. rewrite (walked_type_object T GT), (IHa Ga). reflexivity.
  - destruct P as [P|], a as [a|]; walk_in G; apply andb_true_iff in G as [G Gt];
      apply andb_true_iff in G as [GP Ga]; try discriminate GP; try discriminate Ga.
    evid_nodes. rewrite (walked_prop_object P GP), (IHa Ga), (walked_term_object t Gt). reflexivity.
  - reflexivity.
  - destruct P as [P|], a as [a|]; walk_in G; apply andb_true_iff in G as [GP Ga];
      try discriminate GP; try discriminate Ga.
    evid_nodes. rewrite (walked_prop_object P GP), (IHa Ga). reflexivity.
  - destruct P as [P|], a as [a|], b as [b|]; walk_in G; apply andb_true_iff in G as [G Gb];
      apply andb_true_iff in G as [GP Ga]; try discriminate GP; try discriminate Ga; try discriminate Gb.
    evid_nodes. rewrite (walked_prop_object P GP), (IHa Ga), (IHb Gb). reflexivity.
  - destruct C as [C|], a as [a|], b as [b|]; walk_in G; apply andb_true_iff in G as [G Gb];
      apply andb_true_iff in G as [G Ga]; apply andb_true_iff in G as [G GC]; apply andb_true_iff in G as [G Gy];
      apply andb_true_iff in G as [GT Gx]; try discriminate GC; try discriminate Ga; try discriminate Gb.
    evid_nodes. rewrite (walked_type_object T GT), (walked_term_object x Gx), (walked_term_object y Gy),
      (walked_prop_object C GC), (IHa Ga), (IHb Gb). reflexivity.
  - destruct M as [M|], a as [a|], b as [b|]; walk_in G; apply andb_true_iff in G as [G Gb];
      apply andb_true_iff in G as [G Ga]; apply andb_true_iff in G as [G GM]; apply andb_true_iff in G as [G Gf];
      apply andb_true_iff in G as [G Gt]; apply andb_true_iff in G as [GT Gc];
      try discriminate GM; try discriminate Ga; try discriminate Gb.
    evid_nodes. rewrite (walked_type_object T GT), (walked_term_object c Gc), (walked_term_object t Gt),
      (walked_term_object f Gf), (walked_prop_object M GM), (IHa Ga), (IHb Gb). reflexivity.
  - walk_in G. apply andb_true_iff in G as [Gfs Gk].
    evid_nodes. rewrite (facts_walked fs IH Gfs), (walked_certificate_object k Gk). reflexivity.
  - destruct a as [a|], b as [b|]; walk_in G; apply andb_true_iff in G as [Ga Gb];
      try discriminate Ga; try discriminate Gb.
    evid_nodes. rewrite (IHa Ga), (IHb Gb). reflexivity.
  - destruct P as [P|], a as [a|]; walk_in G; apply andb_true_iff in G as [GP Ga];
      try discriminate GP; try discriminate Ga.
    evid_nodes. rewrite (walked_prop_object P GP), (IHa Ga). reflexivity.
  - destruct a as [a|]; walk_in G; [|discriminate G].
    evid_nodes. rewrite (IHa G). reflexivity.
  - destruct P as [P|], a as [a|], b as [b|], c as [c|]; walk_in G; apply andb_true_iff in G as [G Gc];
      apply andb_true_iff in G as [G Gb]; apply andb_true_iff in G as [GP Ga];
      try discriminate GP; try discriminate Ga; try discriminate Gb; try discriminate Gc.
    evid_nodes. rewrite (walked_prop_object P GP), (IHa Ga), (IHb Gb), (IHc Gc). reflexivity.
  - destruct a as [a|]; walk_in G; [|discriminate G].
    evid_nodes. rewrite (IHa G). reflexivity.
  - destruct a as [a|], b as [b|]; walk_in G; apply andb_true_iff in G as [G Gb];
      apply andb_true_iff in G as [GT Ga]; try discriminate Ga; try discriminate Gb.
    evid_nodes. rewrite (walked_type_object T GT), (IHa Ga), (IHb Gb). reflexivity.
  - destruct P as [P|], a as [a|]; walk_in G; apply andb_true_iff in G as [G Ga];
      apply andb_true_iff in G as [G GP]; apply andb_true_iff in G as [GT Gt];
      try discriminate GP; try discriminate Ga.
    evid_nodes. rewrite (walked_type_object T GT), (walked_term_object t Gt), (walked_prop_object P GP), (IHa Ga).
    reflexivity.
  - destruct P as [P|], a as [a|], b as [b|]; walk_in G; apply andb_true_iff in G as [G Gb];
      apply andb_true_iff in G as [GP Ga]; try discriminate GP; try discriminate Ga; try discriminate Gb.
    evid_nodes. rewrite (walked_prop_object P GP), (IHa Ga), (IHb Gb). reflexivity.
  - walk_in G. evid_nodes. rewrite (walked_types ts G). reflexivity.
  - walk_in G. evid_nodes. rewrite (walked_types ts G). reflexivity.
  - walk_in G. discriminate G.
Qed.
Lemma walked_evid_object : forall e, walk_evid e = true -> enc_evid (filled_evid e) = enc_any_evid e.
Proof. intros e G. unfold enc_evid, enc_any_evid. rewrite (walked_evid e G). reflexivity. Qed.

(* A successful walk implies a whole object. *)
Theorem walk_type_whole : forall T, walk_type T = true -> whole_type T.
Proof. intros T G. unfold whole_type. symmetry. exact (walked_type_object T G). Qed.
Theorem walk_term_whole : forall t, walk_term t = true -> whole_term t.
Proof. intros t G. unfold whole_term. exists (filled_term t). symmetry. exact (walked_term_object t G). Qed.
Theorem walk_prop_whole : forall P, walk_prop P = true -> whole_prop P.
Proof. intros P G. unfold whole_prop. exists (filled_prop P). symmetry. exact (walked_prop_object P G). Qed.
Theorem walk_certificate_whole : forall k, walk_certificate k = true -> whole_certificate k.
Proof.
  intros k G. unfold whole_certificate. exists (filled_certificate k). symmetry.
  exact (walked_certificate_object k G).
Qed.
Theorem walk_evid_whole : forall e, walk_evid e = true -> whole_evid e.
Proof. intros e G. unfold whole_evid. exists (filled_evid e). symmetry. exact (walked_evid_object e G). Qed.
