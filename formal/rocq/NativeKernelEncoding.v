(* The C++ objects that represent the model's types, terms, propositions,
   evidence, contexts and limits, as values of NativeCxxValue.

   These are the representations the refinement theorems speak about: each
   class is named by its source name and each member by its declaration, so a
   change of kernel/include that renames one makes this file fail. *)
From Stdlib Require Import String List ZArith Bool.
From CppL Require Import Syntax Certificate NativeTypeAdmission NativeKernelObjects NativeCxxValue NativeCxxMachine
  NativeCxxSemantics NativeKernelProgram.
Import ListNotations.
Local Open Scope string_scope.

(* The number of a name, as a numeral in the term that mentions it. *)
Ltac kernel_symbol s :=
  let r := eval vm_compute in (look (nm_syms kernel_names) s) in
  match r with Some ?i => exact i end.

Abbreviation C_IntType := ltac:(kernel_symbol "IntType") (only parsing).
Abbreviation C_ValueType := ltac:(kernel_symbol "ValueType") (only parsing).
Abbreviation C_IndexedType := ltac:(kernel_symbol "IndexedType") (only parsing).
Abbreviation C_FloatType := ltac:(kernel_symbol "FloatType") (only parsing).
Abbreviation C_Type := ltac:(kernel_symbol "Type") (only parsing).
Abbreviation C_VarIndex := ltac:(kernel_symbol "VarIndex") (only parsing).
Abbreviation C_DefId := ltac:(kernel_symbol "DefId") (only parsing).
Abbreviation C_Var := ltac:(kernel_symbol "Var") (only parsing).
Abbreviation C_Literal := ltac:(kernel_symbol "Literal") (only parsing).
Abbreviation C_Call := ltac:(kernel_symbol "Call") (only parsing).
Abbreviation C_Prim := ltac:(kernel_symbol "Prim") (only parsing).
Abbreviation C_Projection := ltac:(kernel_symbol "Projection") (only parsing).
Abbreviation C_Element := ltac:(kernel_symbol "Element") (only parsing).
Abbreviation C_FloatLiteral := ltac:(kernel_symbol "FloatLiteral") (only parsing).
Abbreviation C_FloatPrim := ltac:(kernel_symbol "FloatPrim") (only parsing).
Abbreviation C_Term := ltac:(kernel_symbol "Term") (only parsing).
Abbreviation C_Box := ltac:(kernel_symbol "Box") (only parsing).
Abbreviation C_Eq := ltac:(kernel_symbol "Eq") (only parsing).
Abbreviation C_Forall := ltac:(kernel_symbol "Forall") (only parsing).
Abbreviation C_Implies := ltac:(kernel_symbol "Implies") (only parsing).
Abbreviation C_And := ltac:(kernel_symbol "And") (only parsing).
Abbreviation C_Or := ltac:(kernel_symbol "Or") (only parsing).
Abbreviation C_Falsity := ltac:(kernel_symbol "Falsity") (only parsing).
Abbreviation C_Exists := ltac:(kernel_symbol "Exists") (only parsing).
Abbreviation C_Proposition := ltac:(kernel_symbol "Proposition") (only parsing).
Abbreviation C_ProofTerm := ltac:(kernel_symbol "ProofTerm") (only parsing).
Abbreviation C_Definition := ltac:(kernel_symbol "Definition") (only parsing).
Abbreviation C_Context := ltac:(kernel_symbol "Context") (only parsing).
Abbreviation C_CoreLimits := ltac:(kernel_symbol "CoreLimits") (only parsing).
Abbreviation C_CoreError := ltac:(kernel_symbol "CoreError") (only parsing).
Abbreviation C_Rejection := ltac:(kernel_symbol "Rejection") (only parsing).
Abbreviation C_Acceptance := ltac:(kernel_symbol "Acceptance") (only parsing).
Abbreviation C_HypothesisIndex := ltac:(kernel_symbol "HypothesisIndex") (only parsing).
Abbreviation C_ArithmeticFact := ltac:(kernel_symbol "ArithmeticFact") (only parsing).
Abbreviation C_ArithmeticCertificate := ltac:(kernel_symbol "ArithmeticCertificate") (only parsing).
Abbreviation C_FarkasSum := ltac:(kernel_symbol "FarkasSum") (only parsing).
Abbreviation C_IntegerSplit := ltac:(kernel_symbol "IntegerSplit") (only parsing).
Abbreviation C_DisjunctionCases := ltac:(kernel_symbol "DisjunctionCases") (only parsing).
Abbreviation C_Reflexivity := ltac:(kernel_symbol "Reflexivity") (only parsing).
Abbreviation C_ForallIntroduction := ltac:(kernel_symbol "ForallIntroduction") (only parsing).
Abbreviation C_ForallElimination := ltac:(kernel_symbol "ForallElimination") (only parsing).
Abbreviation C_Hypothesis := ltac:(kernel_symbol "Hypothesis") (only parsing).
Abbreviation C_ImplicationIntroduction := ltac:(kernel_symbol "ImplicationIntroduction") (only parsing).
Abbreviation C_ImplicationElimination := ltac:(kernel_symbol "ImplicationElimination") (only parsing).
Abbreviation C_EqualityElimination := ltac:(kernel_symbol "EqualityElimination") (only parsing).
Abbreviation C_ConditionalElimination := ltac:(kernel_symbol "ConditionalElimination") (only parsing).
Abbreviation C_LinearArithmetic := ltac:(kernel_symbol "LinearArithmetic") (only parsing).
Abbreviation C_ConjunctionIntroduction := ltac:(kernel_symbol "ConjunctionIntroduction") (only parsing).
Abbreviation C_ConjunctionElimination := ltac:(kernel_symbol "ConjunctionElimination") (only parsing).
Abbreviation C_DisjunctionIntroduction := ltac:(kernel_symbol "DisjunctionIntroduction") (only parsing).
Abbreviation C_DisjunctionElimination := ltac:(kernel_symbol "DisjunctionElimination") (only parsing).
Abbreviation C_FalsityElimination := ltac:(kernel_symbol "FalsityElimination") (only parsing).
Abbreviation C_UnsignedInduction := ltac:(kernel_symbol "UnsignedInduction") (only parsing).
Abbreviation C_ExistentialIntroduction := ltac:(kernel_symbol "ExistentialIntroduction") (only parsing).
Abbreviation C_ExistentialElimination := ltac:(kernel_symbol "ExistentialElimination") (only parsing).
Abbreviation C_FloatFact := ltac:(kernel_symbol "FloatFact") (only parsing).
Abbreviation C_IntFact := ltac:(kernel_symbol "IntFact") (only parsing).

Abbreviation E_Signedness := ltac:(kernel_symbol "Signedness") (only parsing).
Abbreviation E_FloatFormat := ltac:(kernel_symbol "FloatFormat") (only parsing).
Abbreviation E_PrimOp := ltac:(kernel_symbol "PrimOp") (only parsing).
Abbreviation E_FloatOp := ltac:(kernel_symbol "FloatOp") (only parsing).
Abbreviation E_CoreErrorKind := ltac:(kernel_symbol "CoreErrorKind") (only parsing).
Abbreviation E_RejectionKind := ltac:(kernel_symbol "RejectionKind") (only parsing).

Abbreviation F_node := ltac:(kernel_symbol "node") (only parsing).
Abbreviation F_width := ltac:(kernel_symbol "width") (only parsing).
Abbreviation F_signedness := ltac:(kernel_symbol "signedness") (only parsing).
Abbreviation F_identity := ltac:(kernel_symbol "identity") (only parsing).
Abbreviation F_projections := ltac:(kernel_symbol "projections") (only parsing).
Abbreviation F_element := ltac:(kernel_symbol "element") (only parsing).
Abbreviation F_extent := ltac:(kernel_symbol "extent") (only parsing).
Abbreviation F_format := ltac:(kernel_symbol "format") (only parsing).
Abbreviation F_value := ltac:(kernel_symbol "value") (only parsing).
Abbreviation F_index := ltac:(kernel_symbol "index") (only parsing).
Abbreviation F_type := ltac:(kernel_symbol "type") (only parsing).
Abbreviation F_callee := ltac:(kernel_symbol "callee") (only parsing).
Abbreviation F_arguments := ltac:(kernel_symbol "arguments") (only parsing).
Abbreviation F_op := ltac:(kernel_symbol "op") (only parsing).
Abbreviation F_domain := ltac:(kernel_symbol "domain") (only parsing).
Abbreviation F_bits := ltac:(kernel_symbol "bits") (only parsing).
Abbreviation F_own := ltac:(kernel_symbol "value_") (only parsing).
Abbreviation F_lhs := ltac:(kernel_symbol "lhs") (only parsing).
Abbreviation F_rhs := ltac:(kernel_symbol "rhs") (only parsing).
Abbreviation F_binder := ltac:(kernel_symbol "binder") (only parsing).
Abbreviation F_body := ltac:(kernel_symbol "body") (only parsing).
Abbreviation F_premise := ltac:(kernel_symbol "premise") (only parsing).
Abbreviation F_conclusion := ltac:(kernel_symbol "conclusion") (only parsing).
Abbreviation F_left := ltac:(kernel_symbol "left") (only parsing).
Abbreviation F_right := ltac:(kernel_symbol "right") (only parsing).
Abbreviation F_kind := ltac:(kernel_symbol "kind") (only parsing).
Abbreviation F_detail := ltac:(kernel_symbol "detail") (only parsing).
Abbreviation F_id := ltac:(kernel_symbol "id") (only parsing).
Abbreviation F_name := ltac:(kernel_symbol "name") (only parsing).
Abbreviation F_parameters := ltac:(kernel_symbol "parameters") (only parsing).
Abbreviation F_result := ltac:(kernel_symbol "result") (only parsing).
Abbreviation F_definitions := ltac:(kernel_symbol "definitions_") (only parsing).
Abbreviation F_revision := ltac:(kernel_symbol "revision_") (only parsing).
Abbreviation F_proposition_ := ltac:(kernel_symbol "proposition_") (only parsing).
Abbreviation F_valid := ltac:(kernel_symbol "valid_") (only parsing).
Abbreviation F_max_normalization_steps := ltac:(kernel_symbol "max_normalization_steps") (only parsing).
Abbreviation F_max_term_depth := ltac:(kernel_symbol "max_term_depth") (only parsing).
Abbreviation F_max_polynomial_terms := ltac:(kernel_symbol "max_polynomial_terms") (only parsing).
Abbreviation F_max_monomial_degree := ltac:(kernel_symbol "max_monomial_degree") (only parsing).
Abbreviation F_max_arithmetic_facts := ltac:(kernel_symbol "max_arithmetic_facts") (only parsing).
Abbreviation F_max_certificate_nodes := ltac:(kernel_symbol "max_certificate_nodes") (only parsing).
Abbreviation F_quantified := ltac:(kernel_symbol "quantified") (only parsing).
Abbreviation F_evidence := ltac:(kernel_symbol "evidence") (only parsing).
Abbreviation F_argument := ltac:(kernel_symbol "argument") (only parsing).
Abbreviation F_implication := ltac:(kernel_symbol "implication") (only parsing).
Abbreviation F_motive := ltac:(kernel_symbol "motive") (only parsing).
Abbreviation F_equality := ltac:(kernel_symbol "equality") (only parsing).
Abbreviation F_condition := ltac:(kernel_symbol "condition") (only parsing).
Abbreviation F_when_true := ltac:(kernel_symbol "when_true") (only parsing).
Abbreviation F_when_false := ltac:(kernel_symbol "when_false") (only parsing).
Abbreviation F_true_case := ltac:(kernel_symbol "true_case") (only parsing).
Abbreviation F_false_case := ltac:(kernel_symbol "false_case") (only parsing).
Abbreviation F_facts := ltac:(kernel_symbol "facts") (only parsing).
Abbreviation F_certificate := ltac:(kernel_symbol "certificate") (only parsing).
Abbreviation F_proposition := ltac:(kernel_symbol "proposition") (only parsing).
Abbreviation F_conjunction := ltac:(kernel_symbol "conjunction") (only parsing).
Abbreviation F_disjunction := ltac:(kernel_symbol "disjunction") (only parsing).
Abbreviation F_left_case := ltac:(kernel_symbol "left_case") (only parsing).
Abbreviation F_right_case := ltac:(kernel_symbol "right_case") (only parsing).
Abbreviation F_base := ltac:(kernel_symbol "base") (only parsing).
Abbreviation F_step := ltac:(kernel_symbol "step") (only parsing).
Abbreviation F_witness := ltac:(kernel_symbol "witness") (only parsing).
Abbreviation F_existential := ltac:(kernel_symbol "existential") (only parsing).
Abbreviation F_consequence := ltac:(kernel_symbol "consequence") (only parsing).
Abbreviation F_row := ltac:(kernel_symbol "row") (only parsing).
Abbreviation F_types := ltac:(kernel_symbol "types") (only parsing).
Abbreviation F_multipliers := ltac:(kernel_symbol "multipliers") (only parsing).
Abbreviation F_terms := ltac:(kernel_symbol "terms") (only parsing).
Abbreviation F_constant := ltac:(kernel_symbol "constant") (only parsing).
Abbreviation F_at_most_zero := ltac:(kernel_symbol "at_most_zero") (only parsing).
Abbreviation F_at_least_one := ltac:(kernel_symbol "at_least_one") (only parsing).
Abbreviation F_first := s_first (only parsing).
Abbreviation F_second := s_second (only parsing).

Abbreviation V_index n := (VInt (KU 32) (Z.of_nat n)).
Abbreviation V_wide z := (VInt (KI 128) z).

Definition enc_int (w s : nat) : value :=
  VObj C_IntType [(F_width, VInt (KU 16) (Z.of_nat w)); (F_signedness, VEnum E_Signedness (Z.of_nat s))].

(* What the variant of a class holds, and the object around it. *)
Fixpoint enc_type_node (T : raw_type) : value :=
  match T with
  | RawInt w s => VAlt 0 (enc_int w s)
  | RawValue i ts => VAlt 1 (VObj C_ValueType
      [(F_identity, VStr i);
       (F_projections, VVec (RClass C_Type) (map (fun T => VObj C_Type [(F_node, enc_type_node T)]) ts))])
  | RawIndexed k ts => VAlt 2 (VObj C_IndexedType
      [(F_element, VVec (RClass C_Type) (map (fun T => VObj C_Type [(F_node, enc_type_node T)]) ts));
       (F_extent, V_wide k)])
  | RawFloat F => VAlt 3 (VObj C_FloatType [(F_format, VEnum E_FloatFormat (Z.of_nat F))])
  | RawInvalid => VMoved
  end.
Definition enc_type (T : raw_type) : value := VObj C_Type [(F_node, enc_type_node T)].

Fixpoint enc_term_node (t : native_term) : value :=
  let vector ts := VVec (RClass C_Term) (map (fun t => VObj C_Term [(F_node, enc_term_node t)]) ts) in
  match t with
  | NVar i => VAlt 0 (VObj C_Var [(F_index, VObj C_VarIndex [(F_value, V_index i)])])
  | NLit w s v => VAlt 1 (VObj C_Literal [(F_type, enc_int w s); (F_value, V_wide v)])
  | NCall d ts => VAlt 2 (VObj C_Call [(F_callee, VObj C_DefId [(F_value, V_index d)]); (F_arguments, vector ts)])
  | NPrim o w s ts => VAlt 3 (VObj C_Prim
      [(F_op, VEnum E_PrimOp (Z.of_nat o)); (F_type, enc_int w s); (F_arguments, vector ts)])
  | NProj D i ts => VAlt 4 (VObj C_Projection
      [(F_domain, enc_type D); (F_index, V_index i); (F_arguments, vector ts)])
  | NElem D ts => VAlt 5 (VObj C_Element [(F_domain, enc_type D); (F_arguments, vector ts)])
  | NFLit F b => VAlt 6 (VObj C_FloatLiteral
      [(F_format, VEnum E_FloatFormat (Z.of_nat F)); (F_bits, VInt (KU 64) b)])
  | NFPrim o T ts => VAlt 7 (VObj C_FloatPrim
      [(F_op, VEnum E_FloatOp (Z.of_nat o)); (F_type, enc_type T); (F_arguments, vector ts)])
  end.
Definition enc_term (t : native_term) : value := VObj C_Term [(F_node, enc_term_node t)].

Definition box (v : value) : value := VObj C_Box [(F_own, VUniq (Some v))].

Fixpoint enc_prop_node (P : native_prop) : value :=
  let boxed P := box (VObj C_Proposition [(F_node, enc_prop_node P)]) in
  match P with
  | NEq T a b => VAlt 0 (VObj C_Eq [(F_type, enc_type T); (F_lhs, enc_term a); (F_rhs, enc_term b)])
  | NAll T Q => VAlt 1 (VObj C_Forall [(F_binder, enc_type T); (F_body, boxed Q)])
  | NImp A B => VAlt 2 (VObj C_Implies [(F_premise, boxed A); (F_conclusion, boxed B)])
  | NAnd A B => VAlt 3 (VObj C_And [(F_left, boxed A); (F_right, boxed B)])
  | NOr A B => VAlt 4 (VObj C_Or [(F_left, boxed A); (F_right, boxed B)])
  | NFalse => VAlt 5 (VObj C_Falsity [])
  | NEx T Q => VAlt 6 (VObj C_Exists [(F_binder, enc_type T); (F_body, boxed Q)])
  end.
Definition enc_prop (P : native_prop) : value := VObj C_Proposition [(F_node, enc_prop_node P)].

Definition enc_row (kind : ikind) (r : nat * Z) : value := VPair (V_index (fst r)) (VInt kind (snd r)).
Fixpoint enc_certificate_node (k : certificate) : value :=
  let boxed k := box (VObj C_ArithmeticCertificate [(F_node, enc_certificate_node k)]) in
  match k with
  | FarkasSum ms => VAlt 0 (VObj C_FarkasSum
      [(F_multipliers, VVec (RPair (RInt (KU 32)) (RInt (KI 128))) (map (enc_row (KI 128)) ms))])
  | IntegerSplit ts c a b => VAlt 1 (VObj C_IntegerSplit
      [(F_terms, VVec (RPair (RInt (KU 32)) (RInt (KI 64))) (map (enc_row (KI 64)) ts)); (F_constant, VInt (KI 64) c);
       (F_at_most_zero, boxed a); (F_at_least_one, boxed b)])
  | DisjunctionCases i a b => VAlt 2 (VObj C_DisjunctionCases
      [(F_disjunction, V_index i); (F_first, boxed a); (F_second, boxed b)])
  end.
Definition enc_certificate (k : certificate) : value :=
  VObj C_ArithmeticCertificate [(F_node, enc_certificate_node k)].

Fixpoint enc_evid_node (e : native_evid) : value :=
  let boxed e := box (VObj C_ProofTerm [(F_node, enc_evid_node e)]) in
  match e with
  | NERefl => VAlt 0 (VObj C_Reflexivity [])
  | NEAllI T a => VAlt 1 (VObj C_ForallIntroduction [(F_binder, enc_type T); (F_body, boxed a)])
  | NEAllE P a t => VAlt 2 (VObj C_ForallElimination
      [(F_quantified, box (enc_prop P)); (F_evidence, boxed a); (F_argument, enc_term t)])
  | NEHyp k => VAlt 3 (VObj C_Hypothesis [(F_index, VObj C_HypothesisIndex [(F_value, V_index k)])])
  | NEImpI P a => VAlt 4 (VObj C_ImplicationIntroduction [(F_premise, box (enc_prop P)); (F_body, boxed a)])
  | NEImpE P a b => VAlt 5 (VObj C_ImplicationElimination
      [(F_implication, box (enc_prop P)); (F_evidence, boxed a); (F_premise, boxed b)])
  | NEEqE T x y C a b => VAlt 6 (VObj C_EqualityElimination
      [(F_type, enc_type T); (F_lhs, enc_term x); (F_rhs, enc_term y); (F_motive, box (enc_prop C));
       (F_equality, boxed a); (F_evidence, boxed b)])
  | NECond T c t f M a b => VAlt 7 (VObj C_ConditionalElimination
      [(F_type, enc_type T); (F_condition, enc_term c); (F_when_true, enc_term t); (F_when_false, enc_term f);
       (F_motive, box (enc_prop M)); (F_true_case, boxed a); (F_false_case, boxed b)])
  | NELin fs k => VAlt 8 (VObj C_LinearArithmetic
      [(F_facts, VVec (RClass C_ArithmeticFact) (map (fun f => VObj C_ArithmeticFact
          [(F_proposition, enc_prop (fst f)); (F_evidence, boxed (snd f))]) fs));
       (F_certificate, enc_certificate k)])
  | NEAndI a b => VAlt 9 (VObj C_ConjunctionIntroduction [(F_left, boxed a); (F_right, boxed b)])
  | NEAndE P a r => VAlt 10 (VObj C_ConjunctionElimination
      [(F_conjunction, box (enc_prop P)); (F_evidence, boxed a); (F_right, VBool r)])
  | NEOrI a r => VAlt 11 (VObj C_DisjunctionIntroduction [(F_evidence, boxed a); (F_right, VBool r)])
  | NEOrE P a b c => VAlt 12 (VObj C_DisjunctionElimination
      [(F_disjunction, box (enc_prop P)); (F_evidence, boxed a); (F_left_case, boxed b); (F_right_case, boxed c)])
  | NEFalseE a => VAlt 13 (VObj C_FalsityElimination [(F_evidence, boxed a)])
  | NEInd T a b => VAlt 14 (VObj C_UnsignedInduction [(F_binder, enc_type T); (F_base, boxed a); (F_step, boxed b)])
  | NEExI T t P a => VAlt 15 (VObj C_ExistentialIntroduction
      [(F_binder, enc_type T); (F_witness, enc_term t); (F_body, box (enc_prop P)); (F_evidence, boxed a)])
  | NEExE P a b => VAlt 16 (VObj C_ExistentialElimination
      [(F_existential, box (enc_prop P)); (F_evidence, boxed a); (F_consequence, boxed b)])
  | NEFloat k ts => VAlt 17 (VObj C_FloatFact [(F_row, V_index k); (F_types, VVec (RClass C_Type) (map enc_type ts))])
  | NEInt k ts => VAlt 18 (VObj C_IntFact [(F_row, V_index k); (F_types, VVec (RClass C_Type) (map enc_type ts))])
  end.
Definition enc_evid (e : native_evid) : value := VObj C_ProofTerm [(F_node, enc_evid_node e)].

(* Trees of the model. *)
Definition enc_ty (T : ty) : value := enc_type (encode_native_type T).
Definition enc_of_term (t : term) : value := enc_term (native_of_term t).
Definition enc_of_prop (P : prop) : value := enc_prop (native_of_prop P).

(* A definition of the context: identity, name, parameters, result, body. *)
Record definition := Def {
  def_id : nat; def_name : string; def_parameters : list ty; def_result : ty; def_body : term }.
Definition enc_definition (d : definition) : value :=
  VObj C_Definition
    [(F_id, VObj C_DefId [(F_value, V_index (def_id d))]); (F_name, VStr (def_name d));
     (F_parameters, VVec (RClass C_Type) (map enc_ty (def_parameters d)));
     (F_result, enc_ty (def_result d)); (F_body, enc_of_term (def_body d))].
Definition enc_context (ds : list definition) (revision : option nat) : value :=
  VObj C_Context
    [(F_definitions, VVec (RClass C_Definition) (map enc_definition ds)); (F_revision, VShared revision)].

Record core_limits := Limits {
  max_normalization_steps : Z; max_term_depth : nat; max_polynomial_terms : nat;
  max_monomial_degree : nat; max_arithmetic_facts : nat; max_certificate_nodes : nat }.
Definition enc_limits (L : core_limits) : value :=
  VObj C_CoreLimits
    [(F_max_normalization_steps, VInt (KU 64) (max_normalization_steps L));
     (F_max_term_depth, V_index (max_term_depth L)); (F_max_polynomial_terms, V_index (max_polynomial_terms L));
     (F_max_monomial_degree, V_index (max_monomial_degree L)); (F_max_arithmetic_facts, V_index (max_arithmetic_facts L));
     (F_max_certificate_nodes, V_index (max_certificate_nodes L))].
