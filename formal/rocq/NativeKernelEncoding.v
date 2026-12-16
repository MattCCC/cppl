(* The C++ objects that represent the model's types, terms, propositions,
   evidence, contexts and limits, as values of NativeCxxValue.

   These are the representations the refinement theorems speak about: each
   class is named by its source name and each member by its declaration, so a
   change of kernel/include that renames or retypes one changes the value
   here or fails to compute. *)
From Stdlib Require Import String List ZArith Bool.
From CppL Require Import Syntax Checker Certificate NativeCxxValue NativeKernelProgram.
Import ListNotations.
Local Open Scope string_scope.

Definition C_IntType := Eval vm_compute in kernel_sym "IntType".
Definition C_ValueType := Eval vm_compute in kernel_sym "ValueType".
Definition C_IndexedType := Eval vm_compute in kernel_sym "IndexedType".
Definition C_FloatType := Eval vm_compute in kernel_sym "FloatType".
Definition C_Type := Eval vm_compute in kernel_sym "Type".
Definition C_VarIndex := Eval vm_compute in kernel_sym "VarIndex".
Definition C_DefId := Eval vm_compute in kernel_sym "DefId".
Definition C_Var := Eval vm_compute in kernel_sym "Var".
Definition C_Literal := Eval vm_compute in kernel_sym "Literal".
Definition C_Call := Eval vm_compute in kernel_sym "Call".
Definition C_Prim := Eval vm_compute in kernel_sym "Prim".
Definition C_Projection := Eval vm_compute in kernel_sym "Projection".
Definition C_Element := Eval vm_compute in kernel_sym "Element".
Definition C_FloatLiteral := Eval vm_compute in kernel_sym "FloatLiteral".
Definition C_FloatPrim := Eval vm_compute in kernel_sym "FloatPrim".
Definition C_Term := Eval vm_compute in kernel_sym "Term".
Definition C_Box := Eval vm_compute in kernel_sym "Box".
Definition C_Eq := Eval vm_compute in kernel_sym "Eq".
Definition C_Forall := Eval vm_compute in kernel_sym "Forall".
Definition C_Implies := Eval vm_compute in kernel_sym "Implies".
Definition C_And := Eval vm_compute in kernel_sym "And".
Definition C_Or := Eval vm_compute in kernel_sym "Or".
Definition C_Falsity := Eval vm_compute in kernel_sym "Falsity".
Definition C_Exists := Eval vm_compute in kernel_sym "Exists".
Definition C_Proposition := Eval vm_compute in kernel_sym "Proposition".
Definition C_ProofTerm := Eval vm_compute in kernel_sym "ProofTerm".
Definition C_Definition := Eval vm_compute in kernel_sym "Definition".
Definition C_Context := Eval vm_compute in kernel_sym "Context".
Definition C_CoreLimits := Eval vm_compute in kernel_sym "CoreLimits".
Definition C_CoreError := Eval vm_compute in kernel_sym "CoreError".
Definition C_Rejection := Eval vm_compute in kernel_sym "Rejection".
Definition C_Acceptance := Eval vm_compute in kernel_sym "Acceptance".
Definition C_HypothesisIndex := Eval vm_compute in kernel_sym "HypothesisIndex".
Definition C_ArithmeticFact := Eval vm_compute in kernel_sym "ArithmeticFact".
Definition C_ArithmeticCertificate := Eval vm_compute in kernel_sym "ArithmeticCertificate".
Definition C_FarkasSum := Eval vm_compute in kernel_sym "FarkasSum".
Definition C_IntegerSplit := Eval vm_compute in kernel_sym "IntegerSplit".
Definition C_DisjunctionCases := Eval vm_compute in kernel_sym "DisjunctionCases".

Definition E_Signedness := Eval vm_compute in kernel_sym "Signedness".
Definition E_FloatFormat := Eval vm_compute in kernel_sym "FloatFormat".
Definition E_PrimOp := Eval vm_compute in kernel_sym "PrimOp".
Definition E_FloatOp := Eval vm_compute in kernel_sym "FloatOp".
Definition E_CoreErrorKind := Eval vm_compute in kernel_sym "CoreErrorKind".
Definition E_RejectionKind := Eval vm_compute in kernel_sym "RejectionKind".

Definition F_node := Eval vm_compute in kernel_sym "node".
Definition F_width := Eval vm_compute in kernel_sym "width".
Definition F_signedness := Eval vm_compute in kernel_sym "signedness".
Definition F_identity := Eval vm_compute in kernel_sym "identity".
Definition F_projections := Eval vm_compute in kernel_sym "projections".
Definition F_element := Eval vm_compute in kernel_sym "element".
Definition F_extent := Eval vm_compute in kernel_sym "extent".
Definition F_format := Eval vm_compute in kernel_sym "format".
Definition F_value := Eval vm_compute in kernel_sym "value".
Definition F_index := Eval vm_compute in kernel_sym "index".
Definition F_type := Eval vm_compute in kernel_sym "type".
Definition F_callee := Eval vm_compute in kernel_sym "callee".
Definition F_arguments := Eval vm_compute in kernel_sym "arguments".
Definition F_op := Eval vm_compute in kernel_sym "op".
Definition F_domain := Eval vm_compute in kernel_sym "domain".
Definition F_bits := Eval vm_compute in kernel_sym "bits".
Definition F_own := Eval vm_compute in kernel_sym "value_".
Definition F_lhs := Eval vm_compute in kernel_sym "lhs".
Definition F_rhs := Eval vm_compute in kernel_sym "rhs".
Definition F_binder := Eval vm_compute in kernel_sym "binder".
Definition F_body := Eval vm_compute in kernel_sym "body".
Definition F_premise := Eval vm_compute in kernel_sym "premise".
Definition F_conclusion := Eval vm_compute in kernel_sym "conclusion".
Definition F_left := Eval vm_compute in kernel_sym "left".
Definition F_right := Eval vm_compute in kernel_sym "right".
Definition F_kind := Eval vm_compute in kernel_sym "kind".
Definition F_detail := Eval vm_compute in kernel_sym "detail".
Definition F_id := Eval vm_compute in kernel_sym "id".
Definition F_name := Eval vm_compute in kernel_sym "name".
Definition F_parameters := Eval vm_compute in kernel_sym "parameters".
Definition F_result := Eval vm_compute in kernel_sym "result".
Definition F_definitions := Eval vm_compute in kernel_sym "definitions_".
Definition F_revision := Eval vm_compute in kernel_sym "revision_".
Definition F_proposition_ := Eval vm_compute in kernel_sym "proposition_".
Definition F_valid := Eval vm_compute in kernel_sym "valid_".
Definition F_max_normalization_steps := Eval vm_compute in kernel_sym "max_normalization_steps".
Definition F_max_term_depth := Eval vm_compute in kernel_sym "max_term_depth".
Definition F_max_polynomial_terms := Eval vm_compute in kernel_sym "max_polynomial_terms".
Definition F_max_monomial_degree := Eval vm_compute in kernel_sym "max_monomial_degree".
Definition F_max_arithmetic_facts := Eval vm_compute in kernel_sym "max_arithmetic_facts".
Definition F_max_certificate_nodes := Eval vm_compute in kernel_sym "max_certificate_nodes".
Definition F_quantified := Eval vm_compute in kernel_sym "quantified".
Definition F_evidence := Eval vm_compute in kernel_sym "evidence".
Definition F_argument := Eval vm_compute in kernel_sym "argument".
Definition F_implication := Eval vm_compute in kernel_sym "implication".
Definition F_lhs_type := F_type.
Definition F_motive := Eval vm_compute in kernel_sym "motive".
Definition F_equality := Eval vm_compute in kernel_sym "equality".
Definition F_condition := Eval vm_compute in kernel_sym "condition".
Definition F_when_true := Eval vm_compute in kernel_sym "when_true".
Definition F_when_false := Eval vm_compute in kernel_sym "when_false".
Definition F_true_case := Eval vm_compute in kernel_sym "true_case".
Definition F_false_case := Eval vm_compute in kernel_sym "false_case".
Definition F_facts := Eval vm_compute in kernel_sym "facts".
Definition F_certificate := Eval vm_compute in kernel_sym "certificate".
Definition F_proposition := Eval vm_compute in kernel_sym "proposition".
Definition F_conjunction := Eval vm_compute in kernel_sym "conjunction".
Definition F_disjunction := Eval vm_compute in kernel_sym "disjunction".
Definition F_left_case := Eval vm_compute in kernel_sym "left_case".
Definition F_right_case := Eval vm_compute in kernel_sym "right_case".
Definition F_base := Eval vm_compute in kernel_sym "base".
Definition F_step := Eval vm_compute in kernel_sym "step".
Definition F_witness := Eval vm_compute in kernel_sym "witness".
Definition F_existential := Eval vm_compute in kernel_sym "existential".
Definition F_consequence := Eval vm_compute in kernel_sym "consequence".
Definition F_row := Eval vm_compute in kernel_sym "row".
Definition F_types := Eval vm_compute in kernel_sym "types".
Definition F_multipliers := Eval vm_compute in kernel_sym "multipliers".
Definition F_terms := Eval vm_compute in kernel_sym "terms".
Definition F_constant := Eval vm_compute in kernel_sym "constant".
Definition F_at_most_zero := Eval vm_compute in kernel_sym "at_most_zero".
Definition F_at_least_one := Eval vm_compute in kernel_sym "at_least_one".
Definition F_first := s_first.
Definition F_second := s_second.

Definition V_u8 (z : Z) := VInt (KU 8) z.
Definition V_u32 (n : nat) := VInt (KU 32) (Z.of_nat n).
Definition V_wide (z : Z) := VInt (KI 128) z.

Definition enc_signed (s : bool) : value := VEnum E_Signedness (if s then 0 else 1).
Definition enc_int (w : nat) (s : bool) : value :=
  VObj C_IntType [(F_width, VInt (KU 16) (Z.of_nat w)); (F_signedness, enc_signed s)].
Definition enc_format (F : fmt) : value :=
  VEnum E_FloatFormat (match F with Binary32 => 0 | Binary64 => 1 end).

Fixpoint enc_ty (t : ty) : value :=
  VObj C_Type [(F_node, match t with
    | TInt w s => VAlt 0 (enc_int w s)
    | TValue i ps => VAlt 1 (VObj C_ValueType
        [(F_identity, VStr i); (F_projections, VVec (RClass C_Type) (map enc_ty ps))])
    | TIndexed e n => VAlt 2 (VObj C_IndexedType
        [(F_element, VVec (RClass C_Type) [enc_ty e]); (F_extent, V_wide (Z.of_nat n))])
    | TFloat F => VAlt 3 (VObj C_FloatType [(F_format, enc_format F)])
    end)].

Definition op_number (o : op) : Z :=
  match o with
  | AddWrap => 0 | OEq => 1 | ONe => 2 | OLt => 3 | OLe => 4 | OGt => 5 | OGe => 6 | ONot => 7 | OSelect => 8
  | SubWrap => 9 | MulWrap => 10 | AddFits => 11 | SubFits => 12 | MulFits => 13 | OQuot => 14 | ORem => 15
  | OConvert => 16
  end.
Definition fop_number (o : fop) : Z :=
  match o with
  | FAdd => 0 | FSub => 1 | FMul => 2 | FDiv => 3 | FNeg => 4 | FEq => 5 | FLt => 6 | FLe => 7 | FUnord => 8
  | IsNan => 9 | IsInf => 10 | IsFinite => 11 | Signbit => 12 | FOfInt => 13 | FTrunc => 14 | FConvert => 15
  end.
Definition enc_op (o : op) : value := VEnum E_PrimOp (op_number o).
Definition enc_fop (o : fop) : value := VEnum E_FloatOp (fop_number o).

Fixpoint enc_term (t : term) : value :=
  VObj C_Term [(F_node, match t with
    | Var i => VAlt 0 (VObj C_Var [(F_index, VObj C_VarIndex [(F_value, V_u32 i)])])
    | Lit w s v => VAlt 1 (VObj C_Literal [(F_type, enc_int w s); (F_value, V_wide v)])
    | Call d ts => VAlt 2 (VObj C_Call
        [(F_callee, VObj C_DefId [(F_value, V_u32 d)]); (F_arguments, VVec (RClass C_Term) (map enc_term ts))])
    | Prim o w s ts => VAlt 3 (VObj C_Prim
        [(F_op, enc_op o); (F_type, enc_int w s); (F_arguments, VVec (RClass C_Term) (map enc_term ts))])
    | Proj D i u => VAlt 4 (VObj C_Projection
        [(F_domain, enc_ty D); (F_index, V_u32 i); (F_arguments, VVec (RClass C_Term) [enc_term u])])
    | Elem D u i => VAlt 5 (VObj C_Element
        [(F_domain, enc_ty D); (F_arguments, VVec (RClass C_Term) [enc_term u; enc_term i])])
    | FLit F b => VAlt 6 (VObj C_FloatLiteral [(F_format, enc_format F); (F_bits, VInt (KU 64) b)])
    | FPrim o T ts => VAlt 7 (VObj C_FloatPrim
        [(F_op, enc_fop o); (F_type, enc_ty T); (F_arguments, VVec (RClass C_Term) (map enc_term ts))])
    end)].

Definition box (v : value) : value := VObj C_Box [(F_own, VUniq (Some v))].

Fixpoint enc_prop (p : prop) : value :=
  VObj C_Proposition [(F_node, match p with
    | PEq T a b => VAlt 0 (VObj C_Eq [(F_type, enc_ty T); (F_lhs, enc_term a); (F_rhs, enc_term b)])
    | PAll T q => VAlt 1 (VObj C_Forall [(F_binder, enc_ty T); (F_body, box (enc_prop q))])
    | PImp a b => VAlt 2 (VObj C_Implies [(F_premise, box (enc_prop a)); (F_conclusion, box (enc_prop b))])
    | PAnd a b => VAlt 3 (VObj C_And [(F_left, box (enc_prop a)); (F_right, box (enc_prop b))])
    | POr a b => VAlt 4 (VObj C_Or [(F_left, box (enc_prop a)); (F_right, box (enc_prop b))])
    | PFalse => VAlt 5 (VObj C_Falsity [])
    | PEx T q => VAlt 6 (VObj C_Exists [(F_binder, enc_ty T); (F_body, box (enc_prop q))])
    end)].

Definition enc_row (kind : ikind) (r : nat * Z) : value := VPair (V_u32 (fst r)) (VInt kind (snd r)).
Fixpoint enc_certificate (k : certificate) : value :=
  VObj C_ArithmeticCertificate [(F_node, match k with
    | FarkasSum ms => VAlt 0 (VObj C_FarkasSum
        [(F_multipliers, VVec (RPair (RInt (KU 32)) (RInt (KI 128))) (map (enc_row (KI 128)) ms))])
    | IntegerSplit ts c a b => VAlt 1 (VObj C_IntegerSplit
        [(F_terms, VVec (RPair (RInt (KU 32)) (RInt (KI 64))) (map (enc_row (KI 64)) ts));
         (F_constant, VInt (KI 64) c);
         (F_at_most_zero, box (enc_certificate a)); (F_at_least_one, box (enc_certificate b))])
    | DisjunctionCases i a b => VAlt 2 (VObj C_DisjunctionCases
        [(F_disjunction, V_u32 i); (F_first, box (enc_certificate a)); (F_second, box (enc_certificate b))])
    end)].

Definition alt_evid (i : nat) (class : string) (fields : list (sym * value)) : value :=
  VObj C_ProofTerm [(F_node, VAlt i (VObj (kernel_sym class) fields))].
Fixpoint enc_evid (e : evid certificate) : value :=
  match e with
  | ERefl _ => alt_evid 0 "Reflexivity" []
  | EAllI _ T a => alt_evid 1 "ForallIntroduction" [(F_binder, enc_ty T); (F_body, box (enc_evid a))]
  | EAllE _ P a t => alt_evid 2 "ForallElimination"
      [(F_quantified, box (enc_prop P)); (F_evidence, box (enc_evid a)); (F_argument, enc_term t)]
  | EHyp _ k => alt_evid 3 "Hypothesis" [(F_index, VObj C_HypothesisIndex [(F_value, V_u32 k)])]
  | EImpI _ P a => alt_evid 4 "ImplicationIntroduction" [(F_premise, box (enc_prop P)); (F_body, box (enc_evid a))]
  | EImpE _ P a b => alt_evid 5 "ImplicationElimination"
      [(F_implication, box (enc_prop P)); (F_evidence, box (enc_evid a)); (F_premise, box (enc_evid b))]
  | EEqE _ T x y C a b => alt_evid 6 "EqualityElimination"
      [(F_type, enc_ty T); (F_lhs, enc_term x); (F_rhs, enc_term y); (F_motive, box (enc_prop C));
       (F_equality, box (enc_evid a)); (F_evidence, box (enc_evid b))]
  | ECond _ T c t f M a b => alt_evid 7 "ConditionalElimination"
      [(F_type, enc_ty T); (F_condition, enc_term c); (F_when_true, enc_term t); (F_when_false, enc_term f);
       (F_motive, box (enc_prop M)); (F_true_case, box (enc_evid a)); (F_false_case, box (enc_evid b))]
  | ELin _ fs k => alt_evid 8 "LinearArithmetic"
      [(F_facts, VVec (RClass C_ArithmeticFact) (map (fun f => VObj C_ArithmeticFact
          [(F_proposition, enc_prop (fst f)); (F_evidence, box (enc_evid (snd f)))]) fs));
       (F_certificate, enc_certificate k)]
  | EAndI _ a b => alt_evid 9 "ConjunctionIntroduction" [(F_left, box (enc_evid a)); (F_right, box (enc_evid b))]
  | EAndE _ P a r => alt_evid 10 "ConjunctionElimination"
      [(F_conjunction, box (enc_prop P)); (F_evidence, box (enc_evid a)); (F_right, VInt KBool (Z.b2z r))]
  | EOrI _ a r => alt_evid 11 "DisjunctionIntroduction" [(F_evidence, box (enc_evid a)); (F_right, VInt KBool (Z.b2z r))]
  | EOrE _ P a b c => alt_evid 12 "DisjunctionElimination"
      [(F_disjunction, box (enc_prop P)); (F_evidence, box (enc_evid a)); (F_left_case, box (enc_evid b));
       (F_right_case, box (enc_evid c))]
  | EFalseE _ a => alt_evid 13 "FalsityElimination" [(F_evidence, box (enc_evid a))]
  | EInd _ T a b => alt_evid 14 "UnsignedInduction"
      [(F_binder, enc_ty T); (F_base, box (enc_evid a)); (F_step, box (enc_evid b))]
  | EExI _ T t P a => alt_evid 15 "ExistentialIntroduction"
      [(F_binder, enc_ty T); (F_witness, enc_term t); (F_body, box (enc_prop P)); (F_evidence, box (enc_evid a))]
  | EExE _ P a b => alt_evid 16 "ExistentialElimination"
      [(F_existential, box (enc_prop P)); (F_evidence, box (enc_evid a)); (F_consequence, box (enc_evid b))]
  | EFloat _ k ts => alt_evid 17 "FloatFact" [(F_row, V_u32 k); (F_types, VVec (RClass C_Type) (map enc_ty ts))]
  | EInt _ k ts => alt_evid 18 "IntFact" [(F_row, V_u32 k); (F_types, VVec (RClass C_Type) (map enc_ty ts))]
  end.

(* A definition of the context: identity, name, parameters, result, body. *)
Record definition := Def {
  def_id : nat; def_name : string; def_parameters : list ty; def_result : ty; def_body : term }.
Definition enc_definition (d : definition) : value :=
  VObj C_Definition
    [(F_id, VObj C_DefId [(F_value, V_u32 (def_id d))]); (F_name, VStr (def_name d));
     (F_parameters, VVec (RClass C_Type) (map enc_ty (def_parameters d)));
     (F_result, enc_ty (def_result d)); (F_body, enc_term (def_body d))].
Definition enc_context (ds : list definition) (revision : option nat) : value :=
  VObj C_Context
    [(F_definitions, VVec (RClass C_Definition) (map enc_definition ds)); (F_revision, VShared revision)].

Record core_limits := Limits {
  max_normalization_steps : Z; max_term_depth : nat; max_polynomial_terms : nat;
  max_monomial_degree : nat; max_arithmetic_facts : nat; max_certificate_nodes : nat }.
Definition enc_limits (L : core_limits) : value :=
  VObj C_CoreLimits
    [(F_max_normalization_steps, VInt (KU 64) (max_normalization_steps L));
     (F_max_term_depth, V_u32 (max_term_depth L)); (F_max_polynomial_terms, V_u32 (max_polynomial_terms L));
     (F_max_monomial_degree, V_u32 (max_monomial_degree L)); (F_max_arithmetic_facts, V_u32 (max_arithmetic_facts L));
     (F_max_certificate_nodes, V_u32 (max_certificate_nodes L))].
