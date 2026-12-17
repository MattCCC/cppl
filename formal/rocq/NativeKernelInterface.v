(* What the functions of one kernel source promise to the others, as
   propositions about running them from their source. A component proves its own
   promises and may take those of the components below it as hypotheses; the
   final theorem discharges all of them, so nothing here is assumed. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Typing Certificate Linear LinearCanonical Normalize FloatFacts IntFacts CheckedSubstitution
  NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Abbreviation C_LinearConstraint := ltac:(kernel_symbol "LinearConstraint") (only parsing).
Abbreviation C_ArithmeticSystem := ltac:(kernel_symbol "ArithmeticSystem") (only parsing).
Abbreviation C_ArithmeticVariable := ltac:(kernel_symbol "ArithmeticVariable") (only parsing).
Abbreviation F_variables := ltac:(kernel_symbol "variables") (only parsing).
Abbreviation F_constraints := ltac:(kernel_symbol "constraints") (only parsing).
Abbreviation F_disjunctions := ltac:(kernel_symbol "disjunctions") (only parsing).

Abbreviation substitution_function name nth := ltac:(function_number "kernel/src/substitution.cpp" name nth) (only parsing).
Abbreviation context_function name nth := ltac:(function_number "kernel/src/context.cpp" name nth) (only parsing).
Abbreviation arithmetic_function name nth := ltac:(function_number "kernel/src/arithmetic.cpp" name nth) (only parsing).
Abbreviation float_term_function name nth := ltac:(function_number "kernel/src/float_terms.cpp" name nth) (only parsing).
Abbreviation float_fact_function name nth := ltac:(function_number "kernel/src/float_facts.cpp" name nth) (only parsing).
Abbreviation int_fact_function name nth := ltac:(function_number "kernel/src/int_facts.cpp" name nth) (only parsing).
Abbreviation linear_function name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).
Abbreviation certificate_function name nth := ltac:(function_number "kernel/src/certificate.cpp" name nth) (only parsing).
Abbreviation type_function name nth := ltac:(function_number "kernel/src/types.cpp" name nth) (only parsing).
Abbreviation term_function name nth := ltac:(function_number "kernel/src/term.cpp" name nth) (only parsing).
Abbreviation proposition_function name nth := ltac:(function_number "kernel/src/proposition.cpp" name nth) (only parsing).
Abbreviation check_function name nth := ltac:(function_number "kernel/src/check.cpp" name nth) (only parsing).

(* Results: a value, or an error that claims nothing but its own shape. *)
Definition core_error (v : value) : Prop :=
  exists k s, (0 <= k < 10)%Z /\ v = VObj C_CoreError [(F_kind, VEnum E_CoreErrorKind k); (F_detail, VStr s)].
Definition expects {A} (t : rty) (enc : A -> value) (R : A -> Prop) (r : rv) : Prop :=
  (exists a, r = RVal (VExp t (RClass C_CoreError) true (enc a)) /\ R a) \/
  (exists e, r = RVal (VExp t (RClass C_CoreError) false e) /\ core_error e).
Definition some_text (r : rv) : Prop := exists s, r = RVal (VStr s).

(* Arguments. *)
Definition definition_fits (d : definition) : Prop :=
  fits_index (def_id d) /\ fits_size (String.length (def_name d)) /\ fits_size (List.length (def_parameters d)) /\
  every ty_fits (def_parameters d) /\ ty_fits (def_result d) /\ term_fits (def_body d).
Definition context_fits (ds : list definition) : Prop := fits_size (List.length ds) /\ every definition_fits ds.
Definition context_at (M : heap) (a : rv) (ds : list definition) : Prop :=
  context_fits ds /\ exists revision, gives M a (enc_context ds revision).
Definition definition_of (ds : list definition) (d : nat) : option definition :=
  find (fun x => Nat.eqb (def_id x) d) ds.
Definition signature_of (ds : list definition) (d : nat) : option (list ty * ty) :=
  option_map (fun x => (def_parameters x, def_result x)) (definition_of ds d).
Definition body_of (ds : list definition) (d : nat) : option term := option_map def_body (definition_of ds d).
Definition limits_fit (L : core_limits) : Prop :=
  fits_word (max_normalization_steps L) /\ fits_index (max_term_depth L) /\ fits_index (max_polynomial_terms L) /\
  fits_index (max_monomial_degree L) /\ fits_index (max_arithmetic_facts L) /\ fits_index (max_certificate_nodes L).
Definition limits_at (M : heap) (a : rv) (L : core_limits) : Prop := limits_fit L /\ gives M a (enc_limits L).
(* A span, or the vector it is made from: the objects it shows. *)
Definition shows (M : heap) (a : rv) (vs : list value) : Prop :=
  (exists t, gives M a (VVec t vs)) \/
  (exists p first t before after, gives M a (VSpan p first (List.length vs)) /\ List.length before = first /\
     fetch M p = Some (VVec t (before ++ vs ++ after))).
(* Binders are listed outermost first by the kernel, innermost first by the model. *)
Definition locals_at (M : heap) (a : rv) (G : list ty) : Prop :=
  fits_size (List.length G) /\ every ty_fits G /\ shows M a (map enc_ty (rev G)).

(* Functions that only describe an object. *)
Definition describes {A} (i : positive) (enc : A -> value) (R : A -> Prop) : Prop :=
  forall refuse a x M n, below n M -> gives M a (enc x) -> R x ->
    pure (kernel refuse i [a]) M n some_text only_allocation.

(* types.cpp. The text of a type is also its place in the order of terms. *)
Definition describe_type_refines : Prop := forall refuse a T M n,
  below n M -> gives M a (enc_ty T) -> ty_fits T ->
  pure (kernel refuse (type_function "describe" 3) [a]) M n (yields (VStr (type_order_key T))) only_allocation.

(* substitution.cpp. *)
Definition shift_refines : Prop := forall refuse a b c t n k M m,
  below m M -> gives M a (enc_of_term t) -> gives M b (V_index n) -> gives M c (V_index k) ->
  term_fits t -> fits_index n -> fits_index k ->
  pure (kernel refuse (substitution_function "shift" 0) [a; b; c]) M m
    (computes (checked_shift index_bound n k t) enc_of_term term_fits) (overflows (checked_shift index_bound n k t)).
Definition shift_proposition_refines : Prop := forall refuse a b c P n k M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (V_index n) -> gives M c (V_index k) ->
  prop_fits P -> fits_index n -> fits_index k ->
  pure (kernel refuse (substitution_function "shift" 1) [a; b; c]) M m
    (computes (checked_pshift index_bound n k P) enc_of_prop prop_fits) (overflows (checked_pshift index_bound n k P)).
Definition instantiate_refines : Prop := forall refuse a b c t u k M m,
  below m M -> gives M a (enc_of_term t) -> gives M b (enc_of_term u) -> gives M c (V_index k) ->
  term_fits t -> term_fits u -> fits_index k ->
  pure (kernel refuse (substitution_function "instantiate" 0) [a; b; c]) M m
    (computes (checked_inst index_bound u k t) enc_of_term term_fits) (overflows (checked_inst index_bound u k t)).
Definition instantiate_proposition_refines : Prop := forall refuse a b c P u k M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (enc_of_term u) -> gives M c (V_index k) ->
  prop_fits P -> term_fits u -> fits_index k ->
  pure (kernel refuse (substitution_function "instantiate" 1) [a; b; c]) M m
    (computes (checked_pinst index_bound u k P) enc_of_prop prop_fits) (overflows (checked_pinst index_bound u k P)).

(* context.cpp. The term given to type_of may be any object of the class; a
   good result says that it is a term of the model and that this is its type. *)
Definition type_of_refines : Prop := forall refuse a b c d ds G t L M n,
  below n M -> context_at M a ds -> locals_at M b G -> gives M c (enc_term t) -> fits_term t -> limits_at M d L ->
  pure (kernel refuse (context_function "type_of" 0) [a; b; c; d]) M n
    (expects (RClass C_Type) enc_ty (fun T => ty_fits T /\
       exists u, term_of_native t = Some u /\ type_of (signature_of ds) G u = Some T)) only_allocation.
Definition normalize_refines : Prop := forall refuse a b c ds t L M n,
  below n M -> context_at M a ds -> gives M b (enc_of_term t) -> term_fits t -> limits_at M c L ->
  pure (kernel refuse (context_function "normalize" 0) [a; b; c]) M n
    (expects (RClass C_Term) enc_of_term (fun u => term_fits u /\
       u = norm (signature_of ds) (body_of ds) (S (max_term_depth L)) t)) only_allocation.

(* arithmetic.cpp. *)
Definition compare_refines : Prop := forall refuse a b t u M n,
  below n M -> gives M a (enc_of_term t) -> gives M b (enc_of_term u) -> term_fits t -> term_fits u ->
  pure (kernel refuse (arithmetic_function "compare" 0) [a; b]) M n (yields (VOrder (tcmp t u))) only_allocation.
(* The operands are moved in, and the step counter is an object of the caller. *)
Definition normalize_primitive_refines : Prop := forall refuse a b d o w s ts L steps g p q N n,
  below n N -> gives N a (VEnum E_PrimOp (Z.of_nat (op_number o))) -> gives N b (enc_int w (sign_number s)) -> limits_at N d L ->
  fits_width w -> fits_size (List.length ts) -> every term_fits ts ->
  p <> q -> lookup p N = Some (Cell g (VVec (RClass C_Term) (map enc_of_term ts))) ->
  lookup q N = Some (Cell 0 (VInt (KU 64) steps)) -> fits_word steps ->
  let after t := exists steps' g', fits_word steps' /\ (n <= next t)%nat /\
    memory t = update q (Cell 0 (VInt (KU 64) steps')) (update p (Cell g' (VVec (RClass C_Term) [])) N) in
  wp (kernel refuse (arithmetic_function "normalize_primitive" 0) [a; b; RMove (at_cell p); d; RLoc (at_cell q)])
    (fun t r => after t /\ expects (RClass C_Term) enc_of_term (fun u => term_fits u /\ u = nprim o w s ts) r)
    (fun t e => after t /\ only_allocation e) (State N n).

(* float_terms.cpp. The type of a float primitive, for any operands that have
   the given types. *)
Definition float_literal_type_refines : Prop := forall refuse a F b M n,
  below n M -> gives M a (VObj C_FloatLiteral [(F_format, VEnum E_FloatFormat (Z.of_nat F)); (F_bits, VInt (KU 64) b)]) ->
  fits_byte F -> fits_word b ->
  pure (kernel refuse (float_term_function "float_literal_type" 0) [a]) M n
    (expects (RClass C_Type) enc_ty (fun T => ty_fits T /\
       exists u, term_of_native (NFLit F b) = Some u /\ forall sig G, type_of sig G u = Some T)) only_allocation.
Definition float_primitive_type_refines : Prop := forall refuse a b c o A Us M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat o)) -> gives M b (enc_type A) -> shows M c (map enc_ty Us) ->
  fits_byte o -> fits_type A -> fits_size (List.length Us) -> every ty_fits Us ->
  pure (kernel refuse (float_term_function "float_primitive_type" 0) [a; b; c]) M n
    (expects (RClass C_Type) enc_ty (fun T => ty_fits T /\
       exists o' A', fop_of o = Some o' /\ type_of_native A = Some A' /\
         forall sig G us, map (type_of sig G) us = map Some Us -> type_of sig G (FPrim o' A' us) = Some T)) only_allocation.
(* A by-value parameter can fail to copy before the move of the operand
   vector. The operation already occupies cell n. A temporary annotation or
   a type with no owned storage needs no storage here. *)
Definition annotation_refused (refuse : NativeCxxPlatform.platform) (n : nat) (b : rv) (T : ty) : bool :=
  match b with
  | RLoc _ => owns_storage (enc_ty T) &&
      match NativeCxxPlatform.serve refuse (S n) 0 (copy_needs (enc_ty T)) with Some _ => true | None => false end
  | _ => false
  end.

Definition normalize_float_primitive_refines : Prop := forall refuse a b o T ts g p N n,
  below n N -> gives N a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives N b (enc_ty T) ->
  ty_fits T -> fits_size (List.length ts) -> every term_fits ts ->
  lookup p N = Some (Cell g (VVec (RClass C_Term) (map enc_of_term ts))) ->
  let after t := exists g', (n <= next t)%nat /\ memory t = update p (Cell g' (VVec (RClass C_Term) [])) N in
  wp (kernel refuse (float_term_function "normalize_float_primitive" 0) [a; b; RMove (at_cell p)])
    (fun t r => after t /\ expects (RClass C_Term) enc_of_term (fun u => term_fits u /\ u = nfprim o T ts) r)
    (fun t e => (if annotation_refused refuse n b T then t = State N (S (S n)) else after t) /\
                only_allocation e) (State N n).

(* float_facts.cpp and int_facts.cpp. *)
Definition enc_optional_prop (o : option prop) : value := VOpt (RClass C_Proposition) (option_map enc_of_prop o).
Definition row_refines (i : positive) (row : nat -> list ty -> option prop) : Prop := forall refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) ->
  fits_index k -> fits_size (List.length ts) -> every ty_fits ts ->
  pure (kernel refuse i [a; b]) M n
    (fun r => exists o, r = RVal (enc_optional_prop o) /\
       match o with Some P => prop_fits P /\ row k ts = Some P | None => True end) only_allocation.
Definition float_row_refines : Prop := row_refines (float_fact_function "float_row" 0) float_row.
Definition int_row_refines : Prop := row_refines (int_fact_function "int_row" 0) int_row.

(* linear.cpp and certificate.cpp. *)
Definition enc_constraint (c : constraint) : value :=
  VObj C_LinearConstraint
    [(F_terms, VVec (RPair (RInt (KU 32)) (RInt (KI 128))) (map (enc_row (KI 128)) (terms c))); (F_constant, V_wide (constant c))].
Definition constraint_fits (c : constraint) : Prop :=
  fits_size (List.length (terms c)) /\ every (fun t => fits_index (fst t) /\ fits_wide (snd t)) (terms c) /\ fits_wide (constant c).
Definition enc_disjunction (d : constraint * constraint) : value :=
  VVec (RClass C_LinearConstraint) [enc_constraint (fst d); enc_constraint (snd d)].
Definition system_object (s : system) (v : value) : Prop :=
  exists vs, List.length vs = nvars s /\
    v = VObj C_ArithmeticSystem
      [(F_variables, VVec (RClass C_ArithmeticVariable) vs);
       (F_constraints, VVec (RClass C_LinearConstraint) (map enc_constraint (constraints s)));
       (F_disjunctions, VVec (RVec (RClass C_LinearConstraint)) (map enc_disjunction (disjunctions s)))].
Definition system_fits (s : system) : Prop :=
  (Z.of_nat (nvars s) <= 2 ^ 32)%Z /\ fits_size (List.length (constraints s)) /\ every constraint_fits (constraints s) /\
  fits_size (List.length (disjunctions s)) /\ every (fun d => constraint_fits (fst d) /\ constraint_fits (snd d)) (disjunctions s).
(* The translation has a result for every fuel of the model from some point on.
   The kernel keeps each constraint in canonical form. *)
Definition arithmetic_system_refines : Prop := forall refuse a b c d e ds Fs P L G M n,
  below n M -> context_at M a ds -> shows M b (map enc_of_prop Fs) -> gives M c (enc_of_prop P) ->
  limits_at M d L -> locals_at M e G -> fits_size (List.length Fs) -> every prop_fits Fs -> prop_fits P ->
  pure (kernel refuse (linear_function "arithmetic_system" 0) [a; b; c; d; e]) M n
    (fun r => (exists s v, r = RVal (VExp (RClass C_ArithmeticSystem) (RClass C_CoreError) true v) /\ system_object (canonical_system s) v /\
                 system_fits (canonical_system s) /\
                 exists l, forall l', (l <= l')%nat ->
                   arithmetic_system_at (signature_of ds) (body_of ds) G (S (max_term_depth L)) l' Fs P = Some s) \/
              (exists v, r = RVal (VExp (RClass C_ArithmeticSystem) (RClass C_CoreError) false v) /\ core_error v))
    (fun e => only_allocation e \/ e = SubstitutionFailure).
Definition refutes_refines : Prop := forall refuse a b c s v k L M n,
  below n M -> gives M a v -> system_object s v -> system_fits s -> gives M b (enc_certificate k) -> fits_certificate k ->
  limits_at M c L ->
  pure (kernel refuse (certificate_function "refutes" 0) [a; b; c]) M n
    (fun r => (exists w, r = RVal (VExp RUnit RStr true w) /\ check_certificate s k = true) \/
              (exists text, r = RVal (VExp RUnit RStr false (VStr text)))) only_allocation.
