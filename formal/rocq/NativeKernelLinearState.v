(* The objects of kernel/src/linear.cpp and the state of the model of Linear.v
   they stand for.

   The kernel keeps an expression as a map from variable to coefficient, the
   model as a list that may repeat a variable or hold a zero. Where the kernel
   only adds, scales and subtracts, its map holds the coefficient each variable
   has in total; where it builds a constraint it drops the zeros. So a
   constraint of the kernel is the canonical form of the model's: its
   variables in increasing order, each once, with its total coefficient when
   that is not zero. The tables of the Builder are ordered maps; the model's
   are lists searched from the front, so the kernel's table holds the first
   entry the model has for each key. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelInterface.
From CppL Require Export LinearCanonical LinearConsistency.
Import ListNotations.
Local Open Scope string_scope.

Abbreviation C_Builder := ltac:(kernel_symbol "Builder") (only parsing).
Abbreviation C_Expression := ltac:(kernel_symbol "Expression") (only parsing).
Abbreviation C_TypedTerm := ltac:(kernel_symbol "TypedTerm") (only parsing).
Abbreviation C_TypedTermOrder := ltac:(kernel_symbol "TypedTermOrder") (only parsing).
Abbreviation C_BuilderFuel := ltac:(kernel_symbol "detail::BuilderFuel") (only parsing).
Abbreviation E_VariableRole := ltac:(kernel_symbol "VariableRole") (only parsing).
Abbreviation F_context_ := ltac:(kernel_symbol "context_") (only parsing).
Abbreviation F_locals_ := ltac:(kernel_symbol "locals_") (only parsing).
Abbreviation F_limits_ := ltac:(kernel_symbol "limits_") (only parsing).
Abbreviation F_fuel_ := ltac:(kernel_symbol "fuel_") (only parsing).
Abbreviation F_system_ := ltac:(kernel_symbol "system_") (only parsing).
Abbreviation F_variables_ := ltac:(kernel_symbol "variables_") (only parsing).
Abbreviation F_values_ := ltac:(kernel_symbol "values_") (only parsing).
Abbreviation F_divisions_ := ltac:(kernel_symbol "divisions_") (only parsing).
Abbreviation F_ranges_ := ltac:(kernel_symbol "ranges_") (only parsing).
Abbreviation F_remaining_ := ltac:(kernel_symbol "remaining_") (only parsing).
Abbreviation F_role := ltac:(kernel_symbol "role") (only parsing).
Abbreviation F_term := ltac:(kernel_symbol "term") (only parsing).
Abbreviation F_lowest := ltac:(kernel_symbol "lowest") (only parsing).
Abbreviation F_highest := ltac:(kernel_symbol "highest") (only parsing).

(* ------------------------------------------------------------------------ *)
(* Coefficients.                                                            *)

(* An expression of the kernel and one of the model: the same terms in another
   order, or the same total coefficients. *)
Definition expr_same (rows : list (nat * Z)) (k : Z) (e : Linear.expr) : Prop :=
  increasing rows /\ Permutation rows (eterms e) /\ k = econst e.
Definition expr_equiv (rows : list (nat * Z)) (k : Z) (e : Linear.expr) : Prop :=
  increasing rows /\ (forall v, coeff rows v = coeff (eterms e) v) /\ k = econst e.
Definition rows_fit (rows : list (nat * Z)) : Prop := every (fun r => fits_index (fst r) /\ fits_wide (snd r)) rows.

(* ------------------------------------------------------------------------ *)
(* Objects.                                                                 *)

Definition enc_terms (rows : list (nat * Z)) : list (value * value) := map (fun r => (V_index (fst r), V_wide (snd r))) rows.
Definition enc_expression (rows : list (nat * Z)) (k : Z) : value :=
  VObj C_Expression [(F_terms, VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms rows)); (F_constant, V_wide k)].
Definition enc_typed (w : nat) (s : bool) (t : term) : value :=
  VObj C_TypedTerm [(F_type, enc_int w (sign_number s)); (F_term, enc_of_term t)].
Definition role_number (r : role) : Z := match r with RValue => 0 | RWrap => 1 end.
(* A variable, with the range hint of a wrap that the model does not keep. *)
Definition enc_avar (v : avar) (hint : Z * Z) : value :=
  VObj C_ArithmeticVariable
    [(F_role, VEnum E_VariableRole (role_number (arole v))); (F_type, enc_int (aw v) (sign_number (asg v)));
     (F_term, enc_of_term (aterm v)); (F_lowest, V_wide (fst hint)); (F_highest, V_wide (snd hint))].
Definition enc_fuel (r : nat) : value := VObj C_BuilderFuel [(F_remaining_, VInt (KU 32) (Z.of_nat r))].
Definition enc_system (vars : list value) (cons : list constraint) (disj : list (constraint * constraint)) : value :=
  VObj C_ArithmeticSystem
    [(F_variables, VVec (RClass C_ArithmeticVariable) vars);
     (F_constraints, VVec (RClass C_LinearConstraint) (map enc_constraint cons));
     (F_disjunctions, VVec (RVec (RClass C_LinearConstraint)) (map enc_disjunction disj))].

(* The tables, as the rows the kernel keeps. *)
Definition var_row (r : nat * bool * term * nat) : value * value :=
  let '(w, s, t, i) := r in (enc_typed w s t, V_index i).
Definition value_row (r : nat * bool * term * (list (nat * Z) * Z)) : value * value :=
  let '(w, s, t, e) := r in (enc_typed w s t, enc_expression (fst e) (snd e)).
Definition division_row (r : nat * bool * term) : value * value :=
  let '(w, s, t) := r in (enc_typed w s t, VBool true).
Definition range_row (r : nat * (Z * Z)) : value * value :=
  (V_index (fst r), VPair (V_wide (fst (snd r))) (V_wide (snd (snd r)))).

Definition enc_builder (context limits : place) (locals : value) (fuel : nat) (vars : list value)
    (S : Linear.state) (vt : list (nat * bool * term * nat)) (xt : list (nat * bool * term * (list (nat * Z) * Z)))
    (dt : list (nat * bool * term)) (rt : list (nat * (Z * Z))) : value :=
  VObj C_Builder
    [(F_context_, VRef context); (F_locals_, locals); (F_limits_, VRef limits); (F_fuel_, enc_fuel fuel);
     (F_system_, enc_system vars (map canonical (scons S)) (map canonical_pair (sdisj S)));
     (F_variables_, VMap (Some C_TypedTermOrder) (RClass C_TypedTerm) (RInt (KU 32)) (map var_row vt));
     (F_values_, VMap (Some C_TypedTermOrder) (RClass C_TypedTerm) (RClass C_Expression) (map value_row xt));
     (F_divisions_, VMap (Some C_TypedTermOrder) (RClass C_TypedTerm) (RInt KBool) (map division_row dt));
     (F_ranges_, VMap None (RInt (KU 32)) (RPair (RInt (KI 128)) (RInt (KI 128))) (map range_row rt))].

(* ------------------------------------------------------------------------ *)
(* The relation.                                                            *)

(* TypedTermOrder: by width, then signedness, then compare() on the term. *)
Definition key_less (w : nat) (s : bool) (t : term) (w' : nat) (s' : bool) (t' : term) : Prop :=
  (w < w')%nat \/ (w = w' /\ ((sign_number s < sign_number s')%nat \/ (s = s' /\ tcmp t t' = Lt))).

Definition key_of {A} (r : nat * bool * term * A) : nat * bool * term := fst r.
Definition keys_increasing {A} (rows : list (nat * bool * term * A)) : Prop :=
  StronglySorted (fun a b => let '(w, s, t) := key_of a in let '(w', s', t') := key_of b in key_less w s t w' s' t') rows.
Definition division_keys_increasing (rows : list (nat * bool * term)) : Prop :=
  StronglySorted (fun a b => let '(w, s, t) := a in let '(w', s', t') := b in key_less w s t w' s' t') rows.

(* Each table of the kernel holds, for every key, the model's first entry. *)
Definition var_table (vt : list (nat * bool * term * nat)) (S : Linear.state) : Prop :=
  keys_increasing vt /\
  forall w s t i, In (w, s, t, i) vt <-> find_var (svarmap S) w s t = Some i.
Definition value_table (xt : list (nat * bool * term * (list (nat * Z) * Z))) (S : Linear.state) : Prop :=
  keys_increasing xt /\
  (forall w s t rows k, In (w, s, t, (rows, k)) xt -> exists e, find_value (svalues S) w s t = Some e /\ expr_same rows k e) /\
  (forall w s t e, find_value (svalues S) w s t = Some e -> exists rows k, In (w, s, t, (rows, k)) xt).
Definition division_table (dt : list (nat * bool * term)) (S : Linear.state) : Prop :=
  division_keys_increasing dt /\ forall w s t, In (w, s, t) dt <-> mem_div (sdivs S) w s t = true.
Definition range_table (rt : list (nat * (Z * Z))) (S : Linear.state) : Prop :=
  StronglySorted (fun a b => (fst a < fst b)%nat) rt /\ forall i r, In (i, r) rt <-> find_range (sranges S) i = Some r.

(* The numbers and trees of the state fit the kernel's objects. *)
Definition avar_fits (v : avar) : Prop := fits_width (aw v) /\ term_fits (aterm v).
(* A number within a machine type's range, or next to it. *)
Definition narrow (z : Z) : Prop := (- 18446744073709551616 <= z <= 18446744073709551616)%Z.
(* Values are recorded at admitted types only, and ranges are those of machine types. *)
Definition supported (S : Linear.state) : Prop :=
  (forall w s t e, find_value (svalues S) w s t = Some e -> int_ty_ok w s = true) /\
  (forall i r, find_range (sranges S) i = Some r -> narrow (fst r) /\ narrow (snd r)).
Definition state_fits (S : Linear.state) : Prop :=
  (Z.of_nat (List.length (svars S)) <= 2 ^ 32)%Z /\ every avar_fits (svars S) /\
  every (fun c => constraint_fits (canonical c)) (scons S) /\
  every (fun d => constraint_fits (canonical (fst d)) /\ constraint_fits (canonical (snd d))) (sdisj S) /\
  fits_size (List.length (scons S)) /\ fits_size (List.length (sdisj S)) /\
  every (fun x => int_ty_ok (aw x) (asg x) = true) (svars S) /\ consistent S /\ supported S.
Definition tables_fit (vt : list (nat * bool * term * nat)) (xt : list (nat * bool * term * (list (nat * Z) * Z)))
    (dt : list (nat * bool * term)) (rt : list (nat * (Z * Z))) : Prop :=
  every (fun r => let '(w, s, t, i) := r in fits_width w /\ term_fits t /\ fits_index i) vt /\
  every (fun r => let '(w, s, t, e) := r in fits_width w /\ term_fits t /\ rows_fit (fst e) /\ fits_wide (snd e)) xt /\
  every (fun r => let '(w, s, t) := r in fits_width w /\ term_fits t) dt /\
  every (fun r => fits_index (fst r) /\ fits_wide (fst (snd r)) /\ fits_wide (snd (snd r))) rt.

(* BuilderFuel::max_depth. *)
Definition fuel_bound : nat := 4096.

(* A Builder object stands for the state S of the model, with `fuel` active
   calls left. *)
Definition builder_of (b : value) (context limits : place) (locals : value) (fuel : nat) (S : Linear.state) : Prop :=
  exists hints vt xt dt rt,
    List.length hints = List.length (svars S) /\
    b = enc_builder context limits locals fuel (map (fun p => enc_avar (fst p) (snd p)) (combine (svars S) hints)) S vt xt dt rt /\
    var_table vt S /\ value_table xt S /\ division_table dt S /\ range_table rt S /\
    state_fits S /\ tables_fit vt xt dt rt /\ every (fun h => fits_wide (fst h) /\ fits_wide (snd h)) hints /\
    (fuel <= fuel_bound)%nat.
