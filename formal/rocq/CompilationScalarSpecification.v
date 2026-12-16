(* Independent specification lowering for the scalar semantic fragment. The
   source-order environment is explicit. Quantifier slots are moved under
   fresh core binders rather than silently reinterpreted as de Bruijn levels.
   Unsupported effects and types refuse this validation, not the native
   compiler's separate verdict. *)
From Stdlib Require Import List String Bool Arith NArith ZArith Lia.
From CppL Require Import Syntax Semantics RefinementWire CompilationVirScalar
  CompilationScalarConditions CompilationScalarSoundness CompilationScopedLogic
  NativeArithmeticExecution NativeClangExpressions CompilationKernelDecode.
From CppL Require Import CompilationSnapshotSchema.
Import ListNotations RefinementWire ArithmeticExecution ClangExpressionLowering
  CompilationVirScalar CompilationScalarConditions CompilationScopedLogic.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module CompilationScalarSpecification.
Module WireField := CompilationSnapshotSchema.Field.
Local Notation "x <- a ;; b" := (RefinementWire.bind a (fun x => b))
  (at level 100, a at next level, right associativity).
Record specification := Specification { defined : prop; truth_of : prop }.
Definition complete_spec p := PAnd (defined p) (truth_of p).
(* A clause may call what a body may: a function CS already holds. *)
Definition scalar_symbol cs fuel ts d :=
  e <- lower_in cs fuel [] ts d ;;
  if CompilationScalarSoundness.widths_valid e then symbolize ts e else None.
Definition boolean_spec cs fuel ts d :=
  s <- scalar_symbol cs fuel ts d ;;
  if same_type (symbol_type s) boolean_type then Some (Specification (conditions s) (yes (symbol_value s))) else None.
Definition equality_spec cs fuel ts ty a b :=
  t <- scalar_type ty ;; x <- scalar_symbol cs fuel ts a ;; y <- scalar_symbol cs fuel ts b ;;
  if same_type t (symbol_type x) && same_type t (symbol_type y) then
    Some (Specification (PAnd (conditions x) (conditions y)) (PEq (core_type t) (symbol_value x) (symbol_value y)))
  else None.
Definition implication_spec a b := Specification (PAnd (defined a) (PImp (truth_of a) (defined b)))
  (PImp (truth_of a) (truth_of b)).
Definition conjunction_spec a b := Specification (PAnd (defined a) (defined b)) (PAnd (truth_of a) (truth_of b)).
Definition disjunction_spec a b := Specification (PAnd (defined a) (defined b)) (POr (truth_of a) (truth_of b)).
Definition equivalence_spec a b := Specification (PAnd (defined a) (defined b))
  (PAnd (PImp (truth_of a) (truth_of b)) (PImp (truth_of b) (truth_of a))).
Definition quantified_scope n m := fun i => if i <? n then m+i else i-n.
Definition quantify_all ts p := close ts p.
Definition quantify_exists ts p := fold_left (fun q t => PEx (core_type t) q) ts p.
Definition quantified_spec (universal : bool) (outer binders : list integer_type) body :=
  let mapping := quantified_scope (List.length outer) (List.length binders) in
  let r := rename_prop mapping (defined body) in
  let p := rename_prop mapping (truth_of body) in
  if universal then Specification (quantify_all binders r) (quantify_all binders p)
  else Specification tautology (quantify_exists binders (PAnd r p)).
Fixpoint lower_specification (cs : list callee) fuel ts d : option specification :=
  match fuel with
  | O => None
  | S k =>
    node <- field "VExpr" WireField.VExpr.node d ;;
    let child := lower_specification cs k ts in
    match node with
    | DRecord "VFormalEquality" [ty;DList [a;b]] => equality_spec cs k ts ty a b
    | DRecord "VImplication" [DList [a;b]] => x <- child a ;; y <- child b ;; Some (implication_spec x y)
    | DRecord "VConnective" [DNat kind;DList [a;b]] =>
      x <- child a ;; y <- child b ;;
      match kind with
      | 0%N => Some (conjunction_spec x y)
      | 1%N => Some (disjunction_spec x y)
      | 2%N => Some (equivalence_spec x y)
      | _ => None end
    | DRecord "VUniversal" [DList raw_binders;DList [body]] =>
      match raw_binders with
      | [] => None
      | _ => binders <- decode_list scalar_type raw_binders ;;
        q <- lower_specification cs k (ts++binders) body ;; Some (quantified_spec true ts binders q)
      end
    | DRecord "VExistential" [DList raw_binders;DList [body]] =>
      match raw_binders with
      | [] => None
      | _ => binders <- decode_list scalar_type raw_binders ;;
        q <- lower_specification cs k (ts++binders) body ;; Some (quantified_spec false ts binders q)
      end
    | _ => boolean_spec cs (S k) ts d
    end
  end.
Definition checked_specification cs fuel ts d :=
  s <- lower_specification cs fuel ts d ;;
  if scoped_prop (List.length ts) (complete_spec s) then Some s else None.
Fixpoint preconditions cs fuel ts xs : option prop :=
  match xs with [] => Some tautology
  | x::rest => s <- checked_specification cs fuel ts x ;; p <- preconditions cs fuel ts rest ;;
    Some (PAnd (complete_spec s) p) end.
Definition declaration_parameters d := list_of parameter_type d.
Definition law_proposition cs fuel d : option prop :=
  match d with
  | DRecord "VLaw" [_;_;parameters;body;premise;_;_;_;DBool false;DList []] =>
    ts <- declaration_parameters parameters ;; p <- checked_specification cs fuel ts body ;;
    match premise with
    | DNone => Some (close ts (complete_spec p))
    | DSome q => s <- checked_specification cs fuel ts q ;; Some (close ts (complete_spec (implication_spec s p)))
    | _ => None end
  | _ => None end.
Definition proof_proposition cs fuel d : option prop :=
  match d with
  | DRecord "VProof" [_;_;_;parameters;body;_;_;DList []] =>
    ts <- declaration_parameters parameters ;; p <- checked_specification cs fuel ts body ;; Some (close ts (complete_spec p))
  | _ => None end.
Theorem checked_specification_exact : forall cs fuel ts d s,
  checked_specification cs fuel ts d = Some s -> lower_specification cs fuel ts d = Some s /\
  scoped_prop (List.length ts) (complete_spec s) = true.
Proof.
  intros cs fuel ts d s E. unfold checked_specification,RefinementWire.bind in E.
  destruct (lower_specification cs fuel ts d) as [x|] eqn:X; [|discriminate].
  destruct (scoped_prop (List.length ts) (complete_spec x)) eqn:S; [|discriminate].
  inversion E; subst. auto.
Qed.
Theorem boolean_spec_exact : forall cs fuel ts d s,
  boolean_spec cs fuel ts d = Some s -> exists e x,
    lower_in cs fuel [] ts d = Some e /\ CompilationScalarSoundness.widths_valid e = true /\
    symbolize ts e = Some x /\ symbol_type x = boolean_type /\ s = Specification (conditions x) (yes (symbol_value x)).
Proof.
  intros cs fuel ts d s E. unfold boolean_spec,scalar_symbol,RefinementWire.bind in E.
  destruct (lower_in cs fuel [] ts d) as [e|] eqn:L; [|discriminate].
  destruct (CompilationScalarSoundness.widths_valid e) eqn:W; [|discriminate].
  destruct (symbolize ts e) as [x|] eqn:X; [|discriminate].
  destruct (same_type (symbol_type x) boolean_type) eqn:T; [|discriminate].
  apply same_type_exact in T. inversion E; subst. eauto 9.
Qed.
Theorem preconditions_every : forall cs fuel ts xs p d,
  preconditions cs fuel ts xs = Some p -> In d xs -> exists s,
  checked_specification cs fuel ts d = Some s /\ forall Abs I rho, holds Abs I rho p -> holds Abs I rho (complete_spec s).
Proof.
  intros cs fuel ts xs. induction xs as [|x xs IH]; intros p d E D; [contradiction|].
  cbn [preconditions RefinementWire.bind] in E. destruct (checked_specification cs fuel ts x) as [s|] eqn:S; [|discriminate].
  destruct (preconditions cs fuel ts xs) as [q|] eqn:Q; [|discriminate]. inversion E; subst p.
  destruct D as [<-|D].
  - exists s. split; [exact S|]. intros Abs I rho H. exact (proj1 H).
  - assert (Rest : exists w, checked_specification cs fuel ts d = Some w /\ forall Abs I rho, holds Abs I rho q -> holds Abs I rho (complete_spec w)) by (eapply IH; eauto).
    destruct Rest as [w [W H]]. exists w. split; [exact W|]. intros Abs I rho R. apply H. exact (proj2 R).
Qed.
Theorem preconditions_scoped : forall cs fuel ts xs p,
  preconditions cs fuel ts xs = Some p -> scoped_prop (List.length ts) p = true.
Proof.
  intros cs fuel ts xs. induction xs as [|x xs IH]; intros p E; cbn [preconditions RefinementWire.bind] in E.
  - inversion E. reflexivity.
  - destruct (checked_specification cs fuel ts x) as [s|] eqn:S; [|discriminate].
    destruct (preconditions cs fuel ts xs) as [q|] eqn:Q; [|discriminate]. inversion E; subst.
    apply checked_specification_exact in S as [_ S]. cbn [scoped_prop]. rewrite S. now apply IH.
Qed.
Section Meaning.
Context (Abs : Type) (I : interp Abs).
Theorem checked_boolean_defined : forall cs fuel ts d s xs,
  boolean_spec cs fuel ts d = Some s -> args_valid ts xs = true -> holds Abs I (rho_of Abs xs) (defined s) ->
  exists e v, lower_in cs fuel [] ts d = Some e /\ evaluate (env_of xs) e = Some v /\
  value_type v = boolean_type /\ (holds Abs I (rho_of Abs xs) (truth_of s) <-> integer v = 1%Z).
Proof.
  intros cs fuel ts d s xs E A H. apply boolean_spec_exact in E as [e [x [L [W [X [T ->]]]]]].
  destruct (CompilationScalarSoundness.symbolize_sound Abs I ts xs e x W X A H) as [v [V [Ty [F Eval]]]].
  exists e,v. split; [exact L|]. split; [exact V|]. split; [congruence|].
  change (eval Abs I (rho_of Abs xs) (symbol_value x) = @VZ Abs 1%Z <-> integer v = 1%Z).
  rewrite Eval. split; congruence.
Qed.
Theorem implication_defined : forall a b rho,
  holds Abs I rho (complete_spec (implication_spec a b)) ->
  holds Abs I rho (complete_spec a) -> holds Abs I rho (complete_spec b).
Proof. simpl; tauto. Qed.
Theorem conjunction_components : forall a b rho,
  holds Abs I rho (complete_spec (conjunction_spec a b)) <->
  holds Abs I rho (complete_spec a) /\ holds Abs I rho (complete_spec b).
Proof. simpl; tauto. Qed.
Theorem equivalence_components : forall a b rho,
  holds Abs I rho (complete_spec (equivalence_spec a b)) ->
  (holds Abs I rho (complete_spec a) <-> holds Abs I rho (complete_spec b)).
Proof. simpl; tauto. Qed.
End Meaning.
End CompilationScalarSpecification.
