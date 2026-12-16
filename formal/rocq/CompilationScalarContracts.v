(* A contract is not supplied as an arbitrary callback to a refinement
   theorem. Reconstruct the entry requirements and the postcondition from
   the very VIR function whose independently decoded body is validated.
   Generate two closed kernel goals: definedness at entry and correctness
   of the actual result. The latter uses an explicit last result slot. *)
From Stdlib Require Import List String Bool Arith NArith ZArith Lia.
From CppL Require Import Syntax Semantics RefinementWire RefinementWireEquality
  NativeArithmeticExecution NativeClangExpressions CompilationVirScalar CompilationAstVir
  CompilationScalarConditions CompilationScalarSoundness CompilationPublication
  CompilationScopedLogic CompilationScalarSpecification.
From CppL Require Import CompilationSnapshotSchema.
Import ListNotations RefinementWire ArithmeticExecution ClangExpressionLowering
  CompilationVirScalar CompilationScalarConditions CompilationScopedLogic CompilationScalarSpecification.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module CompilationScalarContracts.
Module WireField := CompilationSnapshotSchema.Field.
Local Notation "x <- a ;; b" := (RefinementWire.bind a (fun x => b))
  (at level 100, a at next level, right associativity).
Record contract_model := ContractModel {
  contract_body : scalar_body;
  contract_symbol : symbolic;
  contract_pre : prop;
  contract_post : prop
}.
Definition result_scope c := argument_types (contract_body c) ++ [result_type (contract_body c)].
Definition result_index c := List.length (argument_types (contract_body c)).
Definition result_equality c := PEq (core_type (result_type (contract_body c)))
  (Var (result_index c)) (symbol_value (contract_symbol c)).
Definition definedness_goal c := close (argument_types (contract_body c))
  (simplify [] (PImp (contract_pre c) (conditions (contract_symbol c)))).
Definition postcondition_goal c := close (result_scope c)
  (simplify [] (PImp (contract_pre c) (PImp (result_equality c) (contract_post c)))).
Definition requirements c := [definedness_goal c;postcondition_goal c].
Definition model_valid c :=
  let b := contract_body c in
  CompilationScalarSoundness.widths_valid (body_expr b) &&
  same_type (symbol_type (contract_symbol c)) (result_type b) &&
  scoped_term (List.length (argument_types b)) (symbol_value (contract_symbol c)) &&
  scoped_prop (List.length (argument_types b)) (contract_pre c) &&
  scoped_prop (List.length (result_scope c)) (contract_post c).
Definition plain_function f :=
  CompilationAstVir.absent "VFunction" WireField.VFunction.dispatch f && CompilationAstVir.absent "VFunction" WireField.VFunction.constructed f &&
  CompilationAstVir.empty "VFunction" WireField.VFunction.redeclared_contracts f && CompilationAstVir.empty "VFunction" WireField.VFunction.object_premises f &&
  CompilationAstVir.boolean_field "VFunction" WireField.VFunction.defined_elsewhere false f && CompilationAstVir.empty "VFunction" WireField.VFunction.library_models f.
Definition definition_compatible fuel f := match field "VFunction" WireField.VFunction.f_definition f,field "VFunction" WireField.VFunction.returned_value f with
  | Some DNone,Some (DSome _) => true
  | Some (DSome x),Some (DSome y) => WireEquality.equal fuel x y
  | _,_ => false end.
Definition lower_contract cs fuel f b : option contract_model :=
  if plain_function f && definition_compatible fuel f then
    raw <- field "VFunction" WireField.VFunction.contract f ;;
    d <- (match raw with DSome c => Some c | _ => None end) ;;
    fs <- fields "VContract" d ;;
    match fs with
    | [DList raw_pre;DList [];raw_post;_;DList [];_] =>
      s <- symbolize (argument_types b) (body_expr b) ;;
      pre <- preconditions cs fuel (argument_types b) raw_pre ;;
      post <- checked_specification cs fuel (argument_types b ++ [result_type b]) raw_post ;;
      let c := ContractModel b s pre (complete_spec post) in
      if model_valid c then Some c else None
    | _ => None end
  else None.
Theorem lower_contract_exact : forall cs fuel f b c,
  lower_contract cs fuel f b = Some c -> contract_body c = b /\ model_valid c = true /\
  symbolize (argument_types b) (body_expr b) = Some (contract_symbol c) /\
  exists raw_pre raw_post loc measure_loc p q,
    field "VFunction" WireField.VFunction.contract f = Some (DSome (DRecord "VContract" [DList raw_pre;DList [];raw_post;loc;DList [];measure_loc])) /\
    preconditions cs fuel (argument_types b) raw_pre = Some p /\
    checked_specification cs fuel (argument_types b ++ [result_type b]) raw_post = Some q /\
    contract_pre c = p /\ contract_post c = complete_spec q.
Proof.
  intros cs fuel f b c E. unfold lower_contract,RefinementWire.bind in E.
  destruct (plain_function f && definition_compatible fuel f) eqn:F; [|discriminate].
  destruct (field "VFunction" WireField.VFunction.contract f) as [d|] eqn:D; [|discriminate].
  destruct d as [| | |d| | | |]; try discriminate.
  destruct d as [tag fs| | | | | | |]; try discriminate.
  (* Parse the exact constructor before accessing any premise. *)
  destruct (fields "VContract" (DRecord tag fs)) as [xs|] eqn:T; [|discriminate].
  apply fields_exact in T. inversion T; subst tag xs.
  destruct fs as [|a [|cap [|post [|loc [|measures [|ml [|extra rest]]]]]]]; try discriminate E;
    try solve [repeat match type of E with context[match ?v with _ => _ end] => destruct v; try discriminate E end].
  destruct a as [|raw_pre| | | | | |]; try discriminate E.
  destruct cap as [|cap| | | | | |]; try discriminate E. destruct cap; try discriminate E.
  destruct measures as [|ms| | | | | |]; try discriminate E. destruct ms; try discriminate E.
  destruct (symbolize (argument_types b) (body_expr b)) as [s|] eqn:S; [|discriminate].
  destruct (preconditions cs fuel (argument_types b) raw_pre) as [p|] eqn:P; [|discriminate].
  destruct (checked_specification cs fuel (argument_types b ++ [result_type b]) post) as [q|] eqn:Q; [|discriminate].
  destruct (model_valid (ContractModel b s p (complete_spec q))) eqn:V; [|discriminate].
  inversion E; subst. simpl. eauto 16.
Qed.
Section Meaning.
Context (Abs : Type) (I : interp Abs).
Lemma arguments_length : forall ts xs, args_valid ts xs = true -> List.length ts = List.length xs.
Proof. intros. apply args_valid_exact in H. induction H; simpl; congruence. Qed.
Lemma append_argument : forall ts xs t v,
  args_valid ts xs = true -> argument_valid t v = true -> args_valid (ts++[t]) (xs++[v]) = true.
Proof.
  intros ts. induction ts as [|t ts IH]; intros [|x xs] u v A V; simpl in *; try discriminate.
  - now rewrite V.
  - apply andb_true_iff in A as [X R]. rewrite X. eapply IH; eauto.
Qed.
Lemma value_argument : forall t v, value_type v = t -> fits t (integer v) = true -> argument_valid t v = true.
Proof. intros. unfold argument_valid. rewrite (as_type_self _ _ H H0). reflexivity. Qed.
Lemma rho_append : forall xs ys, rho_of Abs (xs++ys) = rho_of Abs xs ++ rho_of Abs ys.
Proof. intros. unfold rho_of. apply map_app. Qed.
Theorem semantic_contract : forall c xs,
  model_valid c = true ->
  symbolize (argument_types (contract_body c)) (body_expr (contract_body c)) = Some (contract_symbol c) ->
  args_valid (argument_types (contract_body c)) xs = true ->
  holds Abs I [] (definedness_goal c) -> holds Abs I [] (postcondition_goal c) ->
  holds Abs I (rho_of Abs xs) (contract_pre c) ->
  exists v, invoke (contract_body c) xs = Some v /\ value_type v = result_type (contract_body c) /\
    holds Abs I (rho_of Abs (xs++[v])) (contract_post c).
Proof.
  intros c xs V S A G P Pre. unfold model_valid in V. repeat rewrite andb_true_iff in V.
  destruct V as [[[[W T] Scope] PreScope] PostScope]. apply same_type_exact in T.
  unfold definedness_goal in G.
  pose proof (CompilationPublication.closed_condition_instantiates Abs I _ _ _ [] A G) as H.
  rewrite app_nil_r in H. apply (proj1 (simplify_holds Abs I _ _)) in H. simpl in H. specialize (H Pre).
  destruct (CompilationScalarSoundness.symbolize_sound Abs I _ _ _ _ W S A H) as [v [Run [Ty [Fits Eval]]]].
  assert (Ty' : value_type v = result_type (contract_body c)) by congruence.
  rewrite Ty' in Fits.
  assert (Arg : argument_valid (result_type (contract_body c)) v = true) by (now apply value_argument).
  assert (Args : args_valid (result_scope c) (xs++[v]) = true) by (unfold result_scope; now apply append_argument).
  unfold postcondition_goal in P.
  pose proof (CompilationPublication.closed_condition_instantiates Abs I _ _ _ [] Args P) as Hpost.
  rewrite app_nil_r in Hpost. apply (proj1 (simplify_holds Abs I _ _)) in Hpost. simpl in Hpost.
  assert (Len : List.length (rho_of Abs xs) = List.length (argument_types (contract_body c))).
  { unfold rho_of. rewrite length_map. symmetry. now apply arguments_length. }
  assert (ExtendedPre : holds Abs I (rho_of Abs (xs++[v])) (contract_pre c)).
  { rewrite rho_append. apply (proj2 (holds_append_scoped Abs I _ _ _ _ PreScope (Nat.eq_le_incl _ _ (eq_sym Len)))). exact Pre. }
  specialize (Hpost ExtendedPre).
  assert (Result : holds Abs I (rho_of Abs (xs++[v])) (result_equality c)).
  { unfold result_equality,result_index. simpl. rewrite rho_append.
    rewrite (eval_append_scoped Abs I _ _ _ _ Scope) by lia. rewrite Eval.
    rewrite app_nth2 by lia. replace (List.length (argument_types (contract_body c)) - List.length (rho_of Abs xs)) with 0 by lia.
    reflexivity. }
  specialize (Hpost Result). exists v. split.
  - unfold invoke. rewrite A,Run. now apply CompilationScalarSoundness.good_value.
  - auto.
Qed.
End Meaning.
End CompilationScalarContracts.
