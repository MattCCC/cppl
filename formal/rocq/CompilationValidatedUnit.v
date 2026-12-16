(* A finite admission certificate for the restricted scalar unit. Functions
   are selected from the observed production VIR, never from a supplied
   list of functions that could omit a verified body. The caller must still
   establish the native-source and backend semantic boundary. *)
From Stdlib Require Import List String Bool Arith Lia.
From CppL Require Import RefinementWire RefinementWireEquality CompilationReplay CompilationCoverage
  CompilationAstVir CompilationVirScalar CompilationScalarConditions CompilationPublication CompilationAbiTrust
  CompilationSnapshotSchema EvidenceReplay ReplayInventory.
Import ListNotations RefinementWire.
Local Open Scope string_scope.
Local Notation "x <- a ;; b" := (RefinementWire.bind a (fun x => b)) (at level 100, a at next level, right associativity).
Module CompilationValidatedUnit.
Module WireField := CompilationSnapshotSchema.Field.
Import CompilationAstVir CompilationVirScalar CompilationCoverage.
Definition required_body f := local_body f.
Definition required_functions module_ := option_map (filter required_body) (get_list "VModule" WireField.VModule.functions module_).
Record binding := Binding { function_source : datum; function_model : validated_function }.
Definition validate_one cs fuel ast f := option_map (Binding f) (validate_function cs fuel ast f).
Fixpoint validate_all cs fuel ast fs := match fs with
  | [] => Some []
  | f::rest => b <- validate_one cs fuel ast f ;; bs <- validate_all cs fuel ast rest ;; Some (b::bs) end.
Lemma validate_all_exact : forall cs fuel ast fs bs,
  validate_all cs fuel ast fs = Some bs ->
  Forall2 (fun f b => function_source b = f /\ validate_function cs fuel ast f = Some (function_model b)) fs bs.
Proof.
  intros cs fuel ast fs. induction fs as [|f fs IH]; intros bs E; cbn [validate_all RefinementWire.bind] in E.
  - inversion E; constructor.
  - unfold validate_one in E. destruct (validate_function cs fuel ast f) as [m|] eqn:F; [|discriminate].
    destruct (validate_all cs fuel ast fs) as [rest|] eqn:R; [|discriminate]. inversion E; subst.
    constructor; [simpl; auto|now apply IH].
Qed.
Lemma validate_all_covers : forall cs fuel ast fs bs f,
  validate_all cs fuel ast fs = Some bs -> In f fs -> exists b,
    In b bs /\ function_source b = f /\ validate_function cs fuel ast f = Some (function_model b).
Proof.
  intros cs fuel ast fs bs f E I. apply validate_all_exact in E.
  induction E as [|x y xs ys [S F] R IH]; simpl in I; [contradiction|].
  destruct I as [<-|I]; [exists y; simpl; auto|]. destruct (IH I) as [b [B [T V]]]. exists b. simpl. auto.
Qed.
Lemma validate_all_no_extra : forall cs fuel ast fs bs b,
  validate_all cs fuel ast fs = Some bs -> In b bs -> In (function_source b) fs.
Proof.
  intros cs fuel ast fs bs b E I. apply validate_all_exact in E.
  induction E as [|x y xs ys [S F] R IH]; simpl in I; [contradiction|].
  simpl. destruct I as [<-|I]; [left; congruence|right; auto].
Qed.
Definition checked_unit fuel snapshot : option (list binding * list replay_status) :=
  ast <- field "Compilation" WireField.Compilation.resolved_ast snapshot ;; m <- field "Compilation" WireField.Compilation.f_module snapshot ;;
  fs <- required_functions m ;; bs <- validate_all (callees fuel ast m) fuel ast fs ;;
  results <- CompilationAbiTrust.strict_snapshot fuel snapshot ;; Some (bs,results).
Theorem checked_unit_exact : forall fuel snapshot bs results,
  checked_unit fuel snapshot = Some (bs,results) -> exists ast m fs,
  field "Compilation" WireField.Compilation.resolved_ast snapshot = Some ast /\ field "Compilation" WireField.Compilation.f_module snapshot = Some m /\
  required_functions m = Some fs /\ validate_all (callees fuel ast m) fuel ast fs = Some bs /\
  CompilationAbiTrust.strict_snapshot fuel snapshot = Some results.
Proof.
  intros fuel snapshot bs results E. unfold checked_unit,RefinementWire.bind in E.
  destruct (field "Compilation" WireField.Compilation.resolved_ast snapshot) as [ast|] eqn:A; [|discriminate].
  destruct (field "Compilation" WireField.Compilation.f_module snapshot) as [m|] eqn:M; [|discriminate].
  destruct (required_functions m) as [fs|] eqn:F; [|discriminate].
  destruct (validate_all (callees fuel ast m) fuel ast fs) as [bindings|] eqn:B; [|discriminate].
  destruct (CompilationAbiTrust.strict_snapshot fuel snapshot) as [rs|] eqn:R; [|discriminate].
  inversion E; subst. eauto 10.
Qed.
Theorem checked_unit_every_required_body : forall fuel snapshot bs results module_ functions f,
  checked_unit fuel snapshot = Some (bs,results) ->
  field "Compilation" WireField.Compilation.f_module snapshot = Some module_ -> get_list "VModule" WireField.VModule.functions module_ = Some functions ->
  In f functions -> required_body f = true -> exists b ast,
  In b bs /\ function_source b = f /\ field "Compilation" WireField.Compilation.resolved_ast snapshot = Some ast /\
  validate_function (callees fuel ast module_) fuel ast f = Some (function_model b).
Proof.
  intros fuel snapshot bs results m fs f E M F I R.
  apply checked_unit_exact in E as [ast [other [required [A [O [D [B G]]]]]]].
  rewrite M in O. inversion O; subst other. unfold required_functions in D. rewrite F in D.
  inversion D; subst required. assert (Member : In f (filter required_body fs)) by (apply filter_In; auto).
  destruct (validate_all_covers _ _ _ _ _ _ B Member) as [b [B' [S V]]]. eauto 10.
Qed.
Theorem checked_unit_rejects_missing_body : forall fuel snapshot m fs f ast,
  field "Compilation" WireField.Compilation.f_module snapshot = Some m -> get_list "VModule" WireField.VModule.functions m = Some fs ->
  field "Compilation" WireField.Compilation.resolved_ast snapshot = Some ast -> In f fs -> required_body f = true ->
  validate_function (callees fuel ast m) fuel ast f = None -> checked_unit fuel snapshot = None.
Proof.
  intros fuel snapshot m fs f ast M F A I R N. destruct (checked_unit fuel snapshot) as [[bs results]|] eqn:E; auto.
  destruct (checked_unit_every_required_body _ _ _ _ _ _ _ E M F I R) as [b [a [_ [_ [A' V]]]]].
  rewrite A in A'. inversion A'; subst. rewrite N in V. discriminate.
Qed.
Definition result_for fuel bs symbol := CompilationReplay.select
  (fun b => WireEquality.equal fuel (CompilationAstVir.symbol (function_model b)) symbol) bs.
Theorem result_for_unique : forall fuel bs symbol b other,
  result_for fuel bs symbol = Some b -> In other bs ->
  WireEquality.equal fuel (CompilationAstVir.symbol (function_model other)) symbol = true -> other = b.
Proof. intros. eapply CompilationReplay.select_unique; eauto. Qed.
End CompilationValidatedUnit.
