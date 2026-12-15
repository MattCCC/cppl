(* Bind the pure cursor fragment to an ordered signature and actual argument
   values. Declaration identities are cursor slots, not names or argument
   positions. Structural validation does not establish the origin of the
   submitted signature; that remains a source-translation obligation. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import NativeClangFragment NativeClangExpressions NativeArithmeticExecution
  NativeExecution NativeStatementExecution NativeStatementSimulation NativeLeafCoverage
  NativeExpressionObligations NativeClangInventory NativeClangEffects
  NativeStatementObligations NativeStatementTermination.
Import ListNotations ClangFragmentRefinement ArithmeticExecution ClangExpressionLowering ClangEffects.
Module ClangFunction.
Record parameter_decl := ParameterDecl { parameter_id : nat; parameter_type : integer_type }.
Record function_signature := FunctionSignature {
  parameters : list parameter_decl;
  result_type : integer_type
}.
Definition parameter_shape nodes p :=
  supported_type (parameter_type p) &&
  match get_node nodes (parameter_id p) with
  | Some (mk_node CUnsupported []) => true
  | _ => false end.
Definition signature_shape nodes body sig :=
  supported_type (result_type sig) && unique_ids (map parameter_id (parameters sig)) &&
  forallb (parameter_shape nodes) (parameters sig) &&
  match get_node nodes 0, get_node nodes body with
  | Some (mk_node CUnsupported cs), Some (mk_node CCompound _) =>
      if list_eq_dec Nat.eq_dec cs (map parameter_id (parameters sig) ++ [body]) then true else false
  | _, _ => false end.
Lemma unique_ids_sound : forall ids, unique_ids ids = true -> NoDup ids.
Proof.
  induction ids as [|i rest IH]; intro H; [constructor|].
  cbn [unique_ids] in H. apply andb_true_iff in H as [Head Tail].
  constructor; [|now apply IH]. intro InI. apply negb_true_iff in Head.
  assert (existsb (Nat.eqb i) rest = true) as E.
  { apply existsb_exists. exists i. split; [exact InI|apply Nat.eqb_refl]. }
  congruence.
Qed.
Theorem signature_unique_parameters : forall nodes body sig,
  signature_shape nodes body sig = true -> NoDup (map parameter_id (parameters sig)).
Proof.
  intros nodes body sig H. unfold signature_shape in H.
  apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H _].
  apply andb_true_iff in H as [_ H]. now apply unique_ids_sound.
Qed.
Definition local_matches ps t slot := existsb (fun p =>
  Nat.eqb slot (parameter_id p) && same_type t (parameter_type p)) ps.
Definition annotation_bound ps a :=
  match a with Some (ALocal t slot) => local_matches ps t slot | _ => true end.
Definition signature_annotations sig ann := forallb (annotation_bound (parameters sig)) ann.
Theorem local_matches_exact : forall ps t slot,
  local_matches ps t slot = true <-> exists p, In p ps /\ parameter_id p = slot /\ parameter_type p = t.
Proof.
  intros ps t slot. unfold local_matches. rewrite existsb_exists. split.
  - intros [p [I E]]. apply andb_true_iff in E as [Id Ty].
    apply Nat.eqb_eq in Id. apply same_type_exact in Ty. exists p. auto.
  - intros [p [I [Id Ty]]]. exists p. split; [exact I|].
    apply andb_true_iff. split; [apply Nat.eqb_eq|apply same_type_exact]; congruence.
Qed.
Theorem signature_binds_local : forall sig ann i t slot,
  signature_annotations sig ann = true -> annotation_at ann i = Some (ALocal t slot) ->
  exists p, In p (parameters sig) /\ parameter_id p = slot /\ parameter_type p = t.
Proof.
  intros sig ann i t slot H A. unfold annotation_at in A.
  destruct (nth_error ann i) as [a|] eqn:N; [|discriminate]. subst a.
  unfold signature_annotations in H. apply forallb_forall with (x:=Some (ALocal t slot)) in H.
  - cbn [annotation_bound] in H. now apply local_matches_exact.
  - eapply nth_error_In; eauto.
Qed.
Definition bindings := list (nat * value).
Fixpoint bind_arguments (ps : list parameter_decl) (args : list Z) : option bindings :=
  match ps, args with
  | [], [] => Some []
  | p::rest, z::zs =>
      match make_value (parameter_type p) z, bind_arguments rest zs with
      | Some v, Some bs => Some ((parameter_id p,v)::bs)
      | _, _ => None end
  | _, _ => None end.
Fixpoint lookup_binding (bs : bindings) (slot : nat) : option value :=
  match bs with [] => None | (id,v)::rest => if Nat.eqb slot id then Some v else lookup_binding rest slot end.
Definition environment_of (bs : bindings) : environment := lookup_binding bs.
Theorem bound_arguments_exact : forall ps args bs,
  bind_arguments ps args = Some bs ->
  map fst bs = map parameter_id ps /\ length args = length ps /\
  Forall2 (fun p v => value_type v = parameter_type p /\ fits (parameter_type p) (integer v) = true)
          ps (map snd bs) /\ map integer (map snd bs) = args.
Proof.
  induction ps as [|p ps IH]; intros [|z zs] bs H; cbn [bind_arguments] in H; try discriminate.
  - inversion H; subst. repeat split; constructor.
  - destruct (make_value (parameter_type p) z) as [v|] eqn:V; [|discriminate].
    destruct (bind_arguments ps zs) as [tail|] eqn:T; [|discriminate]. inversion H; subst bs.
    destruct (IH zs tail T) as [Ids [Len [Types Values]]].
    destruct (constructed_value_fits _ _ _ V) as [Ty [Int Fit]].
    cbn [map fst snd length]. split; [now rewrite Ids|]. split; [now rewrite Len|]. split.
    + constructor; [split; [exact Ty|now rewrite Int]|exact Types].
    + now rewrite Int, Values.
Qed.
Lemma missing_binding : forall bs slot,
  ~ In slot (map fst bs) -> lookup_binding bs slot = None.
Proof.
  induction bs as [|[id v] bs IH]; intros slot N; cbn [lookup_binding map fst] in *; [reflexivity|].
  destruct (Nat.eqb slot id) eqn:E.
  - apply Nat.eqb_eq in E. subst. exfalso. apply N. now left.
  - apply IH. intro I. apply N. now right.
Qed.
Lemma lookup_unique : forall bs slot v,
  NoDup (map fst bs) -> In (slot,v) bs -> lookup_binding bs slot = Some v.
Proof.
  induction bs as [|[id w] bs IH]; intros slot v ND I; [contradiction|].
  cbn [map fst] in ND. inversion ND as [|? ? N Rest]; subst.
  destruct I as [E|I].
  - inversion E; subst. cbn [lookup_binding]. now rewrite Nat.eqb_refl.
  - cbn [lookup_binding]. destruct (Nat.eqb slot id) eqn:E.
    + apply Nat.eqb_eq in E. subst. exfalso. apply N.
      change (In (fst (id,v)) (map fst bs)). now apply in_map.
    + now apply IH.
Qed.
Theorem bound_argument_at : forall ps args bs i p z,
  NoDup (map parameter_id ps) -> bind_arguments ps args = Some bs ->
  nth_error ps i = Some p -> nth_error args i = Some z ->
  exists v, make_value (parameter_type p) z = Some v /\ environment_of bs (parameter_id p) = Some v.
Proof.
  assert (At : forall ps args bs i p z, bind_arguments ps args = Some bs ->
    nth_error ps i = Some p -> nth_error args i = Some z ->
    exists v, make_value (parameter_type p) z = Some v /\ nth_error bs i = Some (parameter_id p,v)).
  { induction ps as [|head ps IH]; intros [|x xs] bs [|i] p z B P Z0;
      cbn [bind_arguments nth_error] in *; try discriminate.
    all: destruct (make_value (parameter_type head) x) as [v|] eqn:V; try discriminate;
         destruct (bind_arguments ps xs) as [tail|] eqn:T; try discriminate;
         inversion B; subst bs.
    - inversion P; inversion Z0; subst. exists v. auto.
    - eapply IH; eauto. }
  intros ps args bs i p z Unique B P Z0.
  destruct (At ps args bs i p z B P Z0) as [v [V N]].
  destruct (bound_arguments_exact _ _ _ B) as [Ids _].
  exists v. split; [exact V|]. unfold environment_of.
  apply lookup_unique; [now rewrite Ids|eapply nth_error_In; eauto].
Qed.
Definition return_covered nodes ann t id :=
  match candidate nodes ann id with Some e => same_result t e | None => false end.
Definition translate_function nodes ann body sig : option fragment :=
  if signature_shape nodes body sig && signature_annotations sig ann &&
     ClangInventoryRefinement.tree_inventory nodes && Nat.eqb (length nodes) (length ann) then
    match translate_root nodes body with
    | Some p => if LeafCoverageRefinement.covered (action_covered nodes ann)
                      (expression_covered nodes ann) (return_covered nodes ann (result_type sig)) p
                then Some p else None
    | None => None end
  else None.
Theorem translated_signature_exact : forall nodes ann body sig p,
  translate_function nodes ann body sig = Some p ->
  signature_shape nodes body sig = true /\ signature_annotations sig ann = true /\
  ClangInventoryRefinement.tree_inventory nodes = true /\ length nodes = length ann /\
  translate_root nodes body = Some p /\
  LeafCoverageRefinement.covered (action_covered nodes ann) (expression_covered nodes ann)
      (return_covered nodes ann (result_type sig)) p = true.
Proof.
  intros nodes ann body sig p H. unfold translate_function in H.
  destruct (signature_shape nodes body sig && signature_annotations sig ann &&
    ClangInventoryRefinement.tree_inventory nodes && Nat.eqb (length nodes) (length ann)) eqn:S; [|discriminate].
  apply andb_true_iff in S as [S Len]. apply Nat.eqb_eq in Len.
  apply andb_true_iff in S as [S Tree]. apply andb_true_iff in S as [Shape Ann].
  destruct (translate_root nodes body) as [q|] eqn:T; [|discriminate].
  destruct (LeafCoverageRefinement.covered (action_covered nodes ann) (expression_covered nodes ann)
      (return_covered nodes ann (result_type sig)) q) eqn:C; [|discriminate].
  inversion H; subst p. repeat split; assumption.
Qed.
Definition prepare nodes ann body sig args : option (fragment * bindings) :=
  match translate_function nodes ann body sig, bind_arguments (parameters sig) args with
  | Some p, Some bs => Some (p,bs) | _, _ => None end.
Theorem prepare_exact : forall nodes ann body sig args p bs,
  prepare nodes ann body sig args = Some (p,bs) <->
  translate_function nodes ann body sig = Some p /\ bind_arguments (parameters sig) args = Some bs.
Proof.
  intros. unfold prepare. destruct (translate_function nodes ann body sig),
    (bind_arguments (parameters sig) args); split; intros H; try discriminate;
    try (destruct H; discriminate).
  - inversion H; subst; auto.
  - destruct H as [A B]. inversion A; inversion B; reflexivity.
Qed.
(* Existing statement evaluation retains exhaustion independently of a finished
   execution. Falling off a non-void function or escaping loop control is
   undefined; neither is a successful candidate invocation. *)
Definition finish t (o : outcome environment (control value)) : outcome environment value :=
  match o with
  | Returned env (ReturnValue v) => match select_type t v with
      Some w => Returned env w | None => Undefined end
  | Returned _ _ => Undefined
  | Raised env e => Raised env e
  | Undefined => Undefined
  | Terminated => Terminated end.
Inductive invocation := RefusedCandidate | ExhaustedCandidate | FinishedCandidate : outcome environment value -> invocation.
Definition invoke nodes ann body sig args fuel : invocation :=
  match prepare nodes ann body sig args with
  | None => RefusedCandidate
  | Some (p,bs) =>
      match execute_statement (effect_action_leaf nodes ann)
        (condition_leaf (fun e : environment => e) nodes ann)
        (expression_leaf (fun e : environment => e) nodes ann) fuel p (environment_of bs) with
      | Some o => FinishedCandidate (finish (result_type sig) o)
      | None => ExhaustedCandidate end
  end.
Theorem finish_return_type : forall t o env v,
  finish t o = Returned env v -> value_type v = t /\ fits t (integer v) = true.
Proof.
  intros t [s c|s e| |] env v H; try discriminate.
  destruct c as [|rv| |]; try discriminate. cbn [finish] in H.
  unfold select_type in H. destruct (as_type t rv) as [z|] eqn:T; [|discriminate].
  inversion H; subst. apply typed_operand_exact in T as [Ty [Eq Fit]]. split; [exact Ty|now rewrite Eq].
Qed.
Theorem invocation_return_type : forall nodes ann body sig args fuel env v,
  invoke nodes ann body sig args fuel = FinishedCandidate (Returned env v) ->
  value_type v = result_type sig /\ fits (result_type sig) (integer v) = true.
Proof.
  intros nodes ann body sig args fuel env v H. unfold invoke in H.
  destruct (prepare nodes ann body sig args) as [[p bs]|]; [|discriminate].
  destruct (execute_statement (effect_action_leaf nodes ann)
        (condition_leaf (fun e : environment => e) nodes ann)
        (expression_leaf (fun e : environment => e) nodes ann) fuel p (environment_of bs)) as [o|]; [|discriminate].
  inversion H. eapply finish_return_type; eauto.
Qed.
Theorem refusal_is_not_execution : forall nodes ann body sig args fuel,
  prepare nodes ann body sig args = None -> invoke nodes ann body sig args fuel = RefusedCandidate.
Proof. intros. unfold invoke. now rewrite H. Qed.
(* The contract is stated over the actual final function result, including
   the required return type. No exception, fallthrough, UB or termination
   is counted as a normal proof of a non-void function contract. *)
Definition normal_post sig (Q : environment -> value -> Prop)
  (o : outcome environment (control value)) : Prop :=
  match finish (result_type sig) o with Returned s v => Q s v | _ => False end.
Section FunctionProof.
Variables (nodes : snapshot) (ann : annotations) (body : nat) (sig : function_signature).
Local Abbreviation act := (effect_action_leaf nodes ann).
Local Abbreviation test := (condition_leaf (fun e : environment => e) nodes ann).
Local Abbreviation expr := (expression_leaf (fun e : environment => e) nodes ann).
Definition body_verified (P : environment -> Prop) (Q : environment -> value -> Prop) (p : fragment) :=
  StatementObligations.verifies act test expr P p (normal_post sig Q).
Definition body_terminates (P : environment -> Prop) (p : fragment) :=
  StatementTermination.terminates act test expr P p.
Theorem verified_invocation : forall p bs args P Q fuel o,
  prepare nodes ann body sig args = Some (p,bs) ->
  body_verified P Q p -> P (environment_of bs) ->
  invoke nodes ann body sig args fuel = FinishedCandidate o ->
  exists env v, o = Returned env v /\ Q env v /\ value_type v = result_type sig /\
    fits (result_type sig) (integer v) = true.
Proof.
  intros p bs args P Q fuel o Prepared Verified Pre Run.
  unfold invoke in Run. rewrite Prepared in Run.
  destruct (execute_statement act test expr fuel p (environment_of bs)) as [r|] eqn:E; [|discriminate].
  inversion Run; subst o.
  unfold body_verified in Verified.
  pose proof (StatementObligations.verifies_sound act test expr fuel P p (normal_post sig Q)
      (environment_of bs) Verified Pre) as Good.
  rewrite E in Good. change (normal_post sig Q r) in Good. unfold normal_post in Good.
  destruct (finish (result_type sig) r) as [env v|env ex| |] eqn:F; try contradiction.
  destruct (finish_return_type _ _ _ _ F) as [Ty Fit]. exists env,v. auto.
Qed.
Theorem total_verified_invocation : forall p bs args P Q,
  prepare nodes ann body sig args = Some (p,bs) -> body_verified P Q p ->
  body_terminates P p -> P (environment_of bs) ->
  exists fuel env v, invoke nodes ann body sig args fuel = FinishedCandidate (Returned env v) /\ Q env v.
Proof.
  intros p bs args P Q Prepared Verified Total Pre.
  unfold body_verified in Verified. unfold body_terminates in Total.
  destruct (StatementTermination.total_correctness act test expr P p (normal_post sig Q)
    (environment_of bs) Total Verified Pre) as [r [[fuel E] Good]].
  unfold normal_post in Good. destruct (finish (result_type sig) r) as [env v|env ex| |] eqn:F; try contradiction.
  exists fuel,env,v. split; [|exact Good]. unfold invoke. now rewrite Prepared, E, F.
Qed.
End FunctionProof.
End ClangFunction.
