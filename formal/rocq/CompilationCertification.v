(* Independent certification of the explicitly admitted scalar fragment.
   Coverage is derived from the observed declarations, not from the supplied
   proof list. An independently reconstructed goal is always checked by the
   existing kernel. Extra certificates can bridge different proposition
   shapes; they do not supply a missing semantic premise. *)
From Stdlib Require Import List String Bool Arith NArith ZArith Lia.
From CppL Require Import Syntax Semantics Linear Checker Certificate EvidenceReplay ReplayInventory ReplayExecution
  RefinementWire RefinementWireEquality CompilationKernelDecode CompilationReplay CompilationValidatedUnit
  CompilationResolvedTranslation CompilationClauseAgreement CompilationDescriptions CompilationCoverage CompilationTypedData CompilationTypedAdmission CompilationVirScalar CompilationAstVir
  CompilationScalarConditions CompilationScalarSpecification CompilationScalarContracts NativeArithmeticExecution.
From CppL Require Import CompilationSnapshotSchema.
Import ListNotations RefinementWire CompilationTypedData CompilationScalarContracts.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module CompilationCertification.
Module WireField := CompilationSnapshotSchema.Field.
Local Notation "x <- a ;; b" := (RefinementWire.bind a (fun x => b))
  (at level 100, a at next level, right associativity).
Inductive claim_kind := LawClaim | WrittenClaim | DefinednessClaim | ResultClaim.
Record claim := Claim { kind : claim_kind; subject : string; proposition : prop }.
Record function_binding := FunctionBinding { source_function : datum; binding_model : contract_model }.
Definition binding_claims b := match bytes (match field "VFunction" WireField.VFunction.symbol_usr (source_function b) with
  | Some d => d | None => DBytes [] end) with
  | Some name => [Claim DefinednessClaim name (definedness_goal (binding_model b));
                  Claim ResultClaim name (postcondition_goal (binding_model b))]
  | None => [] end.
Definition build_function cs fuel ast f : option (option function_binding) :=
  match field "VFunction" WireField.VFunction.contract f with
  | Some DNone => Some None
  | Some (DSome _) =>
    body <- CompilationAstVir.validate_function cs fuel ast f ;;
    c <- lower_contract cs fuel f (CompilationAstVir.validated_body body) ;;
    name <- field "VFunction" WireField.VFunction.symbol_usr f ;; s <- bytes name ;;
    if String.eqb s EmptyString then None else Some (Some (FunctionBinding f c))
  | _ => None end.
Fixpoint build_functions cs fuel ast fs : option (list function_binding) :=
  match fs with [] => Some []
  | f::rest => b <- build_function cs fuel ast f ;; bs <- build_functions cs fuel ast rest ;;
    Some (match b with Some x => x::bs | None => bs end) end.
Definition build_law cs fuel d := name <- field "VLaw" WireField.VLaw.name d ;; s <- bytes name ;;
  p <- CompilationScalarSpecification.law_proposition cs fuel d ;; Some (Claim LawClaim s p).
(* A proof of a Law claims that Law, found by the symbol the proof names. *)
Definition stated_proposition cs fuel rows laws d := match field "VProof" WireField.VProof.law d with
  | Some (DSome _) => law <- CompilationClauseAgreement.proves_law fuel rows laws d ;;
      CompilationScalarSpecification.law_proposition cs fuel law
  | _ => CompilationScalarSpecification.proof_proposition cs fuel d end.
Definition build_proof cs fuel rows laws d := name <- field "VProof" WireField.VProof.name d ;; s <- bytes name ;;
  p <- stated_proposition cs fuel rows laws d ;; Some (Claim WrittenClaim s p).
Record obligations := Obligations { functions : list function_binding; declarations : list claim }.
Definition claims o := declarations o ++ flat_map binding_claims (functions o).
Definition independently_owed fuel snapshot : option obligations :=
  ast <- field "Compilation" WireField.Compilation.resolved_ast snapshot ;; m <- field "Compilation" WireField.Compilation.f_module snapshot ;;
  match fields "VModule" m with
  | Some [DList fs;DList laws;DList [];DList proofs;DList []] =>
    rows <- CompilationCoverage.get_list "Compilation" WireField.Compilation.law_probes snapshot ;;
    bs <- build_functions (CompilationAstVir.callees fuel ast m) fuel ast fs ;;
    ls <- decode_list (build_law (CompilationAstVir.callees fuel ast m) fuel) laws ;;
    ps <- decode_list (build_proof (CompilationAstVir.callees fuel ast m) fuel rows laws) proofs ;; Some (Obligations bs (ls++ps))
  | _ => None end.
Definition compatible_proof goal row := match row with
  | ReplayObligation _ [] p (ReplayProof e) => if prop_eqb p goal then Some e else None
  | _ => None end.
Fixpoint existing_proof goal rows := match rows with
  | [] => None
  | r::rs => match compatible_proof goal r with Some e => Some e | None => existing_proof goal rs end end.
Definition check_claim C rows c supplied :=
  let goal := proposition c in
  match supplied with
  | Some proof => replay_execution_check C goal proof
  | None => match existing_proof goal rows with
    | Some proof => replay_execution_check C goal proof
    | None => false end end.
Fixpoint check_claims C rows cs supplied := match cs,supplied with
  | [],[] => true
  | c::rest,e::es => check_claim C rows c e && check_claims C rows rest es
  | _,_ => false end.
Definition proof_inputs fuel (goals : list claim) extra : option (list (option (evid certificate))) :=
  match extra with
  | [] => Some (map (fun _ => None) goals)
  | _ => list_of (optional (CompilationKernelDecode.decode_evidence fuel)) (DList extra)
  end.
Record certification := Certification {
  checked_obligations : obligations;
  checked_replay : replay_document;
  checked_inputs : list (option (evid certificate))
}.
Definition validate fuel snapshot extra : option certification :=
  typed <- CompilationTypedAdmission.admit_Compilation fuel snapshot ;;
  if N.eqb (Compilation_version typed) CompilationSnapshotSchema.wire_version && CompilationResolvedTranslation.check_bodies fuel snapshot &&
     CompilationClauseAgreement.check_clauses fuel snapshot && CompilationDescriptions.check_descriptions fuel snapshot then
    validated <- CompilationValidatedUnit.checked_unit fuel snapshot ;;
    owed <- independently_owed fuel snapshot ;;
    docs <- CompilationReplay.reconstruct fuel snapshot ;;
    supplied <- proof_inputs fuel (claims owed) extra ;;
    let actual := snd docs in
    match actual with ReplayDocument k c ds rows =>
      C <- replay_execution_prepare k c ds ;;
      if check_claims C rows (claims owed) supplied then Some (Certification owed actual supplied) else None
    end
  else None.
(* Conversion must not reduce a physical checker execution. *)
Local Opaque replay_execution_check replay_execution_prepare.
Theorem checked_claim_sound : forall C (M : model C) rows c supplied,
  check_claim C rows c supplied = true -> holds (m_carrier C M) (m_interp C M) [] (proposition c).
Proof.
  intros C M rows c [e|] H; unfold check_claim in H.
  - exact (replay_execution_check_sound C M _ _ H).
  - destruct (existing_proof (proposition c) rows) as [e|]; [|discriminate].
    exact (replay_execution_check_sound C M _ _ H).
Qed.
Theorem checked_claims_every : forall C (M : model C) rows cs supplied c,
  check_claims C rows cs supplied = true -> In c cs -> holds (m_carrier C M) (m_interp C M) [] (proposition c).
Proof.
  intros C M rows cs. induction cs as [|x cs IH]; intros [|e es] c E B; simpl in *; try discriminate; try contradiction.
  apply andb_true_iff in E as [X R]. destruct B as [<-|B].
  - eapply checked_claim_sound; eauto.
  - eapply IH; eauto.
Qed.
Theorem checked_claims_length : forall C rows cs supplied,
  check_claims C rows cs supplied = true -> List.length cs = List.length supplied.
Proof.
  intros C rows cs. induction cs as [|c cs IH]; intros [|e es] E; simpl in *; try discriminate; auto.
  apply andb_true_iff in E as [_ R]. f_equal. eauto.
Qed.
Theorem validate_exact : forall fuel snapshot extra result,
  validate fuel snapshot extra = Some result ->
  exists typed bs statuses expected k c ds rows C,
    CompilationTypedAdmission.admit_Compilation fuel snapshot = Some typed /\
    Compilation_version typed = CompilationSnapshotSchema.wire_version /\ CompilationResolvedTranslation.check_bodies fuel snapshot = true /\
    CompilationClauseAgreement.check_clauses fuel snapshot = true /\ CompilationDescriptions.check_descriptions fuel snapshot = true /\
    CompilationValidatedUnit.checked_unit fuel snapshot = Some (bs,statuses) /\
    independently_owed fuel snapshot = Some (checked_obligations result) /\
    CompilationReplay.reconstruct fuel snapshot = Some (expected,ReplayDocument k c ds rows) /\
    checked_replay result = ReplayDocument k c ds rows /\ replay_execution_prepare k c ds = Some C /\
    proof_inputs fuel (claims (checked_obligations result)) extra = Some (checked_inputs result) /\
    check_claims C rows (claims (checked_obligations result)) (checked_inputs result) = true.
Proof.
  intros fuel snapshot extra result E. unfold validate,RefinementWire.bind in E.
  destruct (CompilationTypedAdmission.admit_Compilation fuel snapshot) as [t|] eqn:T; [|discriminate].
  destruct (N.eqb (Compilation_version t) CompilationSnapshotSchema.wire_version && CompilationResolvedTranslation.check_bodies fuel snapshot &&
    CompilationClauseAgreement.check_clauses fuel snapshot && CompilationDescriptions.check_descriptions fuel snapshot) eqn:B; [|discriminate].
  apply andb_true_iff in B as [B Descriptions]. apply andb_true_iff in B as [B Clauses]. apply andb_true_iff in B as [V R]. apply N.eqb_eq in V.
  destruct (CompilationValidatedUnit.checked_unit fuel snapshot) as [[bs statuses]|] eqn:S; [|discriminate].
  destruct (independently_owed fuel snapshot) as [o|] eqn:O; [|discriminate].
  destruct (CompilationReplay.reconstruct fuel snapshot) as [[expected [k c ds rows]]|] eqn:D; [|discriminate].
  destruct (proof_inputs fuel (claims o) extra) as [es|] eqn:Es; [|discriminate].
  cbn in E. destruct (replay_execution_prepare k c ds) as [C|] eqn:C'; [|discriminate].
  destruct (check_claims C rows (claims o) es) eqn:Check; [|discriminate].
  inversion E; subst. simpl.
  exists t,bs,statuses,expected,k,c,ds,rows,C. repeat split; try assumption; reflexivity.
Qed.
Theorem certified_all_claims : forall fuel snapshot extra result k c ds rows C (M : model C) goal,
  validate fuel snapshot extra = Some result -> checked_replay result = ReplayDocument k c ds rows ->
  replay_execution_prepare k c ds = Some C -> In goal (claims (checked_obligations result)) ->
  holds (m_carrier C M) (m_interp C M) [] (proposition goal).
Proof.
  intros fuel snapshot extra result k c ds rows C M goal E D P I.
  apply validate_exact in E as [typed [bs [status [expected [k' [c' [ds' [rows' [C' [_ [_ [_ [_ [_ [_ [_ [_ [D' [P' [_ Check]]]]]]]]]]]]]]]]]]]].
  rewrite D in D'. inversion D'; subst. rewrite P in P'. inversion P'; subst.
  eapply checked_claims_every; eauto.
Qed.
Theorem build_functions_member : forall cs fuel ast fs bs f,
  build_functions cs fuel ast fs = Some bs -> In f fs ->
  exists b, build_function cs fuel ast f = Some b /\ (forall x, b = Some x -> In x bs).
Proof.
  intros cs fuel ast fs. induction fs as [|f fs IH]; intros bs g E I; [contradiction|].
  cbn [build_functions RefinementWire.bind] in E. destruct (build_function cs fuel ast f) as [b|] eqn:B; [|discriminate].
  destruct (build_functions cs fuel ast fs) as [rest|] eqn:R; [|discriminate]. inversion E; subst bs.
  destruct I as [<-|I].
  - exists b. split; [exact B|]. intros x ->. simpl; auto.
  - assert (H : exists x, build_function cs fuel ast g = Some x /\ (forall y, x = Some y -> In y rest)) by (eapply IH; eauto).
    destruct H as [x [X Y]]. exists x. split; [exact X|]. intros y E'. destruct b; simpl; auto.
Qed.
Theorem build_function_binding_exact : forall cs fuel ast f b,
  build_function cs fuel ast f = Some (Some b) ->
  source_function b = f /\ exists validated name,
  CompilationAstVir.validate_function cs fuel ast f = Some validated /\
  lower_contract cs fuel f (CompilationAstVir.validated_body validated) = Some (binding_model b) /\
  field "VFunction" WireField.VFunction.symbol_usr f = Some name /\ exists s, bytes name = Some s /\ s <> EmptyString.
Proof.
  intros cs fuel ast f b E. unfold build_function,RefinementWire.bind in E.
  destruct (field "VFunction" WireField.VFunction.contract f) as [d|] eqn:D; [|discriminate]. destruct d; try discriminate.
  destruct (CompilationAstVir.validate_function cs fuel ast f) as [v|] eqn:V; [|discriminate].
  destruct (lower_contract cs fuel f (CompilationAstVir.validated_body v)) as [c|] eqn:C; [|discriminate].
  destruct (field "VFunction" WireField.VFunction.symbol_usr f) as [name|] eqn:N; [|discriminate]. destruct (bytes name) as [s|] eqn:S; [|discriminate].
  destruct (String.eqb s EmptyString) eqn:B; [|inversion E; subst].
  - discriminate.
  - apply String.eqb_neq in B. simpl. eauto 10.
Qed.
Theorem build_functions_origin : forall cs fuel ast fs bs b,
  build_functions cs fuel ast fs = Some bs -> In b bs ->
  In (source_function b) fs /\ build_function cs fuel ast (source_function b) = Some (Some b).
Proof.
  intros cs fuel ast fs. induction fs as [|f fs IH]; intros bs b E I; cbn [build_functions RefinementWire.bind] in E.
  - inversion E; subst; contradiction.
  - destruct (build_function cs fuel ast f) as [[x|]|] eqn:X; [| |discriminate];
      destruct (build_functions cs fuel ast fs) as [rest|] eqn:R; [|discriminate| |discriminate]; inversion E; subst bs.
    + simpl in I. destruct I as [<-|I].
      * pose proof (build_function_binding_exact _ _ _ _ _ X) as [S _]. rewrite S. simpl; auto.
      * assert (H : In (source_function b) fs /\ build_function cs fuel ast (source_function b) = Some (Some b)) by (eapply IH; eauto). simpl; tauto.
    + assert (H : In (source_function b) fs /\ build_function cs fuel ast (source_function b) = Some (Some b)) by (eapply IH; eauto). simpl; tauto.
Qed.
Theorem every_contract_covered : forall cs fuel ast fs bs f c,
  build_functions cs fuel ast fs = Some bs -> In f fs -> field "VFunction" WireField.VFunction.contract f = Some (DSome c) ->
  exists b, In b bs /\ source_function b = f /\ build_function cs fuel ast f = Some (Some b).
Proof.
  intros cs fuel ast fs bs f c E I C. destruct (build_functions_member _ _ _ _ _ _ E I) as [[b|] [B InB]].
  - exists b. split; [apply InB; reflexivity|]. split; [apply (proj1 (build_function_binding_exact _ _ _ _ _ B))|exact B].
  - unfold build_function,RefinementWire.bind in B. rewrite C in B.
    repeat match type of B with context[match ?v with Some _ => _ | None => _ end] => destruct v eqn:?; try discriminate B end.
    destruct (String.eqb _ _); discriminate B.
Qed.
Theorem binding_requirements : forall cs fuel ast f b,
  build_function cs fuel ast f = Some (Some b) -> exists name,
  binding_claims b = [Claim DefinednessClaim name (definedness_goal (binding_model b));Claim ResultClaim name (postcondition_goal (binding_model b))].
Proof.
  intros. apply build_function_binding_exact in H as [S [v [n [_ [_ [N [name [B _]]]]]]]].
  unfold binding_claims. rewrite S,N,B. eauto.
Qed.
Theorem independently_owed_exact : forall fuel snapshot o,
  independently_owed fuel snapshot = Some o -> exists ast m fs laws proofs rows ls ps,
  field "Compilation" WireField.Compilation.resolved_ast snapshot = Some ast /\ field "Compilation" WireField.Compilation.f_module snapshot = Some m /\
  m = DRecord "VModule" [DList fs;DList laws;DList [];DList proofs;DList []] /\
  build_functions (CompilationAstVir.callees fuel ast m) fuel ast fs = Some (functions o) /\
  decode_list (build_law (CompilationAstVir.callees fuel ast m) fuel) laws = Some ls /\
  decode_list (build_proof (CompilationAstVir.callees fuel ast m) fuel rows laws) proofs = Some ps /\
  declarations o = ls++ps.
Proof.
  intros fuel snapshot o E. unfold independently_owed,RefinementWire.bind in E.
  destruct (field "Compilation" WireField.Compilation.resolved_ast snapshot) as [ast|] eqn:A; [|discriminate].
  destruct (field "Compilation" WireField.Compilation.f_module snapshot) as [m|] eqn:M; [|discriminate].
  destruct (fields "VModule" m) as [xs|] eqn:F; [|discriminate]. apply fields_exact in F. subst m.
  destruct xs as [|a [|b [|c [|d [|e [|more rest]]]]]]; try discriminate E;
    try solve [repeat match type of E with context[match ?v with _ => _ end] => destruct v; try discriminate E end].
  destruct a as [|fs| | | | | |]; try discriminate E. destruct b as [|laws| | | | | |]; try discriminate E.
  destruct c as [|mem| | | | | |]; try discriminate E. destruct mem; try discriminate E.
  destruct d as [|proofs| | | | | |]; try discriminate E. destruct e as [|refs| | | | | |]; try discriminate E. destruct refs; try discriminate E.
  destruct (CompilationCoverage.get_list "Compilation" WireField.Compilation.law_probes snapshot) as [rows|]; [|discriminate].
  destruct (build_functions (CompilationAstVir.callees fuel ast (DRecord "VModule" [DList fs;DList laws;DList [];DList proofs;DList []])) fuel ast fs) as [bs|] eqn:B; [|discriminate].
  destruct (decode_list (build_law (CompilationAstVir.callees fuel ast (DRecord "VModule" [DList fs;DList laws;DList [];DList proofs;DList []])) fuel) laws) as [ls|] eqn:L; [|discriminate].
  destruct (decode_list (build_proof (CompilationAstVir.callees fuel ast (DRecord "VModule" [DList fs;DList laws;DList [];DList proofs;DList []])) fuel rows laws) proofs) as [ps|] eqn:P; [|discriminate]. inversion E; subst.
  exists ast,(DRecord "VModule" [DList fs;DList laws;DList [];DList proofs;DList []]),fs,laws,proofs,rows,ls,ps.
  repeat split; assumption.
Qed.
Theorem every_law_covered : forall fuel snapshot o ast m fs laws proofs law,
  independently_owed fuel snapshot = Some o -> field "Compilation" WireField.Compilation.resolved_ast snapshot = Some ast ->
  field "Compilation" WireField.Compilation.f_module snapshot = Some m -> m = DRecord "VModule" [DList fs;DList laws;DList [];DList proofs;DList []] ->
  In law laws -> exists c, build_law (CompilationAstVir.callees fuel ast m) fuel law = Some c /\ In c (claims o).
Proof.
  intros fuel snapshot o ast m fs laws proofs law E A M Shape I.
  apply independently_owed_exact in E as [a [v [fs' [ls' [ps' [rows [ls [ps [Ast [V [D [_ [L [_ C]]]]]]]]]]]]]].
  rewrite A in Ast. inversion Ast; subst a. rewrite M in V. injection V as V. destruct V.
  rewrite Shape in D. inversion D; subst fs' ls' ps'.
  apply In_nth_error in I as [i I]. destruct (decode_list_lookup _ _ _ _ _ _ L I) as [g [G B]].
  exists g. split; [exact B|]. unfold claims. rewrite C. apply in_or_app. left. apply in_or_app. left. eapply nth_error_In; eauto.
Qed.
Theorem certified_contract_semantics : forall fuel snapshot extra result k c ds rows C (M : model C) b xs,
  validate fuel snapshot extra = Some result -> checked_replay result = ReplayDocument k c ds rows ->
  replay_execution_prepare k c ds = Some C -> In b (functions (checked_obligations result)) ->
  CompilationVirScalar.args_valid (CompilationVirScalar.argument_types (contract_body (binding_model b))) xs = true ->
  holds (m_carrier C M) (m_interp C M) (CompilationScalarConditions.rho_of (m_carrier C M) xs) (contract_pre (binding_model b)) ->
  exists unit m ast v, field "Compilation" WireField.Compilation.resolved_ast snapshot = Some unit /\
    field "Compilation" WireField.Compilation.f_module snapshot = Some m /\
    CompilationAstVir.eval_ast_function (CompilationAstVir.callees fuel unit m) fuel ast xs = Some v /\
    CompilationAstVir.eval_vir_function (CompilationAstVir.callees fuel unit m) fuel (source_function b) xs = Some v /\
    holds (m_carrier C M) (m_interp C M) (CompilationScalarConditions.rho_of (m_carrier C M) (xs++[v])) (contract_post (binding_model b)).
Proof.
  intros fuel snapshot extra result k c ds rows C M b xs E D P B A Pre.
  pose proof E as Exact. apply validate_exact in Exact as [typed [bs [status [expected [k' [c' [ds' [rows' [C' [_ [_ [_ [_ [_ [_ [O _]]]]]]]]]]]]]]]].
  apply independently_owed_exact in O as [unit [m [fs [laws [proofs [rows_ [ls [ps [Unit [Module_ [_ [F _]]]]]]]]]]]].
  destruct (build_functions_origin _ _ _ _ _ _ F B) as [_ Build].
  pose proof (binding_requirements _ _ _ _ _ Build) as [name Names].
  assert (G : holds (m_carrier C M) (m_interp C M) [] (definedness_goal (binding_model b))).
  { eapply (certified_all_claims fuel snapshot extra result k c ds rows C M (Claim DefinednessClaim name (definedness_goal (binding_model b)))); eauto.
    unfold claims. apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|]. rewrite Names. simpl; auto. }
  assert (Post : holds (m_carrier C M) (m_interp C M) [] (postcondition_goal (binding_model b))).
  { eapply (certified_all_claims fuel snapshot extra result k c ds rows C M (Claim ResultClaim name (postcondition_goal (binding_model b)))); eauto.
    unfold claims. apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|]. rewrite Names. simpl; auto. }
  apply build_function_binding_exact in Build as [_ [validated [n [V [L _]]]]].
  apply lower_contract_exact in L as [Body [Valid [Symbol _]]].
  assert (Sym : CompilationScalarConditions.symbolize (CompilationVirScalar.argument_types (contract_body (binding_model b)))
      (CompilationVirScalar.body_expr (contract_body (binding_model b))) = Some (contract_symbol (binding_model b))) by now rewrite Body.
  destruct (semantic_contract (m_carrier C M) (m_interp C M) _ _ Valid Sym A G Post Pre) as [v [Run [_ Q]]].
  apply CompilationAstVir.validated_function_origin in V as [ast [_ [Ast Vir]]].
  exists unit,m,ast,v. split; [exact Unit|]. split; [exact Module_|]. unfold CompilationAstVir.eval_ast_function,CompilationAstVir.eval_vir_function,RefinementWire.bind.
  rewrite Ast,Vir,<- Body. auto.
Qed.
End CompilationCertification.
