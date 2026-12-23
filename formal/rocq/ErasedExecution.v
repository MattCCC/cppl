(* SPEC: ERASE-005, ERASE-011, ERASE-012, ERASE-016. Compare the two
   independently resolved programs, not just two renderings of one AST.
   The same scalar interpretation is applied to both, including refusal.
   There is no fallback for a body outside that interpretation. *)
From Stdlib Require Import List String Bool Arith NArith.
From CppL Require Import Syntax Semantics Checker Linear EvidenceReplay ReplayExecution
  RefinementWire RefinementWireEquality CompilationSnapshotSchema CompilationTypedAdmission
  CompilationCoverage CompilationAbiTrust CompilationValidationEntry CompilationCertification
  CompilationVirScalar CompilationAstVir CompilationScalarConditions CompilationScalarContracts
  CompilationErasure ErasureUnit ErasureCorrespondence ErasureReplay.
Import ListNotations RefinementWire CompilationErasure ErasureUnit CompilationAstVir
  CompilationCertification CompilationScalarContracts.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Notation "x <- a ;; b" := (RefinementWire.bind a (fun x => b))
  (at level 100, a at next level, right associativity).
Module ErasedExecution.
Module F := CompilationSnapshotSchema.Field.
Module Abi := CompilationAbiTrust.
Module Entry := CompilationValidationEntry.

Definition span_dec : forall x y : span, {x=y}+{x<>y}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition lowering_dec : forall x y : lowering, {x=y}+{x<>y}.
Proof. decide equality; [apply list_eq_dec,N.eq_dec|apply span_dec]. Defined.
Definition plan_dec : forall x y : plan, {x=y}+{x<>y}.
Proof. decide equality; apply list_eq_dec; first [apply span_dec|apply lowering_dec]. Defined.

(* Bind the two observations, including the complete masks and canonical
   lowerings. Path identity, byte equality and target equality are separate. *)
Definition bound_projection snapshot wire :=
  match field "Compilation" F.Compilation.source_path snapshot,
        field "Compilation" F.Compilation.source snapshot,
        field "Compilation" F.Compilation.runtime snapshot,
        field "Compilation" F.Compilation.erasure_plan snapshot with
  | Some file,Some source,Some emitted,Some metadata =>
    match bytes file,raw_bytes source,raw_bytes emitted,decode_plan metadata with
    | Some path,Some xs,Some ys,Some p =>
      match decode_unit path wire with
      | Some (a,b,q,_) => byte_equal xs a && byte_equal ys b &&
          (if plan_dec p q then true else false) && checked_source q a b
      | _ => false end
    | _,_,_,_ => false end
  | _,_,_,_ => false end.

Theorem bound_projection_exact : forall snapshot wire,
  bound_projection snapshot wire = true ->
  exists file source emitted metadata path xs ys p rs,
    field "Compilation" F.Compilation.source_path snapshot = Some file /\ bytes file = Some path /\
    field "Compilation" F.Compilation.source snapshot = Some source /\ raw_bytes source = Some xs /\
    field "Compilation" F.Compilation.runtime snapshot = Some emitted /\ raw_bytes emitted = Some ys /\
    field "Compilation" F.Compilation.erasure_plan snapshot = Some metadata /\ decode_plan metadata = Some p /\
    decode_unit path wire = Some (xs,ys,p,rs) /\ check_unit path wire = true.
Proof.
  intros snapshot wire E. unfold bound_projection in E.
  destruct (field "Compilation" F.Compilation.source_path snapshot) as [file|]; [|discriminate].
  destruct (field "Compilation" F.Compilation.source snapshot) as [source|]; [|discriminate].
  destruct (field "Compilation" F.Compilation.runtime snapshot) as [emitted|]; [|discriminate].
  destruct (field "Compilation" F.Compilation.erasure_plan snapshot) as [metadata|]; [|discriminate].
  destruct (bytes file) as [path|] eqn:Path; [|discriminate].
  destruct (raw_bytes source) as [xs|] eqn:X; [|discriminate].
  destruct (raw_bytes emitted) as [ys|] eqn:Y; [|discriminate].
  destruct (decode_plan metadata) as [p|] eqn:P; [|discriminate].
  destruct (decode_unit path wire) as [[[[a b] q] rs]|] eqn:U; [|discriminate].
  apply andb_true_iff in E as [E C]. apply andb_true_iff in E as [E Same].
  apply andb_true_iff in E as [A B]. apply byte_equal_sound in A,B.
  destruct (plan_dec p q) as [D|D]; [|discriminate]. subst a b q.
  exists file,source,emitted,metadata,path,xs,ys,p,rs.
  repeat split; try assumption. unfold check_unit. now rewrite U.
Qed.

(* The erased AST builds its own callee table. Comparing only the caller
   with the analysis table would miss a changed body in a reachable callee. *)
Definition body_agrees fuel before after m f :=
  match find_ast fuel before f,find_ast fuel after f with
  | Some a,Some b =>
    match validate_bodies (callees fuel before m) fuel a f,
          ast_body (callees fuel after m) fuel b with
    | Some x,Some y => if body_dec x y then true else false
    | _,_ => false end
  | _,_ => false end.

Theorem body_agrees_execution : forall fuel before after m f,
  body_agrees fuel before after m f = true ->
  exists a b, find_ast fuel before f = Some a /\ find_ast fuel after f = Some b /\
    forall xs, eval_ast_function (callees fuel before m) fuel a xs =
                eval_ast_function (callees fuel after m) fuel b xs /\
               eval_vir_function (callees fuel before m) fuel f xs =
                eval_ast_function (callees fuel after m) fuel b xs.
Proof.
  intros fuel before after m f E. unfold body_agrees in E.
  destruct (find_ast fuel before f) as [a|]; [|discriminate].
  destruct (find_ast fuel after f) as [b|]; [|discriminate].
  destruct (validate_bodies _ _ _ _) as [x|] eqn:V; [|discriminate].
  destruct (ast_body _ _ _) as [y|] eqn:B; [|discriminate].
  destruct (body_dec x y) as [->|N]; [|discriminate].
  apply validate_bodies_exact in V as [A F'].
  exists a,b. split; [reflexivity|]. split; [reflexivity|]. intro xs.
  unfold eval_ast_function,eval_vir_function. rewrite A,F',B. split; reflexivity.
Qed.

(* Pure helpers can occur in specifications without having contracts of
   their own. Cover their bodies even when no executable call reaches them. *)
Definition runtime_inventory fuel before after m actual :=
  match CompilationCoverage.get_list "VModule" F.VModule.functions m with
  | Some all =>
      CompilationCoverage.bijective_match (symbol_matches fuel) all actual &&
      forallb (body_agrees fuel before after m) all
  | None => false end.

Theorem module_execution : forall fuel before after m actual all f,
  runtime_inventory fuel before after m actual = true ->
  CompilationCoverage.get_list "VModule" F.VModule.functions m = Some all -> In f all ->
  exists a b, find_ast fuel before f = Some a /\ find_ast fuel after f = Some b /\
    forall xs, eval_ast_function (callees fuel before m) fuel a xs =
                eval_ast_function (callees fuel after m) fuel b xs /\
               eval_vir_function (callees fuel before m) fuel f xs =
                eval_ast_function (callees fuel after m) fuel b xs.
Proof.
  intros fuel before after m actual all f E A I. unfold runtime_inventory in E.
  rewrite A in E. apply andb_true_iff in E as [_ G]. apply body_agrees_execution.
  now apply forallb_forall with (x:=f) in G.
Qed.

Definition program_agrees fuel snapshot result after :=
  let fs := map source_function (functions (checked_obligations result)) in
  match field "Compilation" F.Compilation.resolved_ast snapshot,
        field "Compilation" F.Compilation.f_module snapshot,
        CompilationCoverage.get_list "Compilation" F.Compilation.abi snapshot,
        CompilationCoverage.get_list "CTranslationUnit" F.CTranslationUnit.functions after with
  | Some before,Some m,Some pairs,Some actual =>
    nonempty fs && Abi.check_target fuel snapshot after && Abi.analysis_abi_bound fuel after pairs &&
    runtime_inventory fuel before after m actual &&
    forallb (body_agrees fuel before after m) fs
  | _,_,_,_ => false end.

(* The record of one erased unit with the syntax tree of its emitted text.
   Both carry version 2, since both hold the unit's recipes. *)
Definition execution_input capture :=
  match capture with
  | DRecord "ErasedExecution" [DNat 2%N;file;source;runtime;proofs;directives;recipes;after] =>
    let wire := DRecord "ErasureUnit" [DNat 2%N;file;source;runtime;proofs;directives;recipes] in
    Some (wire,after)
  | _ => None end.

Definition check_pair fuel d capture :=
  input <- Entry.certification_input d ;;
  let '(snapshot,extra) := input in
  result <- validate fuel snapshot extra ;;
  pair <- execution_input capture ;;
  let '(wire,after) := pair in
  typed <- CompilationTypedAdmission.admit_CTranslationUnit fuel after ;;
  if bound_projection snapshot wire && program_agrees fuel snapshot result after
  then Some (snapshot,result,wire,after) else None.

Definition certify_erasure fuel d capture :=
  answer <- check_pair fuel d capture ;;
  let '(_,result,_,_) := answer in
  Some (List.length (claims (checked_obligations result)),
        List.length (functions (checked_obligations result))).

Theorem checked_program : forall fuel d capture snapshot result wire after,
  check_pair fuel d capture = Some (snapshot,result,wire,after) ->
  exists extra, Entry.certification_input d = Some (snapshot,extra) /\
    validate fuel snapshot extra = Some result /\ bound_projection snapshot wire = true /\
    program_agrees fuel snapshot result after = true.
Proof.
  intros fuel d capture snapshot result wire after E. unfold check_pair in E.
  destruct (Entry.certification_input d) as [[s extra]|] eqn:I; [|discriminate].
  cbn [RefinementWire.bind] in E.
  destruct (validate fuel s extra) as [r|] eqn:V; [|discriminate].
  cbn [RefinementWire.bind] in E.
  destruct (execution_input capture) as [[w rt]|] eqn:Dec; [|discriminate].
  unfold RefinementWire.bind in E.
  destruct (CompilationTypedAdmission.admit_CTranslationUnit _ _) as [typed|]; [|discriminate].
  destruct (_ && _) eqn:T in E; [|discriminate].
  inversion E; subst. apply andb_true_iff in T. exists extra. auto.
Qed.

(* The extracted success report is tied to both checks on the same input.
   The counts describe the certified obligations, including only contracted
   functions. The runtime inventory also covers their pure helpers. *)
Theorem certify_erasure_exact : forall fuel d capture n count,
  certify_erasure fuel d capture = Some (n,count) ->
  Entry.certify fuel d = Some (n,count) /\
  exists snapshot result wire after,
    check_pair fuel d capture = Some (snapshot,result,wire,after) /\
    n = List.length (claims (checked_obligations result)) /\
    count = List.length (functions (checked_obligations result)).
Proof.
  intros fuel d capture n count E. unfold certify_erasure, RefinementWire.bind in E.
  destruct (check_pair fuel d capture) as [[[[s r] w] a]|] eqn:C; [|discriminate].
  inversion E; subst. split.
  - destruct (checked_program _ _ _ _ _ _ _ C) as [extra [I [V _]]].
    unfold Entry.certify, RefinementWire.bind. rewrite I. cbn [fst snd]. now rewrite V.
  - exists s,r,w,a. auto.
Qed.

Theorem executed_erasure : forall fuel d capture snapshot result wire after binding,
  check_pair fuel d capture = Some (snapshot,result,wire,after) ->
  In binding (functions (checked_obligations result)) ->
  exists before m a b,
    field "Compilation" F.Compilation.resolved_ast snapshot = Some before /\
    field "Compilation" F.Compilation.f_module snapshot = Some m /\
    find_ast fuel before (source_function binding) = Some a /\
    find_ast fuel after (source_function binding) = Some b /\
    Abi.check_target fuel snapshot after = true /\
    forall xs, eval_ast_function (callees fuel before m) fuel a xs =
                eval_ast_function (callees fuel after m) fuel b xs /\
               eval_vir_function (callees fuel before m) fuel (source_function binding) xs =
                eval_ast_function (callees fuel after m) fuel b xs.
Proof.
  intros fuel d capture snapshot result wire after binding E I.
  apply checked_program in E as [extra [_ [_ [_ G]]]]. unfold program_agrees in G.
  destruct (field "Compilation" F.Compilation.resolved_ast snapshot) as [before|]; [|discriminate].
  destruct (field "Compilation" F.Compilation.f_module snapshot) as [m|]; [|discriminate].
  destruct (CompilationCoverage.get_list "Compilation" _ snapshot); [|discriminate].
  destruct (CompilationCoverage.get_list "CTranslationUnit" _ after); [|discriminate].
  apply andb_true_iff in G as [G Rows]. apply andb_true_iff in G as [G _].
  apply andb_true_iff in G as [G _]. apply andb_true_iff in G as [_ Target].
  apply forallb_forall with (x:=source_function binding) in Rows; [|now apply in_map].
  apply body_agrees_execution in Rows as [a [b [A [B Run]]]].
  exists before,m,a,b. split; [reflexivity|]. split; [reflexivity|]. auto.
Qed.

Theorem erased_contract : forall fuel d capture snapshot result wire after k c ds rows C (M : model C) b xs,
  check_pair fuel d capture = Some (snapshot,result,wire,after) ->
  checked_replay result = ReplayDocument k c ds rows ->
  replay_execution_prepare k c ds = Some C -> In b (functions (checked_obligations result)) ->
  CompilationVirScalar.args_valid (CompilationVirScalar.argument_types (contract_body (binding_model b))) xs = true ->
  holds (m_carrier C M) (m_interp C M) (CompilationScalarConditions.rho_of (m_carrier C M) xs) (contract_pre (binding_model b)) ->
  exists m ast v, field "Compilation" F.Compilation.f_module snapshot = Some m /\
    find_ast fuel after (source_function b) = Some ast /\
    eval_ast_function (callees fuel after m) fuel ast xs = Some v /\
    holds (m_carrier C M) (m_interp C M) (CompilationScalarConditions.rho_of (m_carrier C M) (xs++[v])) (contract_post (binding_model b)).
Proof.
  intros fuel d capture snapshot result wire after k c ds rows C M b xs E D P I A Pre.
  destruct (executed_erasure _ _ _ _ _ _ _ _ E I) as [before [m [a [ast [B [F' [_ [At [_ Run]]]]]]]]].
  apply checked_program in E as [extra [_ [V _]]].
  destruct (certified_contract_semantics _ _ _ _ _ _ _ _ _ M _ _ V D P I A Pre)
    as [unit [m' [f [v [U [Module' [_ [Vir Post]]]]]]]].
  rewrite B in U. inversion U; subst unit. rewrite F' in Module'. inversion Module'; subst m'.
  rewrite (proj2 (Run xs)) in Vir. exists m,ast,v. auto.
Qed.
End ErasedExecution.
