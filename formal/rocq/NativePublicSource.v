(* Executable statement semantics for the public entry of kernel/src/check.cpp.
   Parse the restricted source grammar into ordered statements.  The concrete
   control flow is interpreted here; the recursive calls use the existing
   checker-frame and owned-tree operations.  The recursive callees' C++
   correspondence and physical destructor/allocator semantics remain separate
   proof obligations.  The parser does not accept arbitrary C++ syntax. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Normalize
  Linear KernelFuel NativeBudget NativeExecution NativeContainers
  NativeCheckerFrames NativeConfiguredCheck NativeAcceptance NativeRecursiveValue
  NativeRecursiveLifetime NativeLayoutInjectivity NativeBoxSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Inductive public_stmt :=
| PublicDepthGuard | PublicLocals | PublicValidate | PublicClear
| PublicAssumptions | PublicCheck | PublicReturn.
Definition public_stmt_eq_dec : forall x y : public_stmt, {x=y}+{x<>y}.
Proof. decide equality. Defined.

Definition public_statements := [PublicDepthGuard; PublicLocals; PublicValidate;
  PublicClear; PublicAssumptions; PublicCheck; PublicReturn].
Definition public_header : list string := [
  "std::expected<Acceptance, Rejection> check(const Context& context, const Proposition& proposition,";
  "                                           const ProofTerm& proof, const CoreLimits& limits) try {"].
Definition public_handler : list string := [
  "} catch (const SubstitutionOverflow&) {";
  "    return reject(RejectionKind::MalformedProofTerm, ""substitution index or binder depth overflows"");";
  "} catch (const InvalidBoxAccess&) {";
  "    return reject(RejectionKind::MalformedProofTerm, ""empty recursive kernel value"");";
  "}"].
Definition public_stmt_lines (s : public_stmt) : list string :=
  match s with
  | PublicDepthGuard => [
      "    if (limits.max_term_depth == std::numeric_limits<std::uint32_t>::max()) {";
      "        return reject(RejectionKind::CoreFailure, ""depth limit leaves no room for a checked successor"");";
      "    }"]
  | PublicLocals => ["    FrameBuffer<Type> locals;"]
  | PublicValidate => ["";
      "    if (auto well_formed = validate_proposition(context, locals, proposition, limits, 0); !well_formed) {";
      "        return std::unexpected(well_formed.error());";
      "    }"]
  | PublicClear => ["";
      "    // Nothing is assumed to begin with. Every premise a proof uses has to have";
      "    // been introduced by the proof itself.";
      "    locals.clear();"]
  | PublicAssumptions => ["    FrameBuffer<Assumption> assumptions;"]
  | PublicCheck => [
      "    if (auto checked = check_under(context, locals, assumptions, proposition, proof, limits, 0); !checked) {";
      "        return std::unexpected(checked.error());";
      "    }"]
  | PublicReturn => [""; "    return Acceptance{context, proposition};"]
  end.

Fixpoint public_consume (prefix src : list string) : option (list string) :=
  match prefix,src with
  | [],_ => Some src
  | x::xs,y::ys => if String.eqb x y then public_consume xs ys else None
  | _,[] => None end.
Lemma public_consume_exact : forall prefix src rest,
  public_consume prefix src = Some rest -> src = prefix ++ rest.
Proof.
  induction prefix as [|x xs IH]; intros src rest E.
  - simpl in E. now inversion E.
  - destruct src as [|y ys]; [discriminate|]. simpl in E.
    destruct (String.eqb x y) eqn:B; [|discriminate].
    apply String.eqb_eq in B. subst y. rewrite (IH _ _ E). reflexivity.
Qed.
Lemma public_consume_append : forall prefix rest,
  public_consume prefix (prefix ++ rest) = Some rest.
Proof. induction prefix as [|x xs IH]; intros; simpl; [reflexivity|]. now rewrite String.eqb_refl, IH. Qed.

Fixpoint public_decode_stmt (candidates : list public_stmt) src
    : option (public_stmt * list string) :=
  match candidates with
  | [] => None
  | s::ss => match public_consume (public_stmt_lines s) src with
      | Some rest => Some (s,rest)
      | None => public_decode_stmt ss src end
  end.
Lemma public_decode_stmt_exact : forall candidates src s rest,
  public_decode_stmt candidates src = Some (s,rest) ->
  In s candidates /\ src = public_stmt_lines s ++ rest.
Proof.
  induction candidates as [|c cs IH]; intros src s rest E; simpl in E; [discriminate|].
  destruct (public_consume (public_stmt_lines c) src) as [tail|] eqn:C.
  - inversion E; subst. split; [now left|eapply public_consume_exact; eauto].
  - destruct (IH _ _ _ E) as [I Q]. split; [now right|exact Q].
Qed.

(* Only a complete function-try-block, including its catch handler, is
   accepted.  A parser failure cannot be mistaken for a native rejection. *)
Fixpoint public_parse_body (fuel : nat) (src : list string) : option (list public_stmt) :=
  match fuel with
  | O => None
  | S k => match public_consume public_handler src with
      | Some [] => Some []
      | Some (_::_) => None
      | None => match public_decode_stmt public_statements src with
          | Some (s,rest) => option_map (cons s) (public_parse_body k rest)
          | None => None end
      end
  end.
Definition public_render_body (ss : list public_stmt) := concat (map public_stmt_lines ss) ++ public_handler.
Lemma public_parse_body_exact : forall fuel src ss,
  public_parse_body fuel src = Some ss -> src = public_render_body ss.
Proof.
  induction fuel as [|k IH]; intros src ss E; cbn [public_parse_body] in E; [discriminate|].
  destruct (public_consume public_handler src) as [[|x xs]|] eqn:H.
  - inversion E; subst. apply public_consume_exact in H. unfold public_render_body. simpl. now rewrite app_nil_r in H.
  - discriminate.
  - destruct (public_decode_stmt public_statements src) as [[s rest]|] eqn:D; [|discriminate].
    destruct (public_parse_body k rest) as [body|] eqn:B; cbn [option_map] in E; [|discriminate].
    inversion E; subst ss. apply public_decode_stmt_exact in D as [_ D]. rewrite D, (IH _ _ B).
    unfold public_render_body. simpl. now rewrite app_assoc.
Qed.
Definition compile_public_source src : option (list public_stmt) :=
  match public_consume public_header src with
  | Some rest => match public_parse_body (S (List.length rest)) rest with
      | Some ss => if list_eq_dec public_stmt_eq_dec ss public_statements then Some ss else None
      | None => None end
  | None => None end.
Theorem compile_public_source_exact : forall src ss,
  compile_public_source src = Some ss -> ss = public_statements /\ src = public_header ++ public_render_body ss.
Proof.
  intros src ss E. unfold compile_public_source in E.
  destruct (public_consume public_header src) as [rest|] eqn:H; [|discriminate].
  destruct (public_parse_body (S (List.length rest)) rest) as [body|] eqn:B; [|discriminate].
  destruct (list_eq_dec public_stmt_eq_dec body public_statements) as [Q|Q]; [|discriminate].
  inversion E; subst ss. split; [exact Q|]. rewrite (public_consume_exact _ _ _ H), (public_parse_body_exact _ _ _ B). reflexivity.
Qed.
Example public_canonical_source_parses :
  compile_public_source (public_header ++ public_render_body public_statements) = Some public_statements.
Proof. vm_compute. reflexivity. Qed.

(* Keep the actual local-clear operation, rather than identify it with a
   no-op by definition.  The existing physical vector state includes its
   capacity, stamps and epoch.  The assumption vector is represented by an
   empty vector from entry; its declaration is a checked empty-state boundary,
   not a claim about storage before C++ construction. *)
Definition public_clear_action : frame_action := fun s =>
  match vector_clear (frame_locals s) with
  | Returned v _ => Some (Returned (mkStacks v (frame_assumptions s)) true)
  | Raised v ex => Some (Raised (mkStacks v (frame_assumptions s)) ex)
  | Undefined => Some Undefined
  | Terminated => Some Terminated end.
Lemma public_clear_empty : forall s, local_values s = [] ->
  public_clear_action s = Some (Returned s true).
Proof.
  intros [l a] E. unfold local_values in E. unfold public_clear_action. cbn [frame_locals frame_assumptions].
  rewrite (empty_vector_clear_exact _ l E). reflexivity.
Qed.
Definition public_declare_locals : frame_action := fun s =>
  match local_values s with [] => Some (Returned s true) | _ => Some Undefined end.
Definition public_declare_assumptions : frame_action := fun s =>
  match assumption_values s with [] => Some (Returned s true) | _ => Some Undefined end.

Section PublicStatements.
Variable C : context.
Variable L : configured_limits.
Variable system_allowed : system -> bool.
Variable policy : frame_policy.
Variable P : prop.
Variable e : evid certificate.
Definition public_instruction (s : public_stmt) : frame_action :=
  match s with
  | PublicDepthGuard => frame_const (configured_depth_admitted L)
  | PublicLocals => public_declare_locals
  | PublicValidate => frame_validate (c_sig C) (configured_depth L) policy (configured_frame_fuel L) P
  | PublicClear => public_clear_action
  | PublicAssumptions => public_declare_assumptions
  | PublicCheck => frame_under (c_sig C) (configured_depth L) (configured_normal C L)
      (configured_arithmetic C L system_allowed) (configured_index L) (configured_facts L)
      policy (configured_frame_fuel L) P e
  | PublicReturn => frame_const true
  end.
Fixpoint public_execute (ss : list public_stmt) : frame_action :=
  match ss with
  | [] => frame_const true
  | s::rest => frame_then (public_instruction s) (public_execute rest)
  end.
Lemma public_then_true : forall (f : frame_action) s,
  frame_then f (frame_const true) s = f s.
Proof.
  intros f s. unfold frame_then. destruct (f s) as [[t [|]|t ex| |]|]; reflexivity.
Qed.
Lemma public_return_suffix : forall s,
  public_execute [PublicReturn] s = Some (Returned s true).
Proof. reflexivity. Qed.
Theorem public_execute_configured :
  public_execute public_statements empty_frames = configured_frame_check C L system_allowed policy P e.
Proof.
  unfold configured_frame_check, public_statements.
  cbn [public_execute public_instruction frame_then frame_const frame_guard].
  destruct (configured_depth_admitted L) eqn:D; [|reflexivity].
  cbn [public_declare_locals local_values empty_frames frame_locals vector_values vector_empty vector_entries].
  unfold frame_public, frame_then.
  destruct (frame_validate (c_sig C) (configured_depth L) policy (configured_frame_fuel L) P empty_frames)
    as [[after [|]|after ex| |]|] eqn:V; try reflexivity.
  pose proof (frame_validate_contract (c_sig C) (configured_depth L) policy (configured_frame_fuel L) P
    empty_frames after true empty_frames_wf V) as [_ [[A H] _]].
  change ([] = local_values after) in A. change ([] = assumption_values after) in H.
  rewrite (public_clear_empty after (eq_sym A)).
  unfold public_declare_assumptions. rewrite <- H. cbn [assumption_values empty_frames frame_assumptions vector_values vector_empty vector_entries].
  destruct (frame_under (c_sig C) (configured_depth L) (configured_normal C L)
      (configured_arithmetic C L system_allowed) (configured_index L) (configured_facts L)
      policy (configured_frame_fuel L) P e after) as [[t [|]|t ex| |]|]; reflexivity.
Qed.
End PublicStatements.

(* Separate parser refusal from evaluator exhaustion; both are different
   from C++ returning a Rejection.  The representation witness checks the
   caller's live tree, and publication uses the existing checked copy. *)
Inductive public_source_result :=
| PublicSyntaxRefused
| PublicExecuted : acceptance_result -> public_source_result.
Definition execute_public_source src C L system_allowed policy budget h goal evidence P e :=
  match compile_public_source src with
  | None => PublicSyntaxRefused
  | Some ss => PublicExecuted
      (if configured_depth_admitted L then
        if live_matches h goal (prop_layout P) && live_matches h evidence (evid_layout e) then
          publish_acceptance budget goal h (public_execute C L system_allowed policy P e ss empty_frames)
        else Some Undefined
      else Some (Returned h None))
  end.
Theorem public_source_execution_exact : forall src C L system_allowed policy budget h goal evidence P e result,
  execute_public_source src C L system_allowed policy budget h goal evidence P e = PublicExecuted result ->
  result = configured_owned_check C L system_allowed policy budget h goal evidence P e.
Proof.
  intros src C L system_allowed policy budget h goal evidence P e result E.
  unfold execute_public_source in E. destruct (compile_public_source src) as [ss|] eqn:S; [|discriminate].
  apply compile_public_source_exact in S as [Q _]. subst ss. inversion E; subst result.
  unfold configured_owned_check. destruct (configured_depth_admitted L); [|reflexivity].
  destruct (live_matches h goal (prop_layout P) && live_matches h evidence (evid_layout e)); [|reflexivity].
  now rewrite public_execute_configured.
Qed.
Theorem public_source_acceptance_refines : forall src C L system_allowed policy budget h goal evidence P e after copy,
  (0 <= configured_steps L <= uint64_max)%Z -> recursive_heap_wf h ->
  execute_public_source src C L system_allowed policy budget h goal evidence P e =
    PublicExecuted (Some (Returned after (Some copy))) ->
  kernel_check_at_normal C (S (configured_depth L)) (configured_linear_fuel L) check_certificate P e = true /\
  recursive_heap_wf after /\ read_live_tree after copy = Some (prop_layout P) /\
  read_live_tree after goal = Some (prop_layout P) /\ read_live_tree after evidence = Some (evid_layout e) /\
  trees_disjoint goal copy /\ trees_disjoint evidence copy.
Proof.
  intros src C L system_allowed policy budget h goal evidence P e after copy B W E.
  apply public_source_execution_exact in E. symmetry in E.
  eapply configured_owned_refines; [exact B|exact W|exact E].
Qed.
Theorem public_source_acceptance_sound : forall src (C : context) (M : model C) L system_allowed policy budget h goal evidence P e after copy accepted,
  (0 <= configured_steps L <= uint64_max)%Z -> recursive_heap_wf h ->
  execute_public_source src C L system_allowed policy budget h goal evidence P e = PublicExecuted (Some (Returned after (Some copy))) ->
  read_live_tree after copy = Some (prop_layout accepted) ->
  accepted = P /\ holds (m_carrier C M) (m_interp C M) [] accepted.
Proof.
  intros src C M L system_allowed policy budget h goal evidence P e after copy accepted B W E A.
  apply public_source_execution_exact in E. symmetry in E.
  eapply configured_owned_sound; [exact B|exact W|exact E|exact A].
Qed.
