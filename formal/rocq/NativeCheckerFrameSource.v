(* Closed recognition of five scope-sensitive check.cpp fragments. Their
   source bytes are carried by the existing pinned-source gate. Recognition
   links each reviewed fragment to its modeled operation; it is not a general
   C++ parser and does not establish a compiler/STL execution theorem. *)
From Stdlib Require Import List String Bool Arith.
From CppL Require Import Syntax Typing Checker Certificate NativeExecution
  NativeControlExecution NativeCheckerFrames NativeBoxSource.
From CppL Require Import EvidenceArguments.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Inductive checker_fragment := ConditionalMotive | EqualityMotive | UniversalBody | ImplicationBody | HypothesisRead.
Definition frame_fragment_source f : list string :=
  match f with
  | ConditionalMotive => [
      "        locals.push_back(branch->type);";
      "        auto motive = validate_proposition(context, locals, *branch->motive, limits, depth + 1);";
      "        locals.pop_back();";
      "        if (!motive)";
      "            return motive;"]
  | EqualityMotive => [
      "        locals.push_back(transport->type);";
      "        auto motive = validate_proposition(context, locals, *transport->motive, limits, depth + 1);";
      "        locals.pop_back();";
      "        if (!motive) {";
      "            return motive;";
      "        }"]
  | UniversalBody => [
      "        locals.push_back(quantified->binder);";
      "        auto body =";
      "            check_under(context, locals, assumptions, *quantified->body, *introduction->body, limits, depth + 1);";
      "        locals.pop_back();";
      "        return body;"]
  | ImplicationBody => [
      "        assumptions.push_back(Assumption{*implication->premise, locals.size()});";
      "        auto body =";
      "            check_under(context, locals, assumptions, *implication->conclusion, *introduction->body, limits, depth + 1);";
      "        assumptions.pop_back();";
      "        return body;"]
  | HypothesisRead => [
      "    if (const auto* assumed = std::get_if<Hypothesis>(&proof.node)) {";
      "        if (assumed->index.value >= assumptions.size()) {";
      "            return reject(RejectionKind::MalformedProofTerm,";
      "                          ""evidence names hypothesis "" + std::to_string(assumed->index.value) + "", and "" +";
      "                              std::to_string(assumptions.size()) + "" premises are in scope"");";
      "        }";
      "";
      "        const Assumption& assumption = assumptions[assumptions.size() - 1 - assumed->index.value];";
      "        if (assumption.binders > locals.size() ||";
      "            locals.size() - assumption.binders > std::numeric_limits<std::uint32_t>::max()) {";
      "            return reject(RejectionKind::MalformedProofTerm, ""hypothesis binder distance is not representable"");";
      "        }";
      "        const Proposition available =";
      "            shift(assumption.proposition, static_cast<std::uint32_t>(locals.size() - assumption.binders));";
      "        if (!(available == proposition)) {";
      "            return reject(RejectionKind::ProofShapeMismatch, ""that hypothesis is "" + describe(available) +";
      "                                                                 "", which is not the goal "" + describe(proposition));";
      "        }";
      "        return {};";
      "    }"]
  end.
Definition compile_frame_fragment (src : list string) : option checker_fragment :=
  if lines_eqb src (frame_fragment_source ConditionalMotive) then Some ConditionalMotive else
  if lines_eqb src (frame_fragment_source EqualityMotive) then Some EqualityMotive else
  if lines_eqb src (frame_fragment_source UniversalBody) then Some UniversalBody else
  if lines_eqb src (frame_fragment_source ImplicationBody) then Some ImplicationBody else
  if lines_eqb src (frame_fragment_source HypothesisRead) then Some HypothesisRead else None.
Theorem compile_frame_fragment_exact : forall src f,
  compile_frame_fragment src = Some f -> src = frame_fragment_source f.
Proof.
  intros src f E. unfold compile_frame_fragment in E.
  destruct (lines_eqb src (frame_fragment_source ConditionalMotive)) eqn:B1;
    [inversion E; subst f; now apply lines_eqb_exact in B1|].
  destruct (lines_eqb src (frame_fragment_source EqualityMotive)) eqn:B2;
    [inversion E; subst f; now apply lines_eqb_exact in B2|].
  destruct (lines_eqb src (frame_fragment_source UniversalBody)) eqn:B3;
    [inversion E; subst f; now apply lines_eqb_exact in B3|].
  destruct (lines_eqb src (frame_fragment_source ImplicationBody)) eqn:B4;
    [inversion E; subst f; now apply lines_eqb_exact in B4|].
  destruct (lines_eqb src (frame_fragment_source HypothesisRead)) eqn:B5; [|discriminate].
  inversion E; subst f. now apply lines_eqb_exact in B5.
Qed.

(* Typed invocations select their source region rather than passing an
   arbitrary operation as the meaning of a recognized fragment. *)
Inductive frame_call :=
| RunConditionalMotive : ty -> prop -> nat -> frame_call
| RunEqualityMotive : ty -> prop -> nat -> frame_call
| RunUniversalBody : ty -> prop -> evid certificate -> nat -> frame_call
| RunImplicationBody : prop -> prop -> evid certificate -> nat -> frame_call
| RunHypothesisRead : nat -> prop -> frame_call.
Definition call_fragment c := match c with
  | RunConditionalMotive _ _ _ => ConditionalMotive | RunEqualityMotive _ _ _ => EqualityMotive
  | RunUniversalBody _ _ _ _ => UniversalBody | RunImplicationBody _ _ _ _ => ImplicationBody
  | RunHypothesisRead _ _ => HypothesisRead end.
Definition checker_fragment_dec : forall f g : checker_fragment, {f=g}+{f<>g}.
Proof. decide equality. Defined.
Section FragmentExecution.
Variable sig : nat -> option (list ty * ty).
Variable typing_depth : nat.
Variable normal : term -> option term.
Variable arith_accept : list ty -> list prop -> prop -> certificate -> bool.
Variable m facts : nat.
Variable pol : frame_policy.
Definition interpret_frame_call c : frame_action := match c with
  | RunConditionalMotive T P fuel | RunEqualityMotive T P fuel => frame_motive sig typing_depth pol fuel T P
  | RunUniversalBody T P e fuel => frame_with_local pol T (frame_under sig typing_depth normal arith_accept m facts pol fuel P e)
  | RunImplicationBody A P e fuel => frame_with_assumption pol A (frame_under sig typing_depth normal arith_accept m facts pol fuel P e)
  | RunHypothesisRead i P => frame_hypothesis m i P end.
Definition frame_call_spec c : frame_predicate := match c with
  | RunConditionalMotive T P _ | RunEqualityMotive T P _ => fun L _ => valid sig (T::rev L) P
  | RunUniversalBody T P e fuel => fun L H => execute_under sig normal arith_accept m facts fuel (L++[T]) H P e
  | RunImplicationBody A P e fuel => fun L H => execute_under sig normal arith_accept m facts fuel L (H++[(A,List.length L)]) P e
  | RunHypothesisRead i P => fun L H => execute_under sig normal arith_accept m facts 1 L H P (EHyp i)
  end.
Definition execute_frame_fragment src c : option frame_action :=
  match compile_frame_fragment src with
  | Some f => if checker_fragment_dec f (call_fragment c) then Some (interpret_frame_call c) else None
  | None => None end.
Theorem interpret_frame_call_contract : forall c, frame_contract (interpret_frame_call c) (frame_call_spec c).
Proof.
  intros []; cbn [interpret_frame_call frame_call_spec].
  - apply frame_motive_contract.
  - apply frame_motive_contract.
  - eapply frame_contract_ext; [apply frame_with_local_contract, frame_under_contract|intros; assumption].
  - eapply frame_contract_ext; [apply frame_with_assumption_contract, frame_under_contract|intros; assumption].
  - apply frame_hypothesis_contract.
Qed.
Theorem execute_frame_fragment_contract : forall src c action,
  execute_frame_fragment src c = Some action ->
  src = frame_fragment_source (call_fragment c) /\ frame_contract action (frame_call_spec c).
Proof.
  intros src c action E. unfold execute_frame_fragment in E.
  destruct (compile_frame_fragment src) as [f|] eqn:C; [|discriminate].
  destruct (checker_fragment_dec f (call_fragment c)) as [Q|Q]; [|discriminate].
  inversion E; subst action. split.
  - rewrite <- Q. now apply compile_frame_fragment_exact in C.
  - apply interpret_frame_call_contract.
Qed.
End FragmentExecution.
