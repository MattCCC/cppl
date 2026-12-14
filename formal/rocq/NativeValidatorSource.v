(* Source-level control for validate_proposition in check.cpp. A native
   depth rejection is an ordinary false result, not exhaustion of a model
   evaluator. Keep the existing frame primitives for vector push/pop,
   type inference and exception propagation. The source admission is exact
   for this reviewed function, not an ISO C++ parser. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import Syntax Typing NativeExecution NativeContainers
  NativeCheckerFrames NativeFrameSafety NativeBoxSource NativeBudget NativeTypingExecution.
From CppL Require Import NativeFrameProgram.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Definition validator_source : list string := [
  "[[nodiscard]] std::expected<void, Rejection> validate_proposition(const Context& context, FrameBuffer<Type>& locals,";
  "                                                                  const Proposition& proposition,";
  "                                                                  const CoreLimits& limits, std::uint32_t depth) {";
  "    if (depth > limits.max_term_depth) {";
  "        return reject(RejectionKind::MalformedProposition, ""proposition nests deeper than the core allows"");";
  "    }";
  "";
  "    if (const auto* quantified = std::get_if<Forall>(&proposition.node)) {";
  "        // Even an unused binder must denote an admitted type. Checking only";
  "        // the body's terms would let malformed quantifiers enter Acceptance.";
  "        if (!is_supported(quantified->binder)) {";
  "            return reject(RejectionKind::MalformedProposition, ""quantifier has an unsupported binder type"");";
  "        }";
  "        locals.push_back(quantified->binder);";
  "        auto body = validate_proposition(context, locals, *quantified->body, limits, depth + 1);";
  "        locals.pop_back();";
  "        return body;";
  "    }";
  "";
  "    // An implication binds nothing, so both sides are stated under the binders";
  "    // that enclose the implication itself.";
  "    if (const auto* implication = std::get_if<Implies>(&proposition.node)) {";
  "        if (auto premise = validate_proposition(context, locals, *implication->premise, limits, depth + 1); !premise) {";
  "            return premise;";
  "        }";
  "        return validate_proposition(context, locals, *implication->conclusion, limits, depth + 1);";
  "    }";
  "";
  "    // A conjunction binds nothing either.";
  "    if (const auto* conjunction = std::get_if<And>(&proposition.node)) {";
  "        if (auto left = validate_proposition(context, locals, *conjunction->left, limits, depth + 1); !left) {";
  "            return left;";
  "        }";
  "        return validate_proposition(context, locals, *conjunction->right, limits, depth + 1);";
  "    }";
  "";
  "    // Nor a disjunction.";
  "    if (const auto* disjunction = std::get_if<Or>(&proposition.node)) {";
  "        if (auto left = validate_proposition(context, locals, *disjunction->left, limits, depth + 1); !left) {";
  "            return left;";
  "        }";
  "        return validate_proposition(context, locals, *disjunction->right, limits, depth + 1);";
  "    }";
  "";
  "    // Falsity states nothing about any term, so there is nothing to type.";
  "    if (std::holds_alternative<Falsity>(proposition.node)) {";
  "        return {};";
  "    }";
  "";
  "    // An existential binds its variable exactly as a universal quantifier does.";
  "    if (const auto* existential = std::get_if<Exists>(&proposition.node)) {";
  "        if (!is_supported(existential->binder)) {";
  "            return reject(RejectionKind::MalformedProposition, ""quantifier has an unsupported binder type"");";
  "        }";
  "        locals.push_back(existential->binder);";
  "        auto body = validate_proposition(context, locals, *existential->body, limits, depth + 1);";
  "        locals.pop_back();";
  "        return body;";
  "    }";
  "";
  "    const auto& equality = std::get<Eq>(proposition.node);";
  "    for (const Term* side : {&equality.lhs, &equality.rhs}) {";
  "        auto type = type_of(context, locals, *side, limits);";
  "        if (!type) {";
  "            return reject(RejectionKind::MalformedProposition,";
  "                          describe(type.error().kind) + "": "" + type.error().detail);";
  "        }";
  "        if (!(*type == equality.type)) {";
  "            return reject(RejectionKind::MalformedProposition, ""equality is stated at "" + describe(equality.type) +";
  "                                                                   "" but one side has type "" + describe(*type));";
  "        }";
  "    }";
  "    return {};";
  "}"].
Definition compile_validator src := lines_eqb src validator_source.
Theorem compile_validator_exact : forall src,
  compile_validator src = true <-> src = validator_source.
Proof. intro src. apply lines_eqb_exact. Qed.

(* Given a validated native depth d and limit l, this is the number of
   allowed nodes along one descending path (inclusive of the root). Every
   child increments depth only after the parent passed its bound. *)
Definition validator_remaining (limit depth : nat) := S limit - depth.
Theorem validator_remaining_zero : forall limit depth,
  validator_remaining limit depth = 0 <-> limit < depth.
Proof. unfold validator_remaining. intros; lia. Qed.
Theorem validator_remaining_successor : forall limit depth,
  depth <= limit -> validator_remaining limit depth = S (validator_remaining limit (S depth)).
Proof. unfold validator_remaining. intros; lia. Qed.
Theorem validator_depth_increment_fits : forall limit depth,
  (Z.of_nat limit < uint32_max)%Z -> depth <= limit -> (Z.of_nat (S depth) <= uint32_max)%Z.
Proof. intros. rewrite Nat2Z.inj_succ. lia. Qed.

(* A successful bounded-model step is preserved when fuel exhaustion is
   changed into an explicit depth refusal. The relation intentionally says
   nothing about exhausted runs, not even that they are native refusals. *)
Definition frame_extends (f g : frame_action) := forall s r, f s = Some r -> g s = Some r.
Lemma frame_extends_refl : forall f, frame_extends f f.
Proof. unfold frame_extends; auto. Qed.
Lemma frame_extends_then : forall f f' g g',
  frame_extends f f' -> frame_extends g g' -> frame_extends (frame_then f g) (frame_then f' g').
Proof.
  intros f f' g g' F G s r E. unfold frame_then in *.
  destruct (f s) as [[t [|]|t ex| |]|] eqn:C; try discriminate E;
    rewrite (F _ _ C); try exact E; eapply G; exact E.
Qed.
Lemma frame_extends_local : forall pol T f g,
  frame_extends f g -> frame_extends (frame_with_local pol T f) (frame_with_local pol T g).
Proof.
  intros pol T f g F s r E. unfold frame_with_local in *.
  destruct (vector_push T (local_capacity pol (frame_locals s)) (local_failure pol (frame_locals s))
    (frame_locals s)) as [t []|t ex| |] eqn:B; try exact E.
  destruct (f (mkStacks t (frame_assumptions s))) as [o|] eqn:C; [|discriminate E].
  rewrite (F _ _ C). exact E.
Qed.

(* This execution follows the source's native depth guard. Its operations
   are those of NativeCheckerFrames, including push/pop even on normal
   refusal. In particular PFalse has no term to infer and PEq always
   checks its two operands under the same enclosing vector. *)
Section Validator.
Variable sig : nat -> option (list ty * ty).
Variable limit : nat.
Variable pol : frame_policy.
Local Infix ";;" := frame_then (at level 50, left associativity).
Definition validator_run fuel P :=
  @validate_rules frame_action (logical_frame_ops sig limit 0 pol) fuel P.
Definition validator_at depth P := validator_run (validator_remaining limit depth) P.
Theorem validator_run_extends : forall fuel P,
  frame_extends (frame_validate sig limit pol fuel P) (validator_run fuel P).
Proof.
  induction fuel as [|k IH]; intros P.
  - intros s r E. discriminate E.
  - destruct P; cbn [frame_validate validator_run validate_rules logical_frame_ops guard_constant guard_predicate guard_type guard_option guard_hypothesis scope_local scope_assumption scope_motive scope_facts sequence_action]; repeat first
    [apply frame_extends_then | apply frame_extends_local | apply IH | apply frame_extends_refl].
Qed.
Theorem validator_run_contract : forall fuel P,
  frame_contract (validator_run fuel P) (fun L _ => valid sig (rev L) P).
Proof.
  induction fuel as [|k IH]; intros P.
  - eapply frame_contract_ext; [apply frame_const_contract|intros L H E; discriminate E].
  - destruct P as [T a b|T Q|T Q|A B|A B|A B|]; cbn [validator_run valid validate_rules logical_frame_ops guard_constant guard_predicate guard_type guard_option guard_hypothesis scope_local scope_assumption scope_motive scope_facts sequence_action].
    + apply frame_then_contract; apply frame_type_contract.
    + apply frame_then_contract; [apply frame_binder_type_contract|].
      eapply frame_contract_ext; [apply frame_with_local_contract, IH|].
      intros L H. cbn beta. rewrite rev_app_distr. exact (fun E => E).
    + apply frame_then_contract; [apply frame_binder_type_contract|].
      eapply frame_contract_ext; [apply frame_with_local_contract, IH|].
      intros L H. cbn beta. rewrite rev_app_distr. exact (fun E => E).
    + apply frame_then_contract; apply IH.
    + apply frame_then_contract; apply IH.
    + apply frame_then_contract; apply IH.
    + apply frame_const_contract.
Qed.
Theorem validator_run_safe : frame_policy_valid pol -> forall fuel P,
  frame_safe (validator_run fuel P).
Proof.
  intros Policy fuel. induction fuel as [|k IH]; intros P; [apply safe_frame_const|].
  destruct P; cbn [validator_run validate_rules logical_frame_ops guard_constant guard_predicate guard_type guard_option guard_hypothesis scope_local scope_assumption scope_motive scope_facts sequence_action]; repeat first
    [apply safe_frame_then | apply safe_frame_local; [exact Policy|]
    | apply safe_frame_type | apply safe_frame_const | apply IH].
Qed.
Theorem validator_depth_refusal : forall depth P s,
  limit < depth -> validator_at depth P s = Some (Returned s false).
Proof.
  intros depth P s B. unfold validator_at. apply validator_remaining_zero in B. now rewrite B.
Qed.
Theorem validator_depth_success : forall depth P s t,
  frames_wf s -> validator_at depth P s = Some (Returned t true) ->
  depth <= limit /\ frames_wf t /\ same_frames s t /\ valid sig (rev (local_values s)) P = true.
Proof.
  intros depth P s t W E. split.
  - destruct (Nat.le_gt_cases depth limit) as [B|H]; [exact B|].
    rewrite (validator_depth_refusal depth P s H) in E. discriminate.
  - unfold validator_at in E. destruct (validator_run_contract _ P _ _ _ W E) as [W' [R V]].
    auto.
Qed.
Definition execute_validator src depth P s :=
  if compile_validator src then validator_at depth P s else None.
Theorem execute_validator_exact : forall src depth P s r,
  execute_validator src depth P s = Some r ->
  src = validator_source /\ validator_at depth P s = Some r.
Proof.
  intros. unfold execute_validator in H. destruct (compile_validator src) eqn:C; [|discriminate].
  split; [now apply compile_validator_exact|exact H].
Qed.
Theorem execute_validator_no_undefined : forall src depth P s,
  frame_policy_valid pol -> frames_wf s -> execute_validator src depth P s <> Some Undefined.
Proof.
  intros src depth P s Policy W E. apply execute_validator_exact in E as [_ E].
  eapply safe_frame_no_undefined; [apply validator_run_safe; exact Policy|exact W|exact E].
Qed.
Theorem execute_validator_normal_return : forall src depth P s t b,
  frames_wf s -> execute_validator src depth P s = Some (Returned t b) ->
  frames_wf t /\ same_frames s t /\ (b = true -> valid sig (rev (local_values s)) P = true).
Proof.
  intros src depth P s t b W E. apply execute_validator_exact in E as [_ E].
  eapply validator_run_contract; eauto.
Qed.
End Validator.
