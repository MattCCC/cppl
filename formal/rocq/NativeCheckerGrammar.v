(* Restricted grammar for the entire check_under function. Every executable
   source line belongs to a region and an ordered instruction. Only leading
   indentation and standalone comments/blank lines are omitted. The pinned
   byte stream and preprocessing assumptions remain separate from this grammar.
   Instruction meaning lives in NativeCheckerProgram, not in the host capture. *)
From Stdlib Require Import List String Ascii Bool Arith Lia.
From CppL Require Import NativePublicSource NativeBoxSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Inductive checker_region := RHeader | RDepth | RFloat | RInt | RCond | RLinear
 | RAllE | RImpE | RAndE | ROrE | RFalseE | REqE | RHyp | RInd | RExI | RExE
 | RAllI | RImpI | RAndI | ROrI | RNoFalse | RNoExists | RRefl.
Definition checker_region_eq_dec : forall x y : checker_region, {x=y}+{x<>y}.
Proof. decide equality. Defined.
Fixpoint strip_indent (s : string) : string :=
  match s with EmptyString => s | String a rest =>
    if Ascii.eqb a (Ascii.ascii_of_nat 32) then strip_indent rest else s end.
(* A comment with a physical line splice may swallow executable source.
   Never discard such a line, even when it begins with //; the grammar has
   no production for a backslash or a legacy trigraph splice. *)
Fixpoint line_splice_hazard (s : string) : bool :=
  match s with EmptyString => false | String c rest =>
    Ascii.eqb c (Ascii.ascii_of_nat 92) || String.prefix "??/" s || line_splice_hazard rest end.
Definition significant_line (s : string) : bool :=
  line_splice_hazard s || negb (String.eqb s EmptyString || String.prefix "//" s).
Definition normalize_checker_source src := filter significant_line (map strip_indent src).
Definition checker_grammar : list (checker_region * list (list string)) := [
  (RHeader, [["[[nodiscard]] std::expected<void, Rejection> check_under(const Context& context, FrameBuffer<Type>& locals,";
    "FrameBuffer<Assumption>& assumptions,"; "const Proposition& proposition, const ProofTerm& proof,";
    "const CoreLimits& limits, std::uint32_t depth) {"]]);
  (RDepth, [["if (depth > limits.max_term_depth) {";
    "return reject(RejectionKind::MalformedProofTerm, ""proof term nests deeper than the core allows"");"; "}"]]);
  (RFloat, [["if (const auto* fact = std::get_if<FloatFact>(&proof.node)) {";
    "const std::optional<Proposition> row = float_row(fact->row, fact->types);"; "if (!row) {";
    "return reject(RejectionKind::MalformedProofTerm,";
    """float_fact names no row of the float lemma table at those types"");"; "}";
    "if (!(*row == proposition)) {";
    "return reject(RejectionKind::ProofShapeMismatch, ""float_fact row "" + std::to_string(fact->row) +";
    """ states "" + describe(*row) + "", not "" +"; "describe(proposition));"; "}"; "return {};"; "}"]]);
  (RInt, [["if (const auto* fact = std::get_if<IntFact>(&proof.node)) {";
    "const std::optional<Proposition> row = int_row(fact->row, fact->types);"; "if (!row) {";
    "return reject(RejectionKind::MalformedProofTerm,";
    """int_fact names no row of the integer lemma table at those types"");"; "}";
    "if (!(proposition == *row)) {";
    "return reject(RejectionKind::ProofShapeMismatch, ""int_fact row "" + std::to_string(fact->row) + "" states "" +";
    "describe(*row) + "", not "" + describe(proposition));"; "}"; "return {};"; "}"]]);
  (RCond, [
    ["if (const auto* branch = std::get_if<ConditionalElimination>(&proof.node)) {";
     "if (!branch->type.is_integer()) {";
     "return reject(RejectionKind::MalformedProofTerm, ""conditional result is not an integer"");"; "}";
     "const Term selected = Term::primitive(PrimOp::Select, branch->type.integer_type(),";
     "{branch->condition, branch->when_true, branch->when_false});";
     "const auto type = type_of(context, locals, selected, limits);";
     "if (!type || !(*type == branch->type)) {";
     "return reject(RejectionKind::MalformedProofTerm, ""ill-typed conditional term"");"; "}"];
    ["locals.push_back(branch->type);";
     "auto motive = validate_proposition(context, locals, *branch->motive, limits, depth + 1);";
     "locals.pop_back();"; "if (!motive)"; "return motive;"];
    ["if (!(instantiate(*branch->motive, selected) == proposition)) {";
     "return reject(RejectionKind::ProofShapeMismatch, ""conditional motive does not yield the goal"");"; "}"];
    ["const auto true_goal = Proposition::implication(predicate(branch->condition, true),";
     "instantiate(*branch->motive, branch->when_true));";
     "if (auto checked = check_under(context, locals, assumptions, true_goal, *branch->true_case, limits, depth + 1);";
     "!checked) {"; "return checked;"; "}"];
    ["const auto false_goal = Proposition::implication(predicate(branch->condition, false),";
     "instantiate(*branch->motive, branch->when_false));";
     "return check_under(context, locals, assumptions, false_goal, *branch->false_case, limits, depth + 1);"; "}"]]);
  (RLinear, [
    ["if (const auto* arithmetic = std::get_if<LinearArithmetic>(&proof.node)) {";
     "if (!std::holds_alternative<Eq>(proposition.node) && !std::holds_alternative<Falsity>(proposition.node)) {";
     "return reject(RejectionKind::ProofShapeMismatch,";
     """linear arithmetic establishes an equality, a comparison or False, and the """;
     """goal is "" +"; "describe(proposition));"; "}"];
    ["if (arithmetic->facts.size() > limits.max_arithmetic_facts) {";
     "return reject(RejectionKind::MalformedProofTerm, ""an arithmetic step uses more facts than the core allows"");"; "}"];
    ["FrameBuffer<Proposition> facts;"; "facts.reserve(arithmetic->facts.size());";
     "for (const ArithmeticFact& fact : arithmetic->facts) {";
     "if (auto well_formed = validate_proposition(context, locals, fact.proposition, limits, depth + 1);";
     "!well_formed) {"; "return well_formed;"; "}";
     "if (!std::holds_alternative<Eq>(fact.proposition.node)) {";
     "return reject(RejectionKind::MalformedProofTerm,";
     """an arithmetic fact must be an equality or a comparison, and "" +";
     "describe(fact.proposition) + "" is neither"");"; "}";
     "if (auto checked =";
     "check_under(context, locals, assumptions, fact.proposition, *fact.evidence, limits, depth + 1);";
     "!checked) {"; "return checked;"; "}"; "facts.push_back(fact.proposition);"; "}";
     "const auto system = arithmetic_system(context, facts, proposition, limits, locals);";
     "if (!system) {";
     "return reject(RejectionKind::CoreFailure, describe(system.error().kind) + "": "" + system.error().detail);"; "}";
     "if (auto refuted = refutes(*system, arithmetic->certificate, limits); !refuted) {";
     "return reject(RejectionKind::ProofShapeMismatch,";
     """the arithmetic certificate does not refute the negation of "" + describe(proposition) + "": "" +";
     "refuted.error());"; "}"; "return {};"; "}"]]);
  (RAllE, [
    ["if (const auto* elimination = std::get_if<ForallElimination>(&proof.node)) {";
     "if (auto well_formed = validate_proposition(context, locals, *elimination->quantified, limits, depth + 1);";
     "!well_formed) {"; "return well_formed;"; "}";
     "const auto* eliminated = std::get_if<Forall>(&elimination->quantified->node);";
     "if (eliminated == nullptr) {";
     "return reject(RejectionKind::ProofShapeMismatch, ""an argument was applied to evidence for "" +";
     "describe(*elimination->quantified) +"; """, which quantifies over nothing"");"; "}"];
    ["if (auto evidence = check_under(context, locals, assumptions, *elimination->quantified, *elimination->evidence,";
     "limits, depth + 1);"; "!evidence) {"; "return evidence;"; "}"];
    ["auto argument = type_of(context, locals, elimination->argument, limits);"; "if (!argument) {";
     "return reject(RejectionKind::MalformedProofTerm,";
     "describe(argument.error().kind) + "": "" + argument.error().detail);"; "}";
     "if (!(*argument == eliminated->binder)) {"; "return reject(RejectionKind::ProofShapeMismatch,";
     """evidence quantifying over "" + describe(eliminated->binder) + "" is instantiated at "" +";
     "describe(context, elimination->argument) + "", which has type "" + describe(*argument));"; "}"];
    ["const Proposition instantiated = instantiate(*eliminated->body, elimination->argument);";
     "if (!(instantiated == proposition)) {";
     "return reject(RejectionKind::ProofShapeMismatch, ""instantiating that evidence establishes "" +";
     "describe(instantiated) + "", which is not the goal "" +"; "describe(proposition));"; "}"; "return {};"; "}"]]);
  (RImpE, [
    ["if (const auto* application = std::get_if<ImplicationElimination>(&proof.node)) {";
     "if (auto well_formed = validate_proposition(context, locals, *application->implication, limits, depth + 1);";
     "!well_formed) {"; "return well_formed;"; "}";
     "const auto* implication = std::get_if<Implies>(&application->implication->node);"; "if (implication == nullptr) {";
     "return reject(RejectionKind::ProofShapeMismatch, ""a premise was discharged against evidence for "" +";
     "describe(*application->implication) +"; """, which is not an implication"");"; "}"];
    ["if (auto evidence = check_under(context, locals, assumptions, *application->implication, *application->evidence,";
     "limits, depth + 1);"; "!evidence) {"; "return evidence;"; "}"];
    ["if (auto premise = check_under(context, locals, assumptions, *implication->premise, *application->premise,";
     "limits, depth + 1);"; "!premise) {"; "return premise;"; "}"];
    ["if (!(*implication->conclusion == proposition)) {";
     "return reject(RejectionKind::ProofShapeMismatch, ""discharging that premise establishes "" +";
     "describe(*implication->conclusion) +"; """, which is not the goal "" + describe(proposition));";
     "}"; "return {};"; "}"]]);
  (RAndE, [
    ["if (const auto* taken = std::get_if<ConjunctionElimination>(&proof.node)) {";
     "if (auto well_formed = validate_proposition(context, locals, *taken->conjunction, limits, depth + 1);";
     "!well_formed) {"; "return well_formed;"; "}";
     "const auto* conjunction = std::get_if<And>(&taken->conjunction->node);"; "if (conjunction == nullptr) {";
     "return reject(RejectionKind::ProofShapeMismatch, ""a side was taken from evidence for "" +";
     "describe(*taken->conjunction) +"; """, which is not a conjunction"");"; "}"];
    ["if (auto evidence =";
     "check_under(context, locals, assumptions, *taken->conjunction, *taken->evidence, limits, depth + 1);";
     "!evidence) {"; "return evidence;"; "}"];
    ["const Proposition& side = taken->right ? *conjunction->right : *conjunction->left;";
     "if (!(side == proposition)) {";
     "return reject(RejectionKind::ProofShapeMismatch, ""that side of the conjunction is "" + describe(side) +";
     """, which is not the goal "" + describe(proposition));"; "}"; "return {};"; "}"]]);
  (ROrE, [
    ["if (const auto* cases = std::get_if<DisjunctionElimination>(&proof.node)) {";
     "if (auto well_formed = validate_proposition(context, locals, *cases->disjunction, limits, depth + 1);";
     "!well_formed) {"; "return well_formed;"; "}";
     "const auto* disjunction = std::get_if<Or>(&cases->disjunction->node);"; "if (disjunction == nullptr) {";
     "return reject(RejectionKind::ProofShapeMismatch, ""cases were taken on evidence for "" +";
     "describe(*cases->disjunction) +"; """, which is not a disjunction"");"; "}"];
    ["if (auto evidence =";
     "check_under(context, locals, assumptions, *cases->disjunction, *cases->evidence, limits, depth + 1);";
     "!evidence) {"; "return evidence;"; "}"];
    ["const Proposition from_left = Proposition::implication(*disjunction->left, proposition);";
     "if (auto left = check_under(context, locals, assumptions, from_left, *cases->left_case, limits, depth + 1);";
     "!left) {"; "return left;"; "}"];
    ["const Proposition from_right = Proposition::implication(*disjunction->right, proposition);";
     "return check_under(context, locals, assumptions, from_right, *cases->right_case, limits, depth + 1);"; "}"]]);
  (RFalseE, [["if (const auto* absurd = std::get_if<FalsityElimination>(&proof.node)) {";
     "return check_under(context, locals, assumptions, Proposition::falsity(), *absurd->evidence, limits, depth + 1);"; "}"]]);
  (REqE, [
    ["if (const auto* transport = std::get_if<EqualityElimination>(&proof.node)) {";
     "const Proposition equality = Proposition::equality(transport->type, transport->lhs, transport->rhs);";
     "if (auto well_formed = validate_proposition(context, locals, equality, limits, depth + 1); !well_formed) {";
     "return well_formed;"; "}"];
    ["if (auto checked = check_under(context, locals, assumptions, equality, *transport->equality, limits, depth + 1);";
     "!checked) {"; "return checked;"; "}"];
    ["locals.push_back(transport->type);";
     "auto motive = validate_proposition(context, locals, *transport->motive, limits, depth + 1);";
     "locals.pop_back();"; "if (!motive) {"; "return motive;"; "}"];
    ["const Proposition transported = instantiate(*transport->motive, transport->rhs);";
     "if (auto checked =";
     "check_under(context, locals, assumptions, transported, *transport->evidence, limits, depth + 1);";
     "!checked) {"; "return checked;"; "}"];
    ["const Proposition result = instantiate(*transport->motive, transport->lhs);";
     "if (!(result == proposition)) {";
     "return reject(RejectionKind::ProofShapeMismatch, ""transporting that evidence establishes "" +";
     "describe(result) + "", which is not the goal "" +"; "describe(proposition));"; "}"; "return {};"; "}"]]);
  (RHyp, [["if (const auto* assumed = std::get_if<Hypothesis>(&proof.node)) {";
     "if (assumed->index.value >= assumptions.size()) {"; "return reject(RejectionKind::MalformedProofTerm,";
     """evidence names hypothesis "" + std::to_string(assumed->index.value) + "", and "" +";
     "std::to_string(assumptions.size()) + "" premises are in scope"");"; "}";
     "const Assumption& assumption = assumptions[assumptions.size() - 1 - assumed->index.value];";
     "if (assumption.binders > locals.size() ||";
     "locals.size() - assumption.binders > std::numeric_limits<std::uint32_t>::max()) {";
     "return reject(RejectionKind::MalformedProofTerm, ""hypothesis binder distance is not representable"");"; "}";
     "const Proposition available =";
     "shift(assumption.proposition, static_cast<std::uint32_t>(locals.size() - assumption.binders));";
     "if (!(available == proposition)) {";
     "return reject(RejectionKind::ProofShapeMismatch, ""that hypothesis is "" + describe(available) +";
     """, which is not the goal "" + describe(proposition));"; "}"; "return {};"; "}"]]);
  (RInd, [
    ["if (const auto* induction = std::get_if<UnsignedInduction>(&proof.node)) {";
     "const auto* quantified = std::get_if<Forall>(&proposition.node);"; "if (quantified == nullptr) {";
     "return reject(RejectionKind::ProofShapeMismatch,";
     """induction establishes a universally quantified goal, and the goal is "" +"; "describe(proposition));"; "}";
     "if (!(induction->binder == quantified->binder)) {";
     "return reject(RejectionKind::ProofShapeMismatch, ""induction is stated over "" + describe(induction->binder) +";
     """ but the goal quantifies over "" +"; "describe(quantified->binder));"; "}";
     "const auto motive = quantified->binder.is_integer()";
     "? induction_motive(quantified->binder.integer_type(), *quantified->body)"; ": std::nullopt;"; "if (!motive) {";
     "return reject(RejectionKind::ProofShapeMismatch,";
     """induction requires an unsigned machine integer or a guarded mathematical natural, """;
     """and the goal quantifies over "" +"; "describe(quantified->binder));"; "}"];
    ["const IntType& type = quantified->binder.integer_type();";
     "if (auto base = check_under(context, locals, assumptions, induction_base(type, *motive), *induction->base,";
     "limits, depth + 1);"; "!base) {"; "return base;"; "}"];
    ["return check_under(context, locals, assumptions, induction_step(type, *motive), *induction->step, limits,";
     "depth + 1);"; "}"]]);
  (RExI, [
    ["if (const auto* introduction = std::get_if<ExistentialIntroduction>(&proof.node)) {";
     "const Proposition existential = Proposition::exists(introduction->binder, *introduction->body);";
     "if (auto well_formed = validate_proposition(context, locals, existential, limits, depth + 1); !well_formed) {";
     "return well_formed;"; "}"];
    ["if (!(existential == proposition)) {";
     "return reject(RejectionKind::ProofShapeMismatch, ""that witness establishes "" + describe(existential) +";
     """, which is not the goal "" + describe(proposition));"; "}"];
    ["auto witness = type_of(context, locals, introduction->witness, limits);"; "if (!witness) {";
     "return reject(RejectionKind::MalformedProofTerm,";
     "describe(witness.error().kind) + "": "" + witness.error().detail);"; "}";
     "if (!(*witness == introduction->binder)) {"; "return reject(RejectionKind::ProofShapeMismatch,";
     """an existential over "" + describe(introduction->binder) + "" is witnessed by "" +";
     "describe(context, introduction->witness) + "", which has type "" + describe(*witness));"; "}"];
    ["const Proposition instance = instantiate(*introduction->body, introduction->witness);";
     "return check_under(context, locals, assumptions, instance, *introduction->evidence, limits, depth + 1);"; "}"]]);
  (RExE, [
    ["if (const auto* opening = std::get_if<ExistentialElimination>(&proof.node)) {";
     "if (auto well_formed = validate_proposition(context, locals, *opening->existential, limits, depth + 1);";
     "!well_formed) {"; "return well_formed;"; "}";
     "const auto* existential = std::get_if<Exists>(&opening->existential->node);"; "if (existential == nullptr) {";
     "return reject(RejectionKind::ProofShapeMismatch, ""a witness was taken from evidence for "" +";
     "describe(*opening->existential) +"; """, which is not an existential"");"; "}"];
    ["if (auto evidence =";
     "check_under(context, locals, assumptions, *opening->existential, *opening->evidence, limits, depth + 1);";
     "!evidence) {"; "return evidence;"; "}"];
    ["return check_under(context, locals, assumptions, existential_premise(*existential, proposition),";
     "*opening->consequence, limits, depth + 1);"; "}"]]);
  (RAllI, [
    ["if (const auto* quantified = std::get_if<Forall>(&proposition.node)) {";
     "const auto* introduction = std::get_if<ForallIntroduction>(&proof.node);"; "if (introduction == nullptr) {";
     "return reject(RejectionKind::ProofShapeMismatch,";
     """a universally quantified goal requires forall-introduction"");"; "}";
     "if (!(introduction->binder == quantified->binder)) {"; "return reject(RejectionKind::ProofShapeMismatch,";
     """evidence introduces a binder of type "" + describe(introduction->binder) +";
     """ but the goal quantifies over "" + describe(quantified->binder));"; "}"];
    ["locals.push_back(quantified->binder);"; "auto body =";
     "check_under(context, locals, assumptions, *quantified->body, *introduction->body, limits, depth + 1);";
     "locals.pop_back();"; "return body;"; "}"]]);
  (RImpI, [
    ["if (const auto* implication = std::get_if<Implies>(&proposition.node)) {";
     "const auto* introduction = std::get_if<ImplicationIntroduction>(&proof.node);"; "if (introduction == nullptr) {";
     "return reject(RejectionKind::ProofShapeMismatch, ""an implication goal requires implication-introduction"");"; "}";
     "if (!(*introduction->premise == *implication->premise)) {";
     "return reject(RejectionKind::ProofShapeMismatch, ""evidence assumes "" + describe(*introduction->premise) +";
     """ but the goal supposes "" +"; "describe(*implication->premise));"; "}"];
    ["assumptions.push_back(Assumption{*implication->premise, locals.size()});"; "auto body =";
     "check_under(context, locals, assumptions, *implication->conclusion, *introduction->body, limits, depth + 1);";
     "assumptions.pop_back();"; "return body;"; "}"]]);
  (RAndI, [
    ["if (const auto* conjunction = std::get_if<And>(&proposition.node)) {";
     "const auto* introduction = std::get_if<ConjunctionIntroduction>(&proof.node);"; "if (introduction == nullptr) {";
     "return reject(RejectionKind::ProofShapeMismatch, ""a conjunction goal requires conjunction-introduction"");"; "}";
     "if (auto left =";
     "check_under(context, locals, assumptions, *conjunction->left, *introduction->left, limits, depth + 1);";
     "!left) {"; "return left;"; "}"];
    ["return check_under(context, locals, assumptions, *conjunction->right, *introduction->right, limits, depth + 1);"; "}"]]);
  (ROrI, [["if (const auto* disjunction = std::get_if<Or>(&proposition.node)) {";
     "const auto* introduction = std::get_if<DisjunctionIntroduction>(&proof.node);"; "if (introduction == nullptr) {";
     "return reject(RejectionKind::ProofShapeMismatch,";
     """a disjunction goal is established by introducing one of its sides, or by """;
     """eliminating evidence for it"");"; "}";
     "const Proposition& side = introduction->right ? *disjunction->right : *disjunction->left;";
     "return check_under(context, locals, assumptions, side, *introduction->evidence, limits, depth + 1);"; "}"]]);
  (RNoFalse, [["if (std::holds_alternative<Falsity>(proposition.node)) {";
     "return reject(RejectionKind::ProofShapeMismatch,";
     """False has no introduction; it is established only by a hypothesis, by eliminating evidence """;
     """for it, or by linear arithmetic refuting the facts alone"");"; "}"]]);
  (RNoExists, [["if (std::holds_alternative<Exists>(proposition.node)) {";
     "return reject(RejectionKind::ProofShapeMismatch,";
     """an existential goal is established only by a witness, by a hypothesis, or by eliminating """;
     """evidence for it"");"; "}"]]);
  (RRefl, [["const auto& equality = std::get<Eq>(proposition.node);";
     "if (!std::holds_alternative<Reflexivity>(proof.node)) {"; "return reject(RejectionKind::ProofShapeMismatch,";
     """an equality goal is established by reflexivity, by a hypothesis, or by """;
     """eliminating evidence for it"");"; "}";
     "auto lhs = normalize(context, equality.lhs, limits);"; "if (!lhs) {";
     "return reject(RejectionKind::CoreFailure, describe(lhs.error().kind) + "": "" + lhs.error().detail);"; "}";
     "auto rhs = normalize(context, equality.rhs, limits);"; "if (!rhs) {";
     "return reject(RejectionKind::CoreFailure, describe(rhs.error().kind) + "": "" + rhs.error().detail);"; "}";
     "if (!(*lhs == *rhs)) {"; "return reject(RejectionKind::NotDefinitionallyEqual,";
     """reflexivity requires definitionally equal terms, but "" + describe(context, equality.lhs) +";
     """ reduces to "" + describe(context, *lhs) + "" while "" + describe(context, equality.rhs) +";
     """ reduces to "" + describe(context, *rhs));"; "}"; "return {};"; "}"]])].

Definition checker_code := list (checker_region * list nat).
Fixpoint compile_instructions (grammar : list (list string)) (index : nat) src
    : option (list nat * list string) :=
  match grammar with
  | [] => Some ([],src)
  | piece::rest => match public_consume piece src with
    | None => None
    | Some tail => match compile_instructions rest (S index) tail with
      | Some (code,remaining) => Some (index::code,remaining) | None => None end end end.
Fixpoint compile_regions grammar src : option checker_code :=
  match grammar with
  | [] => match src with [] => Some [] | _ => None end
  | (r,pieces)::rest => match compile_instructions pieces 0 src with
    | Some (code,tail) => match compile_regions rest tail with
      | Some program => Some ((r,code)::program) | None => None end
    | None => None end end.
Definition compile_checker_program src := compile_regions checker_grammar (normalize_checker_source src).
Definition canonical_code : checker_code := map (fun '(r,ps) => (r,seq 0 (List.length ps))) checker_grammar.
Definition render_checker_grammar (grammar : list (checker_region * list (list string))) : list string := List.concat (map (fun '(_,ps) => List.concat ps) grammar).
Lemma compile_instructions_exact : forall ps i src code rest,
  compile_instructions ps i src = Some (code,rest) ->
  code = seq i (List.length ps) /\ src = List.concat ps ++ rest.
Proof.
  induction ps as [|p ps IH]; intros i src code rest E; simpl in E.
  - inversion E; subst; auto.
  - destruct (public_consume p src) as [tail|] eqn:C; [|discriminate].
    destruct (compile_instructions ps (S i) tail) as [[cs remain]|] eqn:R; [|discriminate].
    apply IH in R as [K L]. apply public_consume_exact in C. inversion E; subst.
    split; [reflexivity|]. simpl. now rewrite app_assoc.
Qed.
Lemma compile_regions_exact : forall grammar src program,
  compile_regions grammar src = Some program ->
  program = map (fun '(r,ps) => (r,seq 0 (List.length ps))) grammar /\
  src = render_checker_grammar grammar.
Proof.
  induction grammar as [|[r ps] gs IH]; intros src program E; simpl in E.
  - destruct src; inversion E; auto.
  - destruct (compile_instructions ps 0 src) as [[cs tail]|] eqn:C; [|discriminate].
    destruct (compile_regions gs tail) as [p|] eqn:R; [|discriminate].
    apply compile_instructions_exact in C as [K L]. apply IH in R as [A B].
    inversion E; subst; split; reflexivity.
Qed.
Theorem compiled_checker_exact : forall src program,
  compile_checker_program src = Some program ->
  program = canonical_code /\ normalize_checker_source src = render_checker_grammar checker_grammar.
Proof. intros. apply compile_regions_exact in H. exact H. Qed.
Lemma compile_instructions_render : forall ps i tail,
  compile_instructions ps i (List.concat ps ++ tail) = Some (seq i (List.length ps),tail).
Proof.
  induction ps as [|p ps IH]; intros i tail; simpl; [reflexivity|].
  rewrite <- app_assoc, public_consume_append, IH. reflexivity.
Qed.
Lemma compile_regions_render : forall gs,
  compile_regions gs (render_checker_grammar gs) = Some (map (fun '(r,ps) => (r,seq 0 (List.length ps))) gs).
Proof.
  induction gs as [|[r ps] gs IH]; unfold render_checker_grammar in *; cbn [map List.concat compile_regions]; [reflexivity|].
  rewrite compile_instructions_render, IH. reflexivity.
Qed.
Theorem checker_grammar_complete : forall src,
  normalize_checker_source src = render_checker_grammar checker_grammar ->
  compile_checker_program src = Some canonical_code.
Proof. intros src E. unfold compile_checker_program, canonical_code. rewrite E. apply compile_regions_render. Qed.
