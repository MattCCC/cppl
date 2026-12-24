(* Closed grammar for the substitution translation unit. Every production
   names a specific C++ control-flow region, whose successful operational
   meaning is in NativeSubstitutionExecution. No unrecognized source line
   may be discarded. This is not a general C++ parser or a proof of the
   standard library implementation. *)
From Stdlib Require Import List String Bool Arith.
From CppL Require Import Syntax Typing NativeBoxSource NativeBuilderGrammar
  NativeSubstitutionExecution.
Import ListNotations.
Local Open Scope string_scope.

Inductive substitution_piece :=
| Preamble
| IndexAdd
| TermShiftEntry
| ShiftVar
| ShiftCall
| ShiftPrim
| ShiftProj
| ShiftElem
| ShiftFloatPrim
| ShiftLiteral
| PropShiftEntry
| ShiftAll
| ShiftImp
| ShiftAnd
| ShiftOr
| ShiftFalse
| ShiftEx
| ShiftEq
| TermInstEntry
| InstVar
| InstCall
| InstPrim
| InstProj
| InstElem
| InstFloatPrim
| InstLiteral
| PropInstEntry
| InstAll
| InstImp
| InstAnd
| InstOr
| InstFalse
| InstEx
| InstEq
| EndNamespace
.

Definition syntax_Preamble : list string := [
  "#include ""cppl/kernel/substitution.hpp""";
  "";
  "#include ""cppl/kernel/proposition.hpp""";
  "#include ""cppl/kernel/term.hpp""";
  "#include ""cppl/kernel/term_rebuild.hpp""";
  "";
  "#include <cstdint>";
  "#include <limits>";
  "#include <utility>";
  "#include <variant>";
  "#include <vector>";
  "";
  "namespace cppl::kernel {";
  "";
  "namespace {";
  ""
].

Definition syntax_IndexAdd : list string := [
  "std::uint32_t checked_index_add(std::uint32_t index, std::uint32_t amount) {";
  "    if (amount > std::numeric_limits<std::uint32_t>::max() - index) {";
  "        throw SubstitutionOverflow{};";
  "    }";
  "    return index + amount;";
  "}";
  "";
  "} // namespace";
  ""
].

Definition syntax_TermShiftEntry : list string := [
  "Term shift(const Term& term, std::uint32_t amount, std::uint32_t cutoff) {";
  "    if (amount == 0) {";
  "        return term;";
  "    }";
  ""
].

Definition syntax_ShiftVar : list string := [
  "    if (const auto* variable = std::get_if<Var>(&term.node)) {";
  "        if (variable->index.value < cutoff) {";
  "            return term;";
  "        }";
  "        return Term::variable(VarIndex{checked_index_add(variable->index.value, amount)});";
  "    }";
  ""
].

Definition syntax_ShiftCall : list string := [
  "    if (const auto* call = std::get_if<Call>(&term.node)) {";
  "        std::vector<Term> arguments;";
  "        arguments.reserve(call->arguments.size());";
  "        for (const Term& argument : call->arguments) {";
  "            arguments.push_back(shift(argument, amount, cutoff));";
  "        }";
  "        return Term::call(call->callee, std::move(arguments));";
  "    }";
  ""
].

Definition syntax_ShiftPrim : list string := [
  "    if (const auto* primitive = std::get_if<Prim>(&term.node)) {";
  "        std::vector<Term> arguments;";
  "        arguments.reserve(primitive->arguments.size());";
  "        for (const Term& argument : primitive->arguments) {";
  "            arguments.push_back(shift(argument, amount, cutoff));";
  "        }";
  "        // Named before the call that moves `arguments`: at most one argument";
  "        // expression then does more than name an object, so the order in which";
  "        // the argument expressions are evaluated decides nothing.";
  "        const PrimOp& op = primitive->op;";
  "        return Term::primitive(op, primitive->type, std::move(arguments));";
  "    }";
  ""
].

Definition syntax_ShiftProj : list string := [
  "    if (const auto* projection = std::get_if<Projection>(&term.node)) {";
  "        auto result = detail::empty_term_node(*projection);";
  "        result.arguments.reserve(projection->arguments.size());";
  "        for (const auto& child : projection->arguments)";
  "            result.arguments.push_back(shift(child, amount, cutoff));";
  "        return Term{std::move(result)};";
  "    }";
  ""
].

Definition syntax_ShiftElem : list string := [
  "    if (const auto* element = std::get_if<Element>(&term.node)) {";
  "        auto result = detail::empty_term_node(*element);";
  "        result.arguments.reserve(element->arguments.size());";
  "        for (const auto& child : element->arguments)";
  "            result.arguments.push_back(shift(child, amount, cutoff));";
  "        return Term{std::move(result)};";
  "    }";
  ""
].

Definition syntax_ShiftFloatPrim : list string := [
  "    if (const auto* primitive = std::get_if<FloatPrim>(&term.node)) {";
  "        auto result = detail::empty_term_node(*primitive);";
  "        result.arguments.reserve(primitive->arguments.size());";
  "        for (const auto& child : primitive->arguments)";
  "            result.arguments.push_back(shift(child, amount, cutoff));";
  "        return Term{std::move(result)};";
  "    }";
  ""
].

Definition syntax_ShiftLiteral : list string := [
  "    // A literal, integer or float, denotes the same value under any binder.";
  "    return term;";
  "}";
  ""
].

Definition syntax_PropShiftEntry : list string := [
  "Proposition shift(const Proposition& proposition, std::uint32_t amount, std::uint32_t cutoff) {";
  "    if (amount == 0) {";
  "        return proposition;";
  "    }";
  ""
].

Definition syntax_ShiftAll : list string := [
  "    if (const auto* quantified = std::get_if<Forall>(&proposition.node)) {";
  "        return Proposition::for_all(quantified->binder, shift(*quantified->body, amount, checked_index_add(cutoff, 1)));";
  "    }";
  ""
].

Definition syntax_ShiftImp : list string := [
  "    if (const auto* implication = std::get_if<Implies>(&proposition.node)) {";
  "        return Proposition::implication(shift(*implication->premise, amount, cutoff),";
  "                                        shift(*implication->conclusion, amount, cutoff));";
  "    }";
  ""
].

Definition syntax_ShiftAnd : list string := [
  "    if (const auto* conjunction = std::get_if<And>(&proposition.node)) {";
  "        return Proposition::conjunction(shift(*conjunction->left, amount, cutoff),";
  "                                        shift(*conjunction->right, amount, cutoff));";
  "    }";
  ""
].

Definition syntax_ShiftOr : list string := [
  "    if (const auto* disjunction = std::get_if<Or>(&proposition.node)) {";
  "        return Proposition::disjunction(shift(*disjunction->left, amount, cutoff),";
  "                                        shift(*disjunction->right, amount, cutoff));";
  "    }";
  ""
].

Definition syntax_ShiftFalse : list string := [
  "    if (std::holds_alternative<Falsity>(proposition.node)) {";
  "        return proposition; // it mentions no variable";
  "    }";
  ""
].

Definition syntax_ShiftEx : list string := [
  "    if (const auto* existential = std::get_if<Exists>(&proposition.node)) {";
  "        return Proposition::exists(existential->binder,";
  "                                   shift(*existential->body, amount, checked_index_add(cutoff, 1)));";
  "    }";
  ""
].

Definition syntax_ShiftEq : list string := [
  "    const auto& equality = std::get<Eq>(proposition.node);";
  "    return Proposition::equality(equality.type, shift(equality.lhs, amount, cutoff),";
  "                                 shift(equality.rhs, amount, cutoff));";
  "}";
  ""
].

Definition syntax_TermInstEntry : list string := [
  "Term instantiate(const Term& body, const Term& argument, std::uint32_t depth) {"
].

Definition syntax_InstVar : list string := [
  "    if (const auto* variable = std::get_if<Var>(&body.node)) {";
  "        if (variable->index.value == depth) {";
  "            return shift(argument, depth, 0);";
  "        }";
  "        if (variable->index.value > depth) {";
  "            return Term::variable(VarIndex{variable->index.value - 1});";
  "        }";
  "        return body;";
  "    }";
  ""
].

Definition syntax_InstCall : list string := [
  "    if (const auto* call = std::get_if<Call>(&body.node)) {";
  "        std::vector<Term> arguments;";
  "        arguments.reserve(call->arguments.size());";
  "        for (const Term& nested : call->arguments) {";
  "            arguments.push_back(instantiate(nested, argument, depth));";
  "        }";
  "        return Term::call(call->callee, std::move(arguments));";
  "    }";
  ""
].

Definition syntax_InstPrim : list string := [
  "    if (const auto* primitive = std::get_if<Prim>(&body.node)) {";
  "        std::vector<Term> arguments;";
  "        arguments.reserve(primitive->arguments.size());";
  "        for (const Term& nested : primitive->arguments) {";
  "            arguments.push_back(instantiate(nested, argument, depth));";
  "        }";
  "        // Named before the call, as in `shift`.";
  "        const PrimOp& op = primitive->op;";
  "        return Term::primitive(op, primitive->type, std::move(arguments));";
  "    }";
  ""
].

Definition syntax_InstProj : list string := [
  "    if (const auto* projection = std::get_if<Projection>(&body.node)) {";
  "        auto result = detail::empty_term_node(*projection);";
  "        result.arguments.reserve(projection->arguments.size());";
  "        for (const auto& child : projection->arguments)";
  "            result.arguments.push_back(instantiate(child, argument, depth));";
  "        return Term{std::move(result)};";
  "    }";
  ""
].

Definition syntax_InstElem : list string := [
  "    if (const auto* element = std::get_if<Element>(&body.node)) {";
  "        auto result = detail::empty_term_node(*element);";
  "        result.arguments.reserve(element->arguments.size());";
  "        for (const auto& child : element->arguments)";
  "            result.arguments.push_back(instantiate(child, argument, depth));";
  "        return Term{std::move(result)};";
  "    }";
  ""
].

Definition syntax_InstFloatPrim : list string := [
  "    if (const auto* primitive = std::get_if<FloatPrim>(&body.node)) {";
  "        auto result = detail::empty_term_node(*primitive);";
  "        result.arguments.reserve(primitive->arguments.size());";
  "        for (const auto& child : primitive->arguments)";
  "            result.arguments.push_back(instantiate(child, argument, depth));";
  "        return Term{std::move(result)};";
  "    }";
  ""
].

Definition syntax_InstLiteral : list string := [
  "    return body;";
  "}";
  ""
].

Definition syntax_PropInstEntry : list string := [
  "Proposition instantiate(const Proposition& body, const Term& argument, std::uint32_t depth) {"
].

Definition syntax_InstAll : list string := [
  "    if (const auto* quantified = std::get_if<Forall>(&body.node)) {";
  "        return Proposition::for_all(quantified->binder,";
  "                                    instantiate(*quantified->body, argument, checked_index_add(depth, 1)));";
  "    }";
  ""
].

Definition syntax_InstImp : list string := [
  "    if (const auto* implication = std::get_if<Implies>(&body.node)) {";
  "        return Proposition::implication(instantiate(*implication->premise, argument, depth),";
  "                                        instantiate(*implication->conclusion, argument, depth));";
  "    }";
  ""
].

Definition syntax_InstAnd : list string := [
  "    if (const auto* conjunction = std::get_if<And>(&body.node)) {";
  "        return Proposition::conjunction(instantiate(*conjunction->left, argument, depth),";
  "                                        instantiate(*conjunction->right, argument, depth));";
  "    }";
  ""
].

Definition syntax_InstOr : list string := [
  "    if (const auto* disjunction = std::get_if<Or>(&body.node)) {";
  "        return Proposition::disjunction(instantiate(*disjunction->left, argument, depth),";
  "                                        instantiate(*disjunction->right, argument, depth));";
  "    }";
  ""
].

Definition syntax_InstFalse : list string := [
  "    if (std::holds_alternative<Falsity>(body.node)) {";
  "        return body;";
  "    }";
  ""
].

Definition syntax_InstEx : list string := [
  "    if (const auto* existential = std::get_if<Exists>(&body.node)) {";
  "        return Proposition::exists(existential->binder,";
  "                                   instantiate(*existential->body, argument, checked_index_add(depth, 1)));";
  "    }";
  ""
].

Definition syntax_InstEq : list string := [
  "    const auto& equality = std::get<Eq>(body.node);";
  "    return Proposition::equality(equality.type, instantiate(equality.lhs, argument, depth),";
  "                                 instantiate(equality.rhs, argument, depth));";
  "}";
  ""
].

Definition syntax_EndNamespace : list string := [
  "} // namespace cppl::kernel"
].

Definition piece_source (p : substitution_piece) : list string :=
  match p with
  | Preamble => syntax_Preamble
  | IndexAdd => syntax_IndexAdd
  | TermShiftEntry => syntax_TermShiftEntry
  | ShiftVar => syntax_ShiftVar
  | ShiftCall => syntax_ShiftCall
  | ShiftPrim => syntax_ShiftPrim
  | ShiftProj => syntax_ShiftProj
  | ShiftElem => syntax_ShiftElem
  | ShiftFloatPrim => syntax_ShiftFloatPrim
  | ShiftLiteral => syntax_ShiftLiteral
  | PropShiftEntry => syntax_PropShiftEntry
  | ShiftAll => syntax_ShiftAll
  | ShiftImp => syntax_ShiftImp
  | ShiftAnd => syntax_ShiftAnd
  | ShiftOr => syntax_ShiftOr
  | ShiftFalse => syntax_ShiftFalse
  | ShiftEx => syntax_ShiftEx
  | ShiftEq => syntax_ShiftEq
  | TermInstEntry => syntax_TermInstEntry
  | InstVar => syntax_InstVar
  | InstCall => syntax_InstCall
  | InstPrim => syntax_InstPrim
  | InstProj => syntax_InstProj
  | InstElem => syntax_InstElem
  | InstFloatPrim => syntax_InstFloatPrim
  | InstLiteral => syntax_InstLiteral
  | PropInstEntry => syntax_PropInstEntry
  | InstAll => syntax_InstAll
  | InstImp => syntax_InstImp
  | InstAnd => syntax_InstAnd
  | InstOr => syntax_InstOr
  | InstFalse => syntax_InstFalse
  | InstEx => syntax_InstEx
  | InstEq => syntax_InstEq
  | EndNamespace => syntax_EndNamespace
  end.

Definition substitution_program : list substitution_piece := [
  Preamble; IndexAdd; TermShiftEntry; ShiftVar; ShiftCall; ShiftPrim; ShiftProj; ShiftElem; ShiftFloatPrim; ShiftLiteral; PropShiftEntry; ShiftAll; ShiftImp; ShiftAnd; ShiftOr; ShiftFalse; ShiftEx; ShiftEq; TermInstEntry; InstVar; InstCall; InstPrim; InstProj; InstElem; InstFloatPrim; InstLiteral; PropInstEntry; InstAll; InstImp; InstAnd; InstOr; InstFalse; InstEx; InstEq; EndNamespace
].

Definition substitution_header : list string := [
  "#pragma once";
  "";
  "#include ""cppl/kernel/proposition.hpp""";
  "#include ""cppl/kernel/term.hpp""";
  "";
  "#include <cstdint>";
  "";
  "namespace cppl::kernel {";
  "";
  "// Thrown only if a de Bruijn index or binder depth cannot be represented.";
  "// The public proof checker catches this and rejects the evidence.";
  "struct SubstitutionOverflow {};";
  "";
  "// Raises every variable free at or above `cutoff` by `amount`.";
  "//";
  "// A term stated outside a binder means something different underneath it: the";
  "// binder shifts every enclosing index by one. Shifting restates the term for";
  "// the deeper context so that moving it there changes nothing about which";
  "// binders its variables denote.";
  "[[nodiscard]] Term shift(const Term& term, std::uint32_t amount, std::uint32_t cutoff = 0);";
  "";
  "// The same restatement for a proposition, needed where one is carried across a";
  "// binder: a premise assumed outside a quantifier is used underneath it.";
  "[[nodiscard]] Proposition shift(const Proposition& proposition, std::uint32_t amount, std::uint32_t cutoff = 0);";
  "";
  "// Replaces the binder `depth` levels out with `argument`, lowering the";
  "// variables above it to close the gap the binder leaves.";
  "//";
  "// `argument` is stated outside that binder, so it is shifted by the number of";
  "// binders it descends through. That is what makes the substitution capture";
  "// safe: a variable the argument mentions keeps denoting the binder it denoted";
  "// before, and never the one it lands underneath.";
  "[[nodiscard]] Term instantiate(const Term& body, const Term& argument, std::uint32_t depth = 0);";
  "";
  "[[nodiscard]] Proposition instantiate(const Proposition& body, const Term& argument, std::uint32_t depth = 0);";
  "";
  "} // namespace cppl::kernel"
].

Definition productions : list (list string * substitution_piece) :=
  map (fun p => (piece_source p,p)) substitution_program.

Fixpoint parse_substitution (fuel : nat) (src : list string) : option (list substitution_piece) :=
  match src with
  | [] => Some []
  | _::_ => match fuel with
    | O => None
    | S k => match read_production productions src with
      | Some (p,tail) => option_map (cons p) (parse_substitution k tail)
      | None => None end
    end
  end.

Lemma substitution_production_exact : forall src p tail,
  read_production productions src = Some (p,tail) ->
  src = (piece_source p ++ tail)%list.
Proof.
  intros src p tail E. apply read_production_exact in E as [prefix [I S]].
  unfold productions in I. apply in_map_iff in I as [q [Q _]].
  inversion Q; subst. reflexivity.
Qed.
Theorem parse_substitution_consumes : forall fuel src code,
  parse_substitution fuel src = Some code -> src = List.concat (map piece_source code).
Proof.
  induction fuel as [|fuel IH]; intros [|x xs] code E; cbn [parse_substitution] in E.
  - inversion E. reflexivity.
  - discriminate.
  - inversion E. reflexivity.
  - destruct (read_production productions (x::xs)) as [[p tail]|] eqn:R; [|discriminate].
    destruct (parse_substitution fuel tail) as [rest|] eqn:P; cbn [option_map] in E; [|discriminate].
    injection E as <-. cbn [map List.concat]. rewrite <- (IH _ _ P). now apply substitution_production_exact in R.
Qed.
Definition substitution_piece_dec : forall x y : substitution_piece, {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition compile_substitution (src hdr : list string) : option (list substitution_piece) :=
  if lines_eqb hdr substitution_header then
    match parse_substitution (S (List.length substitution_program)) src with
    | Some code => if list_eq_dec substitution_piece_dec code substitution_program then Some code else None
    | None => None end
  else None.
Theorem compile_substitution_exact : forall src hdr code,
  compile_substitution src hdr = Some code ->
  hdr = substitution_header /\ code = substitution_program /\ src = List.concat (map piece_source code).
Proof.
  intros src hdr code E. unfold compile_substitution in E.
  destruct (lines_eqb hdr substitution_header) eqn:H; [|discriminate].
  destruct (parse_substitution (S (List.length substitution_program)) src) as [ps|] eqn:P; [|discriminate].
  destruct (list_eq_dec substitution_piece_dec ps substitution_program) as [C|C]; [|discriminate].
  injection E as <-. split; [now apply lines_eqb_exact|]. split; [exact C|now apply parse_substitution_consumes in P].
Qed.

(* Typed calls in the represented subset. A native uint32_t bound is fixed;
   the relation does not claim that arbitrary malformed C++ objects decode. *)
Definition sub_word_bound : nat := Nat.pow 2 32.
Inductive substitution_call :=
| CallTermShift : nat -> nat -> term -> substitution_call
| CallTermInst : term -> nat -> term -> substitution_call
| CallPropShift : nat -> nat -> prop -> substitution_call
| CallPropInst : term -> nat -> prop -> substitution_call.
Inductive substitution_result := ResultTerm : term -> substitution_result | ResultProp : prop -> substitution_result.
Definition substitution_run (m : nat) call result : Prop :=
  match call,result with
  | CallTermShift n c t, ResultTerm u => native_term_shift m n c t u
  | CallTermInst a k t, ResultTerm u => native_term_inst m a k t u
  | CallPropShift n c P, ResultProp Q => native_prop_shift m n c P Q
  | CallPropInst a k P, ResultProp Q => native_prop_inst m a k P Q
  | _,_ => False end.
Definition substitution_contract call result : Prop :=
  match call,result with
  | CallTermShift n c t, ResultTerm u => u = shift n c t
  | CallTermInst a k t, ResultTerm u => u = inst a k t
  | CallPropShift n c P, ResultProp Q => Q = pshift n c P
  | CallPropInst a k P, ResultProp Q => Q = pinst a k P
  | _,_ => False end.
Definition substitution_source_return src hdr call result : Prop :=
  compile_substitution src hdr = Some substitution_program /\
  substitution_run sub_word_bound call result.
Theorem admitted_substitution_execution_refines : forall src hdr call result,
  substitution_source_return src hdr call result -> substitution_contract call result.
Proof.
  intros src hdr [n c t|a k t|n c P|a k P] [u|Q] [_ R]; cbn [substitution_run substitution_contract] in *;
    try contradiction; eauto using native_term_shift_refines, native_term_inst_refines,
      native_prop_shift_refines, native_prop_inst_refines.
Qed.
