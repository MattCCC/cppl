(* Full raw-source admission for Reader, finish and polynomial. The existing
   Reader evaluator supplies their represented-value execution; source matching
   does not verify C++ overload resolution, the ABI, or the library binary. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeBudget
  NativePolynomialExecution NativePolynomialReader.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition polynomial_reader_source : list string := [
  "class Reader {";
  "  public:";
  "    Reader(IntType type, const CoreLimits& limits, std::uint64_t& steps)";
  "        : type_(type),";
  "          limits_(limits),";
  "          steps_(steps) {}";
  "";
  "    std::expected<Work, CoreError> read(const Term& term, std::uint32_t depth) {";
  "        if (depth > limits_.max_term_depth) {";
  "            return fail(CoreErrorKind::DepthLimitExceeded, ""arithmetic nests deeper than the core allows"");";
  "        }";
  "        if (auto spent = spend(1); !spent) {";
  "            return std::unexpected(spent.error());";
  "        }";
  "";
  "        Work work{type_, {}, 0};";
  "        if (const auto* literal = std::get_if<Literal>(&term.node); literal != nullptr && literal->type == type_) {";
  "            auto constant = coefficient_of(type_, literal->value);";
  "            if (!constant) {";
  "                return std::unexpected(constant.error());";
  "            }";
  "            work.constant = *constant;";
  "            return work;";
  "        }";
  "        if (const auto* primitive = std::get_if<Prim>(&term.node);";
  "            primitive != nullptr && is_arithmetic(primitive->op) && primitive->type == type_ &&";
  "            primitive->arguments.size() == 2) {";
  "            auto lhs = read(primitive->arguments[0], depth + 1);";
  "            if (!lhs) {";
  "                return lhs;";
  "            }";
  "            auto rhs = read(primitive->arguments[1], depth + 1);";
  "            if (!rhs) {";
  "                return rhs;";
  "            }";
  "            // The sums are named before the call that moves one of them: at";
  "            // most one argument expression then does more than name an object,";
  "            // so the order in which the argument expressions are evaluated";
  "            // decides nothing.";
  "            switch (primitive->op) {";
  "                case PrimOp::AddWrap: {";
  "                    Work& into = *lhs;";
  "                    const Work& added = *rhs;";
  "                    return sum(std::move(into), added, Wide{1});";
  "                }";
  "                case PrimOp::SubWrap: {";
  "                    // Subtracting is adding the additive inverse, -1 * rhs.";
  "                    Work& into = *lhs;";
  "                    const Work& added = *rhs;";
  "                    return sum(std::move(into), added, minus_one(type_));";
  "                }";
  "                default:";
  "                    return product(*lhs, *rhs);";
  "            }";
  "        }";
  "        // Anything else of this type is opaque: a factor of degree one.";
  "        // One copy of the term. A braced list would make two: one into the";
  "        // list and one out of it.";
  "        std::vector<Term> factor;";
  "        factor.reserve(1);";
  "        factor.push_back(term);";
  "        work.terms.try_emplace(std::move(factor), Wide{1});";
  "        return work;";
  "    }";
  "";
  "    std::expected<Work, CoreError> sum(Work into, const Work& added, Wide scale) {";
  "        for (const auto& [factors, coefficient] : added.terms) {";
  "            auto scaled = ring_multiply(type_, coefficient, scale);";
  "            if (!scaled) {";
  "                return std::unexpected(scaled.error());";
  "            }";
  "            if (auto added_term = accumulate(into, factors, *scaled); !added_term) {";
  "                return std::unexpected(added_term.error());";
  "            }";
  "        }";
  "        auto scaled = ring_multiply(type_, added.constant, scale);";
  "        if (!scaled) {";
  "            return std::unexpected(scaled.error());";
  "        }";
  "        auto constant = ring_add(type_, into.constant, *scaled);";
  "        if (!constant) {";
  "            return std::unexpected(constant.error());";
  "        }";
  "        into.constant = *constant;";
  "        return into;";
  "    }";
  "";
  "    std::expected<Work, CoreError> product(const Work& lhs, const Work& rhs) {";
  "        Work result{type_, {}, 0};";
  "        // The rows of each operand where they lie, and its constant as a row";
  "        // without factors. Neither operand changes while the product is made.";
  "        const std::vector<Term> none;";
  "        const auto each = [&none](const Work& work) {";
  "            std::vector<std::pair<const std::vector<Term>*, Wide>> terms;";
  "            terms.reserve(work.terms.size() + 1);";
  "            for (const auto& [factors, coefficient] : work.terms) {";
  "                terms.emplace_back(&factors, coefficient);";
  "            }";
  "            if (work.constant != 0) {";
  "                terms.emplace_back(&none, work.constant);";
  "            }";
  "            return terms;";
  "        };";
  "        const auto left = each(lhs);";
  "        const auto right = each(rhs);";
  "        for (const auto& [left_row, left_coefficient] : left) {";
  "            for (const auto& [right_row, right_coefficient] : right) {";
  "                const std::vector<Term>& left_factors = *left_row;";
  "                const std::vector<Term>& right_factors = *right_row;";
  "                if (auto spent = spend(1); !spent) {";
  "                    return std::unexpected(spent.error());";
  "                }";
  "                if (left_factors.size() + right_factors.size() > limits_.max_monomial_degree) {";
  "                    return fail(CoreErrorKind::NormalizationBudgetExhausted,";
  "                                ""a monomial has more than "" + std::to_string(limits_.max_monomial_degree) + "" factors"");";
  "                }";
  "                std::vector<Term> factors;";
  "                factors.reserve(left_factors.size() + right_factors.size());";
  "                std::ranges::merge(left_factors, right_factors, std::back_inserter(factors),";
  "                                   [](const Term& a, const Term& b) { return std::is_lt(compare(a, b)); });";
  "                auto coefficient = ring_multiply(type_, left_coefficient, right_coefficient);";
  "                if (!coefficient) {";
  "                    return std::unexpected(coefficient.error());";
  "                }";
  "                if (auto added = accumulate(result, std::move(factors), *coefficient); !added) {";
  "                    return std::unexpected(added.error());";
  "                }";
  "            }";
  "        }";
  "        return result;";
  "    }";
  "";
  "  private:";
  "    std::expected<void, CoreError> spend(std::uint64_t amount) {";
  "        if (steps_ > limits_.max_normalization_steps || amount > limits_.max_normalization_steps - steps_) {";
  "            return fail(CoreErrorKind::NormalizationBudgetExhausted, ""normalization exceeded its step budget"");";
  "        }";
  "        steps_ += amount;";
  "        return {};";
  "    }";
  "";
  "    // `coefficient` is already a coefficient of the type: ring arithmetic";
  "    // produced it. A new row takes the factors as they are given: it copies";
  "    // those of another polynomial and moves those a product has just merged.";
  "    template <class Factors>";
  "    std::expected<void, CoreError> accumulate(Work& into, Factors&& factors, Wide coefficient) {";
  "        if (coefficient == 0) {";
  "            return {};";
  "        }";
  "        if (factors.empty()) {";
  "            auto constant = ring_add(type_, into.constant, coefficient);";
  "            if (!constant) {";
  "                return std::unexpected(constant.error());";
  "            }";
  "            into.constant = *constant;";
  "            return {};";
  "        }";
  "        auto [entry, inserted] = into.terms.try_emplace(std::forward<Factors>(factors), Wide{0});";
  "        auto combined = ring_add(type_, entry->second, coefficient);";
  "        if (!combined) {";
  "            return std::unexpected(combined.error());";
  "        }";
  "        entry->second = *combined;";
  "        if (entry->second == 0) {";
  "            into.terms.erase(entry);";
  "        }";
  "        if (into.terms.size() > limits_.max_polynomial_terms) {";
  "            return fail(CoreErrorKind::NormalizationBudgetExhausted,";
  "                        ""a polynomial has more than "" + std::to_string(limits_.max_polynomial_terms) + "" terms"");";
  "        }";
  "        return {};";
  "    }";
  "";
  "    IntType type_;";
  "    const CoreLimits& limits_;";
  "    std::uint64_t& steps_;";
  "};"
].
Definition polynomial_finish_source : list string := [
  "Polynomial finish(const Work& work) {";
  "    Polynomial polynomial{work.type, {}, work.constant};";
  "    polynomial.monomials.reserve(work.terms.size());";
  "    for (const auto& [factors, coefficient] : work.terms) {";
  "        polynomial.monomials.push_back(Monomial{factors, coefficient});";
  "    }";
  "    return polynomial;";
  "}"
].
Definition polynomial_entry_source : list string := [
  "std::expected<Polynomial, CoreError> polynomial(const Term& normal, IntType type, const CoreLimits& limits) {";
  "    if (!is_supported(type)) {";
  "        return fail(CoreErrorKind::MalformedType, ""polynomial over an unsupported integer type"");";
  "    }";
  "    std::uint64_t steps = 0;";
  "    Reader reader(type, limits, steps);";
  "    auto work = reader.read(normal, 0);";
  "    if (!work) {";
  "        return std::unexpected(work.error());";
  "    }";
  "    return finish(*work);";
  "}"
].

Definition source_lines_equal (a b : list string) : bool :=
  if list_eq_dec string_dec a b then true else false.
Lemma source_lines_equal_exact : forall a b, source_lines_equal a b = true <-> a = b.
Proof. intros. unfold source_lines_equal. destruct (list_eq_dec string_dec a b); split; intros; try assumption; try reflexivity; congruence. Qed.
Definition compile_polynomial_source read_src finish_src entry_src :=
  source_lines_equal read_src polynomial_reader_source &&
  source_lines_equal finish_src polynomial_finish_source &&
  source_lines_equal entry_src polynomial_entry_source.
Theorem compile_polynomial_source_exact : forall rs fs es,
  compile_polynomial_source rs fs es = true <->
  rs = polynomial_reader_source /\ fs = polynomial_finish_source /\ es = polynomial_entry_source.
Proof.
  intros. unfold compile_polynomial_source. repeat rewrite andb_true_iff.
  repeat rewrite source_lines_equal_exact. tauto.
Qed.
Inductive polynomial_source_result :=
| PolynomialSyntaxRefused
| PolynomialUnsupportedType
| PolynomialUnrepresentableDepth
| PolynomialRunRefused
| PolynomialReturned : poly -> Z -> polynomial_source_result.

(* The public kernel rejects the maximum uint32 depth before using recursive
   helpers. A standalone call outside that policy is not modeled as a proved
   execution. Resource failures in Reader are still represented by None. *)
Definition execute_polynomial_source rs fs es w s depth degree max_terms limit t :=
  if compile_polynomial_source rs fs es then
    if int_ty_ok w s then
      if Z.of_nat depth <? uint32_max then
        match read_run_at w s limit degree max_terms (S depth) 0 t with
        | Some (p,used) => PolynomialReturned p used
        | None => PolynomialRunRefused end
      else PolynomialUnrepresentableDepth
    else PolynomialUnsupportedType
  else PolynomialSyntaxRefused.
Theorem polynomial_source_refines : forall rs fs es w s depth degree max_terms limit t p used,
  0 <= limit <= uint64_max ->
  execute_polynomial_source rs fs es w s depth degree max_terms limit t = PolynomialReturned p used ->
  rs = polynomial_reader_source /\ fs = polynomial_finish_source /\ es = polynomial_entry_source /\
  int_ty_ok w s = true /\ Z.of_nat depth < uint32_max /\
  p = read w s t /\ 0 <= used <= limit.
Proof.
  intros rs fs es w s depth degree max_terms limit t p used B E.
  unfold execute_polynomial_source in E.
  destruct (compile_polynomial_source rs fs es) eqn:SRC; [|discriminate].
  destruct (int_ty_ok w s) eqn:Ty; [|discriminate].
  destruct (Z.of_nat depth <? uint32_max) eqn:D; [|discriminate].
  destruct (read_run_at w s limit degree max_terms (S depth) 0 t) as [[q z]|] eqn:R; [|discriminate].
  inversion E; subst q z. apply compile_polynomial_source_exact in SRC as [S1 [S2 S3]]. apply Z.ltb_lt in D.
  pose proof (admitted_coefficient_modulus w s Ty) as M.
  pose proof (reader_read_refines_at w s limit degree max_terms M B (S depth) 0 t p used ltac:(lia) R) as [Value Steps].
  split; [exact S1|]. split; [exact S2|]. split; [exact S3|].
  split; [reflexivity|]. split; [exact D|]. split; assumption.
Qed.
Theorem polynomial_source_mutation_refused : forall rs fs es w s depth degree max_terms limit t,
  (rs <> polynomial_reader_source \/ fs <> polynomial_finish_source \/ es <> polynomial_entry_source) ->
  execute_polynomial_source rs fs es w s depth degree max_terms limit t = PolynomialSyntaxRefused.
Proof.
  intros. unfold execute_polynomial_source. destruct (compile_polynomial_source rs fs es) eqn:C; [|reflexivity].
  apply compile_polynomial_source_exact in C. tauto.
Qed.
Theorem polynomial_source_executes_reader : forall rs fs es w s depth degree max_terms limit t p used,
  compile_polynomial_source rs fs es = true -> int_ty_ok w s = true -> Z.of_nat depth < uint32_max ->
  read_run_at w s limit degree max_terms (S depth) 0 t = Some (p,used) ->
  execute_polynomial_source rs fs es w s depth degree max_terms limit t = PolynomialReturned p used.
Proof. intros. unfold execute_polynomial_source. apply Z.ltb_lt in H1. now rewrite H,H0,H1,H2. Qed.
(* Reader directly emplaces an opaque factor: zero term/degree cap is only
   tested on subsequent accumulation/product paths, not this root case. *)
Example opaque_root_with_zero_caps :
  execute_polynomial_source polynomial_reader_source polynomial_finish_source polynomial_entry_source
    8%nat true 0%nat 0%nat 0%nat 1 (Var 0%nat) = PolynomialReturned (atom (Var 0%nat)) 1.
Proof. vm_compute. reflexivity. Qed.
Example reader_pair_respects_zero_degree :
  execute_polynomial_source polynomial_reader_source polynomial_finish_source polynomial_entry_source
    8%nat true 2%nat 0%nat 256%nat 10 (Prim MulWrap 8%nat true [Var 0%nat;Var 1%nat]) = PolynomialRunRefused.
Proof. vm_compute. reflexivity. Qed.
