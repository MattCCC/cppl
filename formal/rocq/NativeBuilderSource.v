(* Source fixtures for the capture regression, and linked execution through
   the syntax-directed compiler and operational machine. These fixtures no
   longer choose the semantic evaluator by whole-method equality. Full
   standard-library, compiler and complete-kernel semantics remain open. *)
From Stdlib Require Import List String Bool ZArith Lia.
From CppL Require Import Linear Certificate NativeBoxSource NativeBuilderArithmetic
  NativeBuilderMachine NativeBuilderGrammar NativeMapOrder.
Import ListNotations.
Local Open Scope string_scope.
Definition builder_source_scaled : list string := [
  "    static std::expected<Expression, CoreError> scaled(const Expression& expression, Wide factor) {";
  "        Expression result;";
  "        for (const auto& [variable, coefficient] : expression.terms) {";
  "            Wide product = 0;";
  "            if (!multiply(coefficient, factor, product)) {";
  "                return fail(""an arithmetic coefficient overflows the core's integers"");";
  "            }";
  "            if (product != 0) {";
  "                result.terms.emplace(variable, product);";
  "            }";
  "        }";
  "        if (!multiply(expression.constant, factor, result.constant)) {";
  "            return fail(""an arithmetic constant overflows the core's integers"");";
  "        }";
  "        return result;";
  "    }"
].

Definition builder_source_subtract : list string := [
  "    static std::expected<Expression, CoreError> subtract(const Expression& lhs, const Expression& rhs) {";
  "        Expression result = lhs;";
  "        for (const auto& [variable, coefficient] : rhs.terms) {";
  "            Wide& entry = result.terms[variable];";
  "            if (!subtract_wide(entry, coefficient)) {";
  "                return fail(""an arithmetic coefficient overflows the core's integers"");";
  "            }";
  "            if (entry == 0) {";
  "                result.terms.erase(variable);";
  "            }";
  "        }";
  "        if (!subtract_wide(result.constant, rhs.constant)) {";
  "            return fail(""an arithmetic constant overflows the core's integers"");";
  "        }";
  "        return result;";
  "    }"
].

Definition builder_source_finish : list string := [
  "    static std::expected<LinearConstraint, CoreError> finish(const Expression& expression, Wide extra) {";
  "        LinearConstraint constraint;";
  "        for (const auto& [variable, coefficient] : expression.terms) {";
  "            if (coefficient != 0) {";
  "                constraint.terms.emplace_back(variable, coefficient);";
  "            }";
  "        }";
  "        constraint.constant = expression.constant;";
  "        if (!add(constraint.constant, extra)) {";
  "            return fail(""an arithmetic constant overflows the core's integers"");";
  "        }";
  "        return constraint;";
  "    }"
].

Definition builder_source_linear : list string := [
  "    std::expected<LinearConstraint, CoreError> linear(const Expression& lhs, const Expression& rhs, Wide margin) {";
  "        auto difference = subtract(lhs, rhs);";
  "        if (!difference) {";
  "            return std::unexpected(difference.error());";
  "        }";
  "        return finish(*difference, margin);";
  "    }"
].

Definition builder_source_static_range : list string := [
  "    [[nodiscard]] std::optional<std::pair<Wide, Wide>> static_range(const Expression& expression) const {";
  "        Wide least = expression.constant;";
  "        Wide greatest = expression.constant;";
  "        for (const auto& [variable, coefficient] : expression.terms) {";
  "            if (variable >= system_.variables.size()) {";
  "                return std::nullopt;";
  "            }";
  "            const ArithmeticVariable& known = system_.variables[variable];";
  "            if (known.role != VariableRole::Value) {";
  "                return std::nullopt;";
  "            }";
  "            const auto narrowed = ranges_.find(variable);";
  "            // A value of `@Z` is always within a range only where a conversion";
  "            // from a machine type recorded one.";
  "            if (is_unbounded(known.type) && narrowed == ranges_.end()) {";
  "                return std::nullopt;";
  "            }";
  "            Wide low = is_unbounded(known.type) ? Wide{0} : lowest(known.type);";
  "            Wide high = is_unbounded(known.type) ? Wide{0} : highest(known.type);";
  "            if (narrowed != ranges_.end()) {";
  "                low = narrowed->second.first;";
  "                high = narrowed->second.second;";
  "            }";
  "            Wide first = 0;";
  "            Wide second = 0;";
  "            if (!multiply(coefficient, coefficient >= 0 ? low : high, first) ||";
  "                !multiply(coefficient, coefficient >= 0 ? high : low, second) || !add(least, first) ||";
  "                !add(greatest, second)) {";
  "                return std::nullopt;";
  "            }";
  "        }";
  "        return std::pair{least, greatest};";
  "    }"
].

Definition support_fail : list string := [
  "std::unexpected<CoreError> fail(std::string detail) {";
  "    return std::unexpected(CoreError{CoreErrorKind::MalformedPrimitive, std::move(detail)});";
  "}"
].

Definition support_add : list string := [
  "[[nodiscard]] bool add(Wide& into, Wide value) {";
  "    return !__builtin_add_overflow(into, value, &into);";
  "}"
].

Definition support_multiply : list string := [
  "[[nodiscard]] bool multiply(Wide lhs, Wide rhs, Wide& out) {";
  "    return !__builtin_mul_overflow(lhs, rhs, &out);";
  "}"
].

Definition support_subtract : list string := [
  "[[nodiscard]] bool subtract_wide(Wide& into, Wide value) {";
  "    return !__builtin_sub_overflow(into, value, &into);";
  "}"
].

Definition support_modulus : list string := [
  "Wide modulus(const IntType& type) {";
  "    return Wide{1} << type.width;";
  "}"
].

Definition support_lowest : list string := [
  "Wide lowest(const IntType& type) {";
  "    return type.signedness == Signedness::Signed ? -(modulus(type) / 2) : Wide{0};";
  "}"
].

Definition support_highest : list string := [
  "Wide highest(const IntType& type) {";
  "    return type.signedness == Signedness::Signed ? modulus(type) / 2 - 1 : modulus(type) - 1;";
  "}"
].

Definition support_typed_order : list string := [
  "struct TypedTerm {";
  "    IntType type;";
  "    Term term;";
  "};";
  "";
  "struct TypedTermOrder {";
  "    bool operator()(const TypedTerm& lhs, const TypedTerm& rhs) const {";
  "        if (lhs.type.width != rhs.type.width) {";
  "            return lhs.type.width < rhs.type.width;";
  "        }";
  "        if (lhs.type.signedness != rhs.type.signedness) {";
  "            return lhs.type.signedness < rhs.type.signedness;";
  "        }";
  "        return std::is_lt(compare(lhs.term, rhs.term));";
  "    }";
  "};"
].

Definition support_expression : list string := [
  "struct Expression {";
  "    detail::OrderedTable<std::uint32_t, Wide> terms;";
  "    Wide constant = 0;";
  "};"
].

Definition support_builder_members : list string := [
  "    std::span<const Type> locals_;";
  "    const CoreLimits& limits_;";
  "    detail::BuilderFuel fuel_;";
  "    ArithmeticSystem system_;";
  "    detail::OrderedTable<TypedTerm, std::uint32_t, TypedTermOrder> variables_;";
  "    detail::OrderedTable<TypedTerm, Expression, TypedTermOrder> values_;";
  "    // The quotients whose division identity is already stated, by their term.";
  "    detail::OrderedTable<TypedTerm, bool, TypedTermOrder> divisions_;";
  "    // The range a widening conversion's value is always in: its source type's.";
  "    detail::OrderedTable<std::uint32_t, std::pair<Wide, Wide>> ranges_;";
  "};"
].

Definition support_wide : list string := [
  "__extension__ using Wide = __int128;";
  "__extension__ using WideUnsigned = unsigned __int128;"
].

Definition support_int_type : list string := [
  "struct IntType {";
  "    std::uint16_t width = 0;";
  "    Signedness signedness = Signedness::Signed;";
  "";
  "    friend bool operator==(const IntType&, const IntType&) = default;";
  "};"
].

Definition support_constraint : list string := [
  "struct LinearConstraint {";
  "    std::vector<std::pair<std::uint32_t, Wide>> terms;";
  "    Wide constant = 0;";
  "";
  "    friend bool operator==(const LinearConstraint&, const LinearConstraint&) = default;";
  "};"
].

Definition support_role_and_variable : list string := [
  "enum class VariableRole : std::uint8_t {";
  "    // The machine value of `term`: an integer within the bounds of its type.";
  "    Value,";
  "    // How many multiples of 2^width separate `term`'s polynomial, read over";
  "    // the integers, from the machine value it denotes.";
  "    Wrap,";
  "};";
  "";
  "struct ArithmeticVariable {";
  "    VariableRole role = VariableRole::Value;";
  "    IntType type;";
  "    Term term;";
  "    // For a Wrap variable, the least and greatest multiple the bounds of the";
  "    // factors allow. It is a hint to producers; the kernel checks nothing";
  "    // against it.";
  "    Wide lowest = 0;";
  "    Wide highest = 0;";
  "};"
].

Definition support_arithmetic_system : list string := [
  "struct ArithmeticSystem {";
  "    std::vector<ArithmeticVariable> variables;";
  "    std::vector<LinearConstraint> constraints;";
  "    std::vector<std::array<LinearConstraint, 2>> disjunctions;";
  "};"
].

Definition support_is_unbounded : list string := [
  "bool is_unbounded(const IntType& type) {";
  "    return type == kMathInteger;";
  "}"
].
Definition support_signedness : list string := [
  "enum class Signedness : std::uint8_t { Signed, Unsigned };"
].
Definition support_math_type : list string := [
  "inline constexpr IntType kMathInteger{0, Signedness::Signed};"
].

Definition builder_support_phases : list (list string) := [
  support_fail;
  support_add;
  support_multiply;
  support_subtract;
  support_modulus;
  support_lowest;
  support_highest;
  support_typed_order;
  support_expression;
  support_builder_members;
  support_wide;
  support_int_type;
  support_constraint;
  support_role_and_variable;
  support_arithmetic_system; support_is_unbounded; support_signedness; support_math_type].
Definition compile_builder_support (src : list string) : bool :=
  match consume_phases builder_support_phases src with Some [] => true | _ => false end.

Record builder_source_bundle := BuilderSourceBundle {
  bs_scaled : list string;
  bs_subtract : list string;
  bs_finish : list string;
  bs_linear : list string;
  bs_range : list string;
  bs_support : list string
}.
Record linked_builder := LinkedBuilder {
  lb_scaled : map_program;
  lb_subtract : map_program;
  lb_finish : map_program
}.
Definition compile_scaled (src : list string) : option map_program :=
  match compile_builder_fragment src with
  | Some (CompiledMethod Scaled (MapBody p)) => Some p | _ => None end.
Definition compile_subtract (src : list string) : option map_program :=
  match compile_builder_fragment src with
  | Some (CompiledMethod Subtract (MapBody p)) => Some p | _ => None end.
Definition compile_finish (src : list string) : option map_program :=
  match compile_builder_fragment src with
  | Some (CompiledMethod Finish (MapBody p)) => Some p | _ => None end.
Definition compile_linear (src : list string) : bool :=
  match compile_builder_fragment src with Some (CompiledMethod LinearCall CallBody) => true | _ => false end.
Definition compile_range (src : list string) : bool :=
  match compile_builder_fragment src with Some (CompiledMethod StaticRange RangeBody) => true | _ => false end.
Definition compile_builder_unit (src : builder_source_bundle) : option linked_builder :=
  if compile_builder_support (bs_support src) then
    match compile_scaled (bs_scaled src) with
    | None => None
    | Some p => match compile_subtract (bs_subtract src) with
      | None => None
      | Some q => match compile_finish (bs_finish src) with
        | None => None
        | Some r => if compile_linear (bs_linear src) && compile_range (bs_range src)
                    then Some (LinkedBuilder p q r) else None end
      end end
  else None.

Lemma scaled_binding_exact : forall p,
  valid_binding Scaled (MapBody p) = true -> p = scaled_program.
Proof. intros [i r s c t] H. destruct i,r,s,c,t; cbn [valid_binding] in H; try discriminate; reflexivity. Qed.
Lemma subtract_binding_exact : forall p,
  valid_binding Subtract (MapBody p) = true -> p = subtract_program.
Proof. intros [i r s c t] H. destruct i,r,s,c,t; cbn [valid_binding] in H; try discriminate; reflexivity. Qed.
Lemma finish_binding_exact : forall p,
  valid_binding Finish (MapBody p) = true -> p = finish_program.
Proof. intros [i r s c t] H. destruct i,r,s,c,t; cbn [valid_binding] in H; try discriminate; reflexivity. Qed.
Lemma compile_scaled_exact : forall src p, compile_scaled src = Some p -> p = scaled_program.
Proof.
  intros src p E. unfold compile_scaled in E.
  destruct (compile_builder_fragment src) as [[n code]|] eqn:C; [|discriminate].
  destruct n; try discriminate. destruct code as [q| |]; try discriminate.
  inversion E; subst q. apply scaled_binding_exact. exact (compiled_binding_valid _ _ C).
Qed.
Lemma compile_subtract_exact : forall src p, compile_subtract src = Some p -> p = subtract_program.
Proof.
  intros src p E. unfold compile_subtract in E.
  destruct (compile_builder_fragment src) as [[n code]|] eqn:C; [|discriminate].
  destruct n; try discriminate. destruct code as [q| |]; try discriminate.
  inversion E; subst q. apply subtract_binding_exact. exact (compiled_binding_valid _ _ C).
Qed.
Lemma compile_finish_exact : forall src p, compile_finish src = Some p -> p = finish_program.
Proof.
  intros src p E. unfold compile_finish in E.
  destruct (compile_builder_fragment src) as [[n code]|] eqn:C; [|discriminate].
  destruct n; try discriminate. destruct code as [q| |]; try discriminate.
  inversion E; subst q. apply finish_binding_exact. exact (compiled_binding_valid _ _ C).
Qed.
Theorem compiled_builder_unit_exact : forall src unit,
  compile_builder_unit src = Some unit ->
  unit = LinkedBuilder scaled_program subtract_program finish_program.
Proof.
  intros src unit E. unfold compile_builder_unit in E.
  destruct (compile_builder_support (bs_support src)); [|discriminate].
  destruct (compile_scaled (bs_scaled src)) as [p|] eqn:A; [|discriminate].
  destruct (compile_subtract (bs_subtract src)) as [q|] eqn:B; [|discriminate].
  destruct (compile_finish (bs_finish src)) as [r|] eqn:C; [|discriminate].
  destruct (compile_linear (bs_linear src) && compile_range (bs_range src)); [|discriminate].
  inversion E; subst unit. apply compile_scaled_exact in A.
  apply compile_subtract_exact in B. apply compile_finish_exact in C. now subst p q r.
Qed.

Inductive builder_invocation :=
| RunScaled : expr -> Z -> builder_invocation
| RunSubtract : expr -> expr -> builder_invocation
| RunFinish : expr -> Z -> builder_invocation
| RunLinear : expr -> expr -> Z -> builder_invocation
| RunStaticRange : state -> expr -> builder_invocation.
Inductive builder_result :=
| ExpressionResult : expr -> builder_result
| ConstraintResult : constraint -> builder_result
| RangeResult : interval -> builder_result.
Definition lift_expression_result (result : option map_result) : option builder_result :=
  match result with Some (MapExpression e) => Some (ExpressionResult e) | _ => None end.
Definition lift_constraint_result (result : option map_result) : option builder_result :=
  match result with Some (MapConstraint c) => Some (ConstraintResult c) | _ => None end.

(* The wrapper calls the compiled callee plans, not a second implementation
   or an arbitrary function supplied by a proof producer. *)
Definition run_linked_builder (unit : linked_builder) (call : builder_invocation) : option builder_result :=
  match call with
  | RunScaled e k => lift_expression_result (run_map_program (lb_scaled unit) e (enone 0) k)
  | RunSubtract a b => lift_expression_result (run_map_program (lb_subtract unit) a b 0)
  | RunFinish e k => lift_constraint_result (run_map_program (lb_finish unit) e (enone 0) k)
  | RunLinear a b k =>
      match run_map_program (lb_subtract unit) a b 0 with
      | Some (MapExpression difference) =>
          lift_constraint_result (run_map_program (lb_finish unit) difference (enone 0) k)
      | _ => None end
  | RunStaticRange s e => option_map RangeResult (machine_static_range (native_range_lookup s) e)
  end.
Definition execute_builder_source (src : builder_source_bundle) (call : builder_invocation) : option builder_result :=
  match compile_builder_unit src with Some unit => run_linked_builder unit call | None => None end.
Theorem builder_source_admission : forall src call result,
  execute_builder_source src call = Some result ->
  exists unit, compile_builder_unit src = Some unit /\ run_linked_builder unit call = Some result.
Proof.
  intros src call result E. unfold execute_builder_source in E.
  destruct (compile_builder_unit src) as [unit|] eqn:C; [|discriminate].
  exists unit. split; [reflexivity|exact E].
Qed.

Lemma linked_builder_scaled : forall src e k r,
  execute_builder_source src (RunScaled e k) = Some (ExpressionResult r) ->
  machine_scaled e k = Some r.
Proof.
  intros src e k r E. apply builder_source_admission in E as [unit [C E]].
  apply compiled_builder_unit_exact in C. subst unit. cbn [run_linked_builder lb_scaled] in E.
  rewrite scaled_program_execution in E. destruct (machine_scaled e k) as [out|] eqn:S;
    cbn [lift_expression_result lift_constraint_result option_map] in E; [|discriminate]. inversion E; reflexivity.
Qed.
Lemma linked_builder_subtract : forall src a b r,
  execute_builder_source src (RunSubtract a b) = Some (ExpressionResult r) ->
  machine_subtract a b = Some r.
Proof.
  intros src a b r E. apply builder_source_admission in E as [unit [C E]].
  apply compiled_builder_unit_exact in C. subst unit. cbn [run_linked_builder lb_subtract] in E.
  rewrite subtract_program_execution in E. destruct (machine_subtract a b) as [out|] eqn:S;
    cbn [lift_expression_result lift_constraint_result option_map] in E; [|discriminate]. inversion E; reflexivity.
Qed.
Lemma linked_builder_finish : forall src e k r,
  execute_builder_source src (RunFinish e k) = Some (ConstraintResult r) ->
  machine_finish e k = Some r.
Proof.
  intros src e k r E. apply builder_source_admission in E as [unit [C E]].
  apply compiled_builder_unit_exact in C. subst unit. cbn [run_linked_builder lb_finish] in E.
  rewrite finish_program_execution in E. destruct (machine_finish e k) as [out|] eqn:S;
    cbn [lift_expression_result lift_constraint_result option_map] in E; [|discriminate]. inversion E; reflexivity.
Qed.
Lemma linked_builder_linear : forall src a b k r,
  execute_builder_source src (RunLinear a b k) = Some (ConstraintResult r) ->
  machine_linear a b k = Some r.
Proof.
  intros src a b k r E. apply builder_source_admission in E as [unit [C E]].
  apply compiled_builder_unit_exact in C. subst unit. cbn [run_linked_builder lb_subtract lb_finish] in E.
  rewrite subtract_program_execution in E. unfold machine_linear.
  destruct (machine_subtract a b) as [d|] eqn:D; cbn [option_map] in E; [|discriminate].
  rewrite finish_program_execution in E. destruct (machine_finish d k) as [out|] eqn:F;
    cbn [lift_expression_result lift_constraint_result option_map] in E; [|discriminate]. inversion E; reflexivity.
Qed.

Theorem source_scaled_refines : forall src e k r,
  execute_builder_source src (RunScaled e k) = Some (ExpressionResult r) ->
  expr_equiv r (escale e k).
Proof. intros. apply machine_scaled_refines. eapply linked_builder_scaled; eauto. Qed.
Theorem source_subtract_refines : forall src a b r,
  execute_builder_source src (RunSubtract a b) = Some (ExpressionResult r) ->
  expr_equiv r (esub a b).
Proof. intros. apply machine_subtract_refines. eapply linked_builder_subtract; eauto. Qed.
Theorem source_finish_refines : forall src e k r,
  execute_builder_source src (RunFinish e k) = Some (ConstraintResult r) ->
  constraint_equiv r (finish e k).
Proof. intros. apply machine_finish_refines. eapply linked_builder_finish; eauto. Qed.
Theorem source_linear_refines : forall src a b k r,
  execute_builder_source src (RunLinear a b k) = Some (ConstraintResult r) ->
  constraint_equiv r (finish (esub a b) k).
Proof. intros. apply machine_linear_refines. eapply linked_builder_linear; eauto. Qed.
Theorem source_range_sound : forall src s e lo hi sg,
  range_valid (native_range_lookup s) sg ->
  execute_builder_source src (RunStaticRange s e) = Some (RangeResult (lo,hi)) ->
  (lo <= eval_e sg e <= hi)%Z.
Proof.
  intros src s e lo hi sg V E. apply builder_source_admission in E as [unit [_ E]].
  cbn [run_linked_builder] in E.
  destruct (machine_static_range (native_range_lookup s) e) as [[l h]|] eqn:C;
    cbn [option_map] in E; [|discriminate].
  inversion E; subst l h. eapply machine_range_sound; eauto.
Qed.

Theorem source_range_refines : forall src s e lo hi,
  execute_builder_source src (RunStaticRange s e) = Some (RangeResult (lo,hi)) ->
  static_range s e = Some (lo,hi).
Proof.
  intros src s e lo hi E. apply builder_source_admission in E as [unit [_ E]].
  cbn [run_linked_builder] in E.
  destruct (machine_static_range (native_range_lookup s) e) as [[l h]|] eqn:C;
    cbn [option_map] in E; [|discriminate].
  inversion E; subst l h. now apply machine_static_range_refines.
Qed.

(* Relational semantics of a linked call, derived from the independent
   row and map execution rules. A successful wrapper requires the actual
   subtraction result as the input of the finish call. *)
Inductive linked_success (unit : linked_builder) : builder_invocation -> builder_result -> Prop :=
| LinkedScale : forall e k r,
    map_execution (lb_scaled unit) e (enone 0) k (Some (MapExpression r)) ->
    linked_success unit (RunScaled e k) (ExpressionResult r)
| LinkedSubtract : forall a b r,
    map_execution (lb_subtract unit) a b 0 (Some (MapExpression r)) ->
    linked_success unit (RunSubtract a b) (ExpressionResult r)
| LinkedFinish : forall e k r,
    map_execution (lb_finish unit) e (enone 0) k (Some (MapConstraint r)) ->
    linked_success unit (RunFinish e k) (ConstraintResult r)
| LinkedLinear : forall a b k difference r,
    map_execution (lb_subtract unit) a b 0 (Some (MapExpression difference)) ->
    map_execution (lb_finish unit) difference (enone 0) k (Some (MapConstraint r)) ->
    linked_success unit (RunLinear a b k) (ConstraintResult r)
| LinkedRange : forall s e r,
    row_execution (range_step (native_range_lookup s)) (canonical_rows (eterms e))
      (econst e,econst e) (Some r) ->
    linked_success unit (RunStaticRange s e) (RangeResult r).
Theorem linked_success_exact : forall unit call result,
  linked_success unit call result <-> run_linked_builder unit call = Some result.
Proof.
  intros unit call result. split.
  - intros E. destruct E as [e k r E|a b r E|e k r E|a b k d r E F|s e r E].
    + apply map_execution_exact in E. cbn [run_linked_builder]. now rewrite E.
    + apply map_execution_exact in E. cbn [run_linked_builder]. now rewrite E.
    + apply map_execution_exact in E. cbn [run_linked_builder]. now rewrite E.
    + apply map_execution_exact in E. apply map_execution_exact in F.
      cbn [run_linked_builder]. now rewrite E,F.
    + apply row_execution_exact in E. cbn [run_linked_builder]. unfold machine_static_range. now rewrite E.
  - destruct call as [e k|a b|e k|a b k|s e]; intro E; cbn [run_linked_builder] in E.
    + destruct (run_map_program (lb_scaled unit) e (enone 0) k) as [[r|c]|] eqn:C;
        cbn [lift_expression_result] in E; try discriminate.
      inversion E; subst result. apply LinkedScale. now apply map_execution_exact.
    + destruct (run_map_program (lb_subtract unit) a b 0) as [[r|c]|] eqn:C;
        cbn [lift_expression_result] in E; try discriminate.
      inversion E; subst result. apply LinkedSubtract. now apply map_execution_exact.
    + destruct (run_map_program (lb_finish unit) e (enone 0) k) as [[r|c]|] eqn:C;
        cbn [lift_constraint_result] in E; try discriminate.
      inversion E; subst result. apply LinkedFinish. now apply map_execution_exact.
    + destruct (run_map_program (lb_subtract unit) a b 0) as [[d|c]|] eqn:C; try discriminate.
      destruct (run_map_program (lb_finish unit) d (enone 0) k) as [[r|c]|] eqn:F;
        cbn [lift_constraint_result] in E; try discriminate.
      inversion E; subst result. eapply LinkedLinear with (difference := d); now apply map_execution_exact.
    + unfold machine_static_range in E.
      destruct (run_rows (range_step (native_range_lookup s)) (canonical_rows (eterms e)) (econst e,econst e)) as [r|] eqn:C;
        cbn [option_map] in E; [|discriminate].
      inversion E; subst result. apply LinkedRange. now apply row_execution_exact.
Qed.

(* Source success cannot bypass the linked unit, or use a different callee. *)
Definition source_success (src : builder_source_bundle) (call : builder_invocation)
    (result : builder_result) : Prop :=
  exists unit, compile_builder_unit src = Some unit /\ linked_success unit call result.
Theorem source_success_exact : forall src call result,
  source_success src call result <-> execute_builder_source src call = Some result.
Proof.
  intros src call result. split.
  - intros [unit [C R]]. apply linked_success_exact in R. unfold execute_builder_source. now rewrite C.
  - intro E. apply builder_source_admission in E as [unit [C R]].
    exists unit. split; [exact C|now apply linked_success_exact].
Qed.

(* One specification for all five admitted calls, with the interval metadata
   condition explicit rather than an assumption of correct checking. *)
Definition invocation_contract (call : builder_invocation) (result : builder_result) : Prop :=
  match call,result with
  | RunScaled e k,ExpressionResult r => expr_equiv r (escale e k)
  | RunSubtract a b,ExpressionResult r => expr_equiv r (esub a b)
  | RunFinish e k,ConstraintResult r => constraint_equiv r (finish e k)
  | RunLinear a b k,ConstraintResult r => constraint_equiv r (finish (esub a b) k)
  | RunStaticRange s e,RangeResult (lo,hi) => static_range s e = Some (lo,hi) /\
      (forall sg, range_valid (native_range_lookup s) sg -> (lo <= eval_e sg e <= hi)%Z)
  | _,_ => False end.
Theorem admitted_builder_execution_refines : forall src call result,
  source_success src call result -> invocation_contract call result.
Proof.
  intros src call result E. pose proof E as R.
  destruct R as [unit [_ R]]. apply source_success_exact in E.
  destruct R as [e k r X|a b r X|e k r X|a b k d r X Y|s e r X]; cbn [invocation_contract] in *.
  - eapply source_scaled_refines; eauto.
  - eapply source_subtract_refines; eauto.
  - eapply source_finish_refines; eauto.
  - eapply source_linear_refines; eauto.
  - destruct r as [lo hi]. split.
    + eapply source_range_refines; eauto.
    + intros sg V. eapply source_range_sound; eauto.
Qed.

Definition fixture_builder_unit := BuilderSourceBundle builder_source_scaled builder_source_subtract
  builder_source_finish builder_source_linear builder_source_static_range (List.concat builder_support_phases).
Example fixture_builder_unit_compiles :
  compile_builder_unit fixture_builder_unit = Some (LinkedBuilder scaled_program subtract_program finish_program).
Proof. vm_compute. reflexivity. Qed.
Example fixture_builder_linear_execution :
  execute_builder_source fixture_builder_unit (RunLinear (enone 3) (enone 2) 1) =
  Some (ConstraintResult {| terms := []; constant := 2%Z |}).
Proof. vm_compute. reflexivity. Qed.

(* The added guard before every variable-index cast admits a fresh index,
   never an alias of an earlier variable through truncation. *)
Definition builder_variable_index (n : nat) : option nat :=
  if (Z.of_nat n <? 2^32)%Z then Some n else None.
Lemma builder_variable_index_exact : forall n i,
  builder_variable_index n = Some i -> i = n /\ (Z.of_nat i < 2^32)%Z.
Proof.
  intros n i E. unfold builder_variable_index in E.
  destruct (Z.of_nat n <? 2^32)%Z eqn:B; [|discriminate].
  inversion E; subst i. split; [reflexivity|now apply Z.ltb_lt].
Qed.
Theorem builder_fresh_index : forall A (xs : list A) x i,
  builder_variable_index (List.length xs) = Some i ->
  nth_error xs i = None /\ nth_error (xs++[x]) i = Some x.
Proof.
  intros A xs x i E. apply builder_variable_index_exact in E as [-> _].
  induction xs as [|a xs IH]; [split; reflexivity|]. simpl. exact IH.
Qed.
