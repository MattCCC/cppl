(* A closed, syntax-directed compiler for the admitted Builder fragment.
   The grammar has independent signature, initialization, iterator, body,
   checked-constant and return productions. It consumes every source line,
   including braces and the short-circuit failure branches. A parsed body is
   a program, not a certificate of equality with a whole-method string.
   The interpreter is NativeBuilderMachine; the scope is this grammar only.
   It does not resolve arbitrary C++ expressions, templates or overloads. *)
From Stdlib Require Import List String Bool ZArith.
From CppL Require Import NativeBuilderMachine NativeBuilderArithmetic
  NativeArithmeticCertificate NativeLinearSafety Linear Certificate NativeMapOrder.
Import ListNotations.
Local Open Scope string_scope.

Fixpoint consume_lines (wanted actual : list string) : option (list string) :=
  match wanted with
  | [] => Some actual
  | w :: rest =>
      match actual with
      | [] => None
      | a :: tail => if String.eqb w a then consume_lines rest tail else None
      end
  end.
Lemma consume_lines_exact : forall wanted actual rest,
  consume_lines wanted actual = Some rest <-> actual = (wanted ++ rest)%list.
Proof.
  induction wanted as [|w ws IH]; intros actual rest; cbn [consume_lines].
  - cbn [List.app]. split; congruence.
  - destruct actual as [|a tail]; [split; discriminate|].
    destruct (String.eqb w a) eqn:E.
    + apply String.eqb_eq in E. subst a. rewrite IH. cbn [app]. split; congruence.
    + apply String.eqb_neq in E. split; intro H; [discriminate|].
      cbn [app] in H. congruence.
Qed.
Fixpoint read_production {A : Type} (rules : list (list string * A))
    (src : list string) : option (A * list string) :=
  match rules with
  | [] => None
  | (prefix, node)::rest =>
      match consume_lines prefix src with
      | Some tail => Some (node,tail)
      | None => read_production rest src
      end
  end.
Theorem read_production_exact : forall A (rules : list (list string*A)) src node tail,
  read_production rules src = Some (node,tail) ->
  exists prefix, In (prefix,node) rules /\ src = (prefix ++ tail)%list.
Proof.
  intros A rules. induction rules as [|[prefix p] rules IH]; intros src node tail E; cbn [read_production] in E.
  - discriminate.
  - destruct (consume_lines prefix src) as [out|] eqn:C.
    + inversion E; subst p out. exists prefix. split; [left; reflexivity|now apply consume_lines_exact in C].
    + destruct (IH _ _ _ E) as [pre [I S]]. exists pre. split; [right; exact I|exact S].
Qed.

Inductive method_name := Scaled | Subtract | Finish | StaticRange | LinearCall.
Inductive initial_rows := EmptyExpression | CopyLhs | EmptyConstraint.
Inductive input_rows := FirstRows | SecondRows.
Inductive row_operation := MultiplyEmit | SubtractErase | CopyNonzero.
Inductive constant_operation := MultiplyConstant | SubtractConstant | AddConstant.
Inductive return_operation := ReturnExpression | ReturnConstraint.
Record map_program := MapProgram {
  mp_init : initial_rows;
  mp_rows : input_rows;
  mp_step : row_operation;
  mp_constant : constant_operation;
  mp_return : return_operation
}.
Inductive body_program :=
| MapBody : map_program -> body_program
| RangeBody : body_program
| CallBody : body_program.
Record compiled_method := CompiledMethod {
  cm_name : method_name;
  cm_body : body_program
}.
Definition scaled_program := MapProgram EmptyExpression FirstRows MultiplyEmit MultiplyConstant ReturnExpression.
Definition subtract_program := MapProgram CopyLhs SecondRows SubtractErase SubtractConstant ReturnExpression.
Definition finish_program := MapProgram EmptyConstraint FirstRows CopyNonzero AddConstant ReturnConstraint.
Definition syntax_sig_scale : list string := [
  "    static std::expected<Expression, CoreError> scaled(const Expression& expression, Wide factor) {"
].

Definition syntax_sig_subtract : list string := [
  "    static std::expected<Expression, CoreError> subtract(const Expression& lhs, const Expression& rhs) {"
].

Definition syntax_sig_finish : list string := [
  "    static std::expected<LinearConstraint, CoreError> finish(const Expression& expression, Wide extra) {"
].

Definition syntax_sig_linear : list string := [
  "    std::expected<LinearConstraint, CoreError> linear(const Expression& lhs, const Expression& rhs, Wide margin) {"
].

Definition syntax_sig_range : list string := [
  "    [[nodiscard]] std::optional<std::pair<Wide, Wide>> static_range(const Expression& expression) const {"
].

Definition syntax_init_empty : list string := [
  "        Expression result;"
].

Definition syntax_init_copy : list string := [
  "        Expression result = lhs;"
].

Definition syntax_init_constraint : list string := [
  "        LinearConstraint constraint;"
].

Definition syntax_loop_first : list string := [
  "        for (const auto& [variable, coefficient] : expression.terms) {"
].

Definition syntax_loop_second : list string := [
  "        for (const auto& [variable, coefficient] : rhs.terms) {"
].

Definition syntax_loop_scale : list string := [
  "            Wide product = 0;";
  "            if (!multiply(coefficient, factor, product)) {";
  "                return fail(""an arithmetic coefficient overflows the core's integers"");";
  "            }";
  "            if (product != 0) {";
  "                result.terms.emplace(variable, product);";
  "            }"
].

Definition syntax_loop_subtract : list string := [
  "            Wide& entry = result.terms[variable];";
  "            if (!subtract_wide(entry, coefficient)) {";
  "                return fail(""an arithmetic coefficient overflows the core's integers"");";
  "            }";
  "            if (entry == 0) {";
  "                result.terms.erase(variable);";
  "            }"
].

Definition syntax_loop_copy : list string := [
  "            if (coefficient != 0) {";
  "                constraint.terms.emplace_back(variable, coefficient);";
  "            }"
].

Definition syntax_loop_end : list string := [
  "        }"
].

Definition syntax_constant_scale : list string := [
  "        if (!multiply(expression.constant, factor, result.constant)) {";
  "            return fail(""an arithmetic constant overflows the core's integers"");";
  "        }"
].

Definition syntax_constant_subtract : list string := [
  "        if (!subtract_wide(result.constant, rhs.constant)) {";
  "            return fail(""an arithmetic constant overflows the core's integers"");";
  "        }"
].

Definition syntax_constant_finish : list string := [
  "        constraint.constant = expression.constant;";
  "        if (!add(constraint.constant, extra)) {";
  "            return fail(""an arithmetic constant overflows the core's integers"");";
  "        }"
].

Definition syntax_return_expr : list string := [
  "        return result;";
  "    }"
].

Definition syntax_return_constraint : list string := [
  "        return constraint;";
  "    }"
].

Definition syntax_range_init : list string := [
  "        Wide least = expression.constant;";
  "        Wide greatest = expression.constant;"
].

Definition syntax_range_index_guard : list string := [
  "            if (variable >= system_.variables.size()) {";
  "                return std::nullopt;";
  "            }"
].

Definition syntax_range_load_role : list string := [
  "            const ArithmeticVariable& known = system_.variables[variable];";
  "            if (known.role != VariableRole::Value) {";
  "                return std::nullopt;";
  "            }"
].

Definition syntax_range_find : list string := [
  "            const auto narrowed = ranges_.find(variable);";
  "            // A value of `@Z` is always within a range only where a conversion";
  "            // from a machine type recorded one."
].

Definition syntax_range_unbounded_guard : list string := [
  "            if (is_unbounded(known.type) && narrowed == ranges_.end()) {";
  "                return std::nullopt;";
  "            }"
].

Definition syntax_range_default : list string := [
  "            Wide low = is_unbounded(known.type) ? Wide{0} : lowest(known.type);";
  "            Wide high = is_unbounded(known.type) ? Wide{0} : highest(known.type);"
].

Definition syntax_range_override : list string := [
  "            if (narrowed != ranges_.end()) {";
  "                low = narrowed->second.first;";
  "                high = narrowed->second.second;";
  "            }"
].

Definition syntax_range_zero : list string := [
  "            Wide first = 0;";
  "            Wide second = 0;"
].

Definition syntax_range_checked : list string := [
  "            if (!multiply(coefficient, coefficient >= 0 ? low : high, first) ||";
  "                !multiply(coefficient, coefficient >= 0 ? high : low, second) || !add(least, first) ||";
  "                !add(greatest, second)) {";
  "                return std::nullopt;";
  "            }"
].

Definition syntax_return_range : list string := [
  "        return std::pair{least, greatest};";
  "    }"
].

Definition syntax_call_subtract : list string := [
  "        auto difference = subtract(lhs, rhs);"
].

Definition syntax_call_guard : list string := [
  "        if (!difference) {";
  "            return std::unexpected(difference.error());";
  "        }"
].

Definition syntax_call_finish : list string := [
  "        return finish(*difference, margin);";
  "    }"
].

Definition signature_rules := [(syntax_sig_scale,Scaled);(syntax_sig_subtract,Subtract);
  (syntax_sig_finish,Finish);(syntax_sig_range,StaticRange);(syntax_sig_linear,LinearCall)].
Definition init_rules := [(syntax_init_empty,EmptyExpression);(syntax_init_copy,CopyLhs);
  (syntax_init_constraint,EmptyConstraint)].
Definition iteration_rules := [(syntax_loop_first,FirstRows);(syntax_loop_second,SecondRows)].
Definition row_rules := [(syntax_loop_scale,MultiplyEmit);(syntax_loop_subtract,SubtractErase);
  (syntax_loop_copy,CopyNonzero)].
Definition constant_rules := [(syntax_constant_scale,MultiplyConstant);
  (syntax_constant_subtract,SubtractConstant);(syntax_constant_finish,AddConstant)].
Definition return_rules := [(syntax_return_expr,ReturnExpression);(syntax_return_constraint,ReturnConstraint)].
Definition parse_map_body (src : list string) : option map_program :=
  match read_production init_rules src with
  | Some (initial,s1) => match read_production iteration_rules s1 with
    | Some (input,s2) => match read_production row_rules s2 with
      | Some (step,s3) => match consume_lines syntax_loop_end s3 with
        | Some s4 => match read_production constant_rules s4 with
          | Some (constant,s5) => match read_production return_rules s5 with
            | Some (ret,[]) => Some (MapProgram initial input step constant ret)
            | _ => None end
          | None => None end
        | None => None end
      | None => None end
    | None => None end
  | None => None end.

(* The range and call productions contain a sequence of typed operations;
   each guard is mandatory, in order. The empty remainder check rules out
   an extra statement, a missing brace or an unparsed alternate return. *)
Fixpoint consume_phases (phases : list (list string)) (src : list string) : option (list string) :=
  match phases with
  | [] => Some src
  | p :: rest => match consume_lines p src with
                 | Some tail => consume_phases rest tail
                 | None => None end
  end.
Definition parse_range_body (src : list string) : option body_program :=
  match consume_phases [syntax_range_init;syntax_loop_first;syntax_range_index_guard;
      syntax_range_load_role;syntax_range_find;syntax_range_unbounded_guard;
      syntax_range_default;syntax_range_override;syntax_range_zero;syntax_range_checked;
      syntax_loop_end;syntax_return_range] src with
  | Some [] => Some RangeBody | _ => None end.
Definition parse_call_body (src : list string) : option body_program :=
  match consume_phases [syntax_call_subtract;syntax_call_guard;syntax_call_finish] src with
  | Some [] => Some CallBody | _ => None end.

(* Check the bindings permitted by the signature: e.g. rhs is not in scope
   in scaled, and result and constraint have different declared types. *)
Definition valid_binding (name : method_name) (p : body_program) : bool :=
  match name,p with
  | Scaled,MapBody (MapProgram EmptyExpression FirstRows MultiplyEmit MultiplyConstant ReturnExpression) => true
  | Subtract,MapBody (MapProgram CopyLhs SecondRows SubtractErase SubtractConstant ReturnExpression) => true
  | Finish,MapBody (MapProgram EmptyConstraint FirstRows CopyNonzero AddConstant ReturnConstraint) => true
  | StaticRange,RangeBody => true
  | LinearCall,CallBody => true
  | _,_ => false end.
Definition compile_builder_fragment (src : list string) : option compiled_method :=
  match read_production signature_rules src with
  | None => None
  | Some (name,body) =>
      let parsed := match name with
        | StaticRange => parse_range_body body
        | LinearCall => parse_call_body body
        | _ => option_map MapBody (parse_map_body body)
        end in
      match parsed with
      | Some p => if valid_binding name p then Some (CompiledMethod name p) else None
      | None => None end
  end.
Theorem compiled_binding_valid : forall src method,
  compile_builder_fragment src = Some method -> valid_binding (cm_name method) (cm_body method) = true.
Proof.
  intros src method E. unfold compile_builder_fragment in E.
  destruct (read_production signature_rules src) as [[name body]|] eqn:S; [|discriminate].
  destruct (match name with StaticRange => parse_range_body body | LinearCall => parse_call_body body
    | _ => option_map MapBody (parse_map_body body) end) as [p|] eqn:B; [|discriminate].
  destruct (valid_binding name p) eqn:V; [|discriminate]. inversion E; subst method. exact V.
Qed.

(* The generic map-body interpreter chooses its initialization, input,
   transition, checked constant and result solely from the parsed AST. *)
Inductive map_result := MapExpression : expr -> map_result | MapConstraint : constraint -> map_result.
Definition initial_map (p : map_program) (a : expr) : coeffs :=
  match mp_init p with CopyLhs => canonical_rows (eterms a) | _ => [] end.
Definition input_map (p : map_program) (a b : expr) : coeffs :=
  match mp_rows p with FirstRows => canonical_rows (eterms a) | SecondRows => canonical_rows (eterms b) end.
Definition map_transition (p : map_program) (k : Z) : coeffs -> (nat*Z) -> option coeffs :=
  match mp_step p with
  | MultiplyEmit => scale_step k | SubtractErase => subtract_step | CopyNonzero => finish_step end.
Definition map_constant (p : map_program) (a b : expr) (k : Z) : option Z :=
  match mp_constant p with
  | MultiplyConstant => checked_wide (Z.mul (econst a) k)
  | SubtractConstant => checked_subtract (econst a) (econst b)
  | AddConstant => checked_wide (Z.add (econst a) k) end.
Definition map_return (p : map_program) (rows : coeffs) (z : Z) : map_result :=
  match mp_return p with
  | ReturnExpression => MapExpression (mkE rows z)
  | ReturnConstraint => MapConstraint {| terms := rows; constant := z |} end.
Definition run_map_program (p : map_program) (a b : expr) (k : Z) : option map_result :=
  match run_rows (map_transition p k) (input_map p a b) (initial_map p a) with
  | None => None
  | Some output => option_map (map_return p output) (map_constant p a b k)
  end.

(* Independent big-step rules for a compiled map program. In particular a
   successful result needs both a successful iteration derivation and a
   successful constant operation. A failed iteration never reaches the
   constant operation. This relation includes refusals, not only successes. *)
Inductive map_execution (p : map_program) (a b : expr) (k : Z) : option map_result -> Prop :=
| MapLoopRefused :
    row_execution (map_transition p k) (input_map p a b) (initial_map p a) None ->
    map_execution p a b k None
| MapConstantRefused : forall rows,
    row_execution (map_transition p k) (input_map p a b) (initial_map p a) (Some rows) ->
    map_constant p a b k = None -> map_execution p a b k None
| MapReturned : forall rows z,
    row_execution (map_transition p k) (input_map p a b) (initial_map p a) (Some rows) ->
    map_constant p a b k = Some z -> map_execution p a b k (Some (map_return p rows z)).
Theorem map_execution_exact : forall p a b k result,
  map_execution p a b k result <-> run_map_program p a b k = result.
Proof.
  intros p a b k result. split.
  - intros E. destruct E as [R|rows R C|rows z R C];
      apply row_execution_exact in R; unfold run_map_program; rewrite R; try reflexivity;
      now rewrite C.
  - intros E. unfold run_map_program in E.
    destruct (run_rows (map_transition p k) (input_map p a b) (initial_map p a)) as [rows|] eqn:R.
    + destruct (map_constant p a b k) as [z|] eqn:C; cbn [option_map] in E.
      * subst result. eapply MapReturned; [now apply row_execution_exact|exact C].
      * subst result. eapply MapConstantRefused with (rows := rows); [now apply row_execution_exact|exact C].
    + subst result. apply MapLoopRefused. now apply row_execution_exact.
Qed.
Lemma scaled_program_execution : forall e b k,
  run_map_program scaled_program e b k = option_map MapExpression (machine_scaled e k).
Proof.
  intros e b k. unfold run_map_program, scaled_program, machine_scaled. cbn [initial_map input_map map_transition map_constant map_return mp_init mp_rows mp_step mp_constant mp_return].
  destruct (run_rows (scale_step k) (canonical_rows (eterms e)) []); [destruct (checked_wide (Z.mul (econst e) k))|]; reflexivity.
Qed.
Lemma subtract_program_execution : forall a b k,
  run_map_program subtract_program a b k = option_map MapExpression (machine_subtract a b).
Proof.
  intros a b k. unfold run_map_program, subtract_program, machine_subtract. cbn [initial_map input_map map_transition map_constant map_return mp_init mp_rows mp_step mp_constant mp_return].
  destruct (run_rows subtract_step (canonical_rows (eterms b)) (canonical_rows (eterms a))); [destruct (checked_subtract (econst a) (econst b))|]; reflexivity.
Qed.
Lemma finish_program_execution : forall a b k,
  run_map_program finish_program a b k = option_map MapConstraint (machine_finish a k).
Proof.
  intros a b k. unfold run_map_program, finish_program, machine_finish. cbn [initial_map input_map map_transition map_constant map_return mp_init mp_rows mp_step mp_constant mp_return].
  destruct (run_rows finish_step (canonical_rows (eterms a)) []); [destruct (checked_wide (Z.add (econst a) k))|]; reflexivity.
Qed.
