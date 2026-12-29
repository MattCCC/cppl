# Sourced by scripts/test-mutations.sh.
#
# These carry embedded newlines, so they are held separately rather than being
# squeezed onto one line above.
multiline_names=(unending-loop-job-unread forall-recursive-evidence implication-recursive-evidence
                 implication-premise-evidence transport-equality-evidence
                 transport-recursive-evidence conditional-false-arm
                 arithmetic-fact-evidence callee-body-linkage
                 call-precondition-gate conjunction-introduction-right
                 disjunction-right-case conjunction-elimination-evidence
                 receiver-caller-storage post-state-after-returned-call
                 constructor-declaration-order value-init-default-member-initializer
                 refined-object-parameter lambda-parameter-refinement)

multiline_file() {
    case "$1" in
        unending-loop-job-unread) echo "compiler/driver/src/target.cpp" ;;
        callee-body-linkage|call-precondition-gate) echo "compiler/automation/src/composition.cpp" ;;
        receiver-caller-storage) echo "clang/src/body_entry.cpp" ;;
        constructor-declaration-order) echo "clang/src/construction_steps.cpp" ;;
        value-init-default-member-initializer) echo "clang/src/value_initialization.cpp" ;;
        refined-object-parameter) echo "clang/src/body_entry.cpp" ;;
        lambda-parameter-refinement) echo "clang/src/closure_lowering.cpp" ;;
        post-state-after-returned-call) echo "compiler/obligations/src/contracts_conditions.cpp" ;;
        *) echo "kernel/src/check.cpp" ;;
    esac
}

multiline_tests() {
    case "$1" in
        unending-loop-job-unread) echo '^negative_unending_loops$' ;;
        callee-body-linkage) echo '^unit_contracts_test$' ;;
        receiver-caller-storage) echo '^negative_verified_methods$' ;;
        constructor-declaration-order) echo '^e2e_constructors$|^negative_constructors$' ;;
        value-init-default-member-initializer) echo '^negative_member_storage$' ;;
        refined-object-parameter) echo '^negative_refined_objects$' ;;
        lambda-parameter-refinement) echo '^(negative_lambdas|e2e_refinement_flow)$' ;;
        post-state-after-returned-call) echo '^negative_verified_storage$' ;;
        call-precondition-gate) echo '^unit_contracts_test$|^negative_verified_calls$|^negative_verified_paths$' ;;
        *) echo '^kernel_' ;;
    esac
}

multiline_before() {
    case "$1" in
        unending-loop-job-unread)
            printf '%s' "if (asked.empty())
        return std::unexpected(\"the Clang driver '\" + clang +
                               \"' could not be asked whether it takes the loops of the program to end\");" ;;
        forall-recursive-evidence)
            printf '%s' '*elimination->evidence,
                                        limits, depth + 1);
            !evidence)' ;;
        implication-recursive-evidence)
            printf '%s' '*application->evidence,
                                        limits, depth + 1);
            !evidence)' ;;
        implication-premise-evidence)
            printf '%s' '*application->premise,
                                       limits, depth + 1);
            !premise)' ;;
        transport-equality-evidence)
            printf '%s' '*transport->equality, limits, depth + 1);
            !checked)' ;;
        transport-recursive-evidence)
            printf '%s' '*transport->evidence, limits, depth + 1);
            !checked)' ;;
        arithmetic-fact-evidence)
            printf '%s' '*fact.evidence, limits, depth + 1);
                !checked)' ;;
        conditional-false-arm)
            printf '%s' 'return check_under(context, locals, assumptions, false_goal, *branch->false_case, limits, depth + 1);' ;;
        callee-body-linkage)
            printf '%s' 'if (!checked) {
            return std::unexpected("callee contract linkage failed:' ;;
        call-precondition-gate)
            printf '%s' 'if (index < stage.prefix && !std::ranges::all_of(' ;;
        conjunction-introduction-right)
            printf '%s' 'return check_under(context, locals, assumptions, *conjunction->right, *introduction->right, limits, depth + 1);' ;;
        disjunction-right-case)
            printf '%s' 'return check_under(context, locals, assumptions, from_right, *cases->right_case, limits, depth + 1);' ;;
        conjunction-elimination-evidence)
            printf '%s' '*taken->conjunction, *taken->evidence, limits, depth + 1);
            !evidence)' ;;
        constructor-declaration-order)
            printf '%s' 'const ConstructionStep& initialization = plan.steps[step];
    if (!initialization.whole.empty())' ;;
        value-init-default-member-initializer)
            printf '%s' 'std::optional<std::int64_t> member_initializer;
        if (next.field.has_value() && has_default_member_initializer(*next.field)) {' ;;
        refined-object-parameter)
            printf '%s' 'if (parameter.type.kind == TypeKind::Value && !source::aliases_storage(parameter.passing)) {
            lowering.register_refined_object(parameters[index], parameter.type);' ;;
        lambda-parameter-refinement)
            printf '%s' 'type.refinements = std::move(*refined);
    }
    Locals inner = locals;' ;;
        receiver-caller-storage)
            printf '%s' '.type = leaf.type,
                                       .external = true,' ;;
        post-state-after-returned-call)
            printf '%s' '        if (auto evaluated = evaluate(result, scope); !evaluated)
            return evaluated;
        std::vector<kernel::Term> arguments;
        for (std::size_t index = 1; index < completed->operands.size(); ++index) {
            if (core_type(completed->operands[index].type) != std::optional{plan_.parameters[index - 1]})
                return fail("post-state parameter type mismatch", location);
            auto value = lower(completed->operands[index], scope);
            if (!value)
                return std::unexpected(value.error());
            arguments.push_back(*value);
        }' ;;
    esac
}

multiline_after() {
    case "$1" in
        unending-loop-job-unread)
            printf '%s' 'if (asked.empty()) return std::nullopt;' ;;
        conditional-false-arm)
            printf '%s' '(void)check_under(context, locals, assumptions, false_goal, *branch->false_case, limits, depth + 1); return {};' ;;
        call-precondition-gate)
            printf '%s' 'if (false && index < stage.prefix && !std::ranges::all_of(' ;;
        callee-body-linkage)
            printf '%s' 'if (false && !checked) {
            return std::unexpected("callee contract linkage failed:' ;;
        forall-recursive-evidence)
            printf '%s' '*elimination->evidence,
                                        limits, depth + 1);
            false && !evidence)' ;;
        implication-recursive-evidence)
            printf '%s' '*application->evidence,
                                        limits, depth + 1);
            false && !evidence)' ;;
        implication-premise-evidence)
            printf '%s' '*application->premise,
                                       limits, depth + 1);
            false && !premise)' ;;
        transport-equality-evidence)
            printf '%s' '*transport->equality, limits, depth + 1);
            false && !checked)' ;;
        transport-recursive-evidence)
            printf '%s' '*transport->evidence, limits, depth + 1);
            false && !checked)' ;;
        arithmetic-fact-evidence)
            printf '%s' '*fact.evidence, limits, depth + 1);
                false && !checked)' ;;
        conjunction-introduction-right)
            printf '%s' '(void)check_under(context, locals, assumptions, *conjunction->right, *introduction->right, limits, depth + 1); return {};' ;;
        disjunction-right-case)
            printf '%s' '(void)check_under(context, locals, assumptions, from_right, *cases->right_case, limits, depth + 1); return {};' ;;
        conjunction-elimination-evidence)
            printf '%s' '*taken->conjunction, *taken->evidence, limits, depth + 1);
            false && !evidence)' ;;
        constructor-declaration-order)
            printf '%s' 'const ConstructionStep& initialization = plan.steps[plan.steps.size() - 1 - step];
    if (!initialization.whole.empty())' ;;
        value-init-default-member-initializer)
            printf '%s' 'std::optional<std::int64_t> member_initializer;
        if (next.field.has_value() && (false && has_default_member_initializer(*next.field))) {' ;;
        refined-object-parameter)
            printf '%s' 'if (parameter.type.kind == TypeKind::Value && !source::aliases_storage(parameter.passing)) {
            lowering.register_refined_object(parameters[index], Type{});' ;;
        lambda-parameter-refinement)
            printf '%s' '(void)refined;
    }
    Locals inner = locals;' ;;
        receiver-caller-storage)
            printf '%s' '.type = leaf.type,
                                       .external = false,' ;;
        post-state-after-returned-call)
            printf '%s' '        std::vector<kernel::Term> arguments;
        for (std::size_t index = 1; index < completed->operands.size(); ++index) {
            if (core_type(completed->operands[index].type) != std::optional{plan_.parameters[index - 1]})
                return fail("post-state parameter type mismatch", location);
            auto value = lower(completed->operands[index], scope);
            if (!value)
                return std::unexpected(value.error());
            arguments.push_back(*value);
        }
        if (auto evaluated = evaluate(result, scope); !evaluated)
            return evaluated;' ;;
    esac
}
