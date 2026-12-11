#include "access.hpp"
#include "constructors.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "default_arguments.hpp"
#include "expressions.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "statements.hpp"
#include "types.hpp"
#include "write_scan.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

// Construction by a constructor the program provides (SPEC.md CONTRACT-011,
// CLASS-004, REFINEOBL-007, DEFINEDBEHAVIOR-010).
//
// A constructor initializes its object in the order C++ runs it: each data
// member, in declaration order, from its mem-initializer when one is written,
// else from its default member initializer when it has one, else not at all;
// then the body (C++ [class.base.init]). A member nothing initializes holds an
// indeterminate value, exactly as a member of a local default-initialized does,
// so it is a place with a flag false until a write assigns it.
//
// The places a construction initializes are its summary to a caller: those a
// mem-initializer or a default member initializer gives a value, and those the
// body may write. The constructor owes each of them assigned on every path that
// returns normally, and the caller supposes each assigned and every other place
// of the object indeterminate. Nothing is ever supposed initialized that the
// constructor was not checked to have initialized.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::record_fields;
using bridge::take;

namespace {

// A member's value as the receiver spells it, `this->m.x`, as a local `t`
// spells it, `t.m.x`.
std::string member_of(const std::string& local, const std::string& receiver_spelling) {
    constexpr std::string_view kObject = "this->";
    const std::string member =
        receiver_spelling.starts_with(kObject) ? receiver_spelling.substr(kObject.size()) : receiver_spelling;
    return local + "." + member;
}

// The constant Clang evaluates `value` to, when it is an integer.
std::optional<std::int64_t> evaluated_constant(CXCursor value) {
    CXEvalResult result = clang_Cursor_Evaluate(value);
    if (result == nullptr) {
        return std::nullopt;
    }
    std::optional<std::int64_t> constant;
    if (clang_EvalResult_getKind(result) == CXEval_Int && clang_EvalResult_isUnsignedInt(result) == 0) {
        constant = clang_EvalResult_getAsLongLong(result);
    } else if (clang_EvalResult_getKind(result) == CXEval_Int && clang_EvalResult_getAsUnsigned(result) == 0) {
        constant = 0;
    }
    clang_EvalResult_dispose(result);
    return constant;
}

// Whether `cursor` names the variable `declaration` anywhere inside it.
bool names(CXCursor cursor, CXCursor declaration) {
    struct Search {
        CXCursor declaration = clang_getNullCursor();
        bool found = false;
    };
    Search search{.declaration = declaration};
    const auto visit = [](CXCursor child, CXCursor, CXClientData data) {
        auto& state = *static_cast<Search*>(data);
        if (clang_getCursorKind(child) == CXCursor_DeclRefExpr &&
            clang_equalCursors(clang_getCursorReferenced(child), state.declaration) != 0) {
            state.found = true;
            return CXChildVisit_Break;
        }
        return CXChildVisit_Recurse;
    };
    if (visit(cursor, clang_getNullCursor(), &search) == CXChildVisit_Break) {
        return true;
    }
    clang_visitChildren(cursor, visit, &search);
    return search.found;
}

} // namespace

std::expected<BodyLowering::ConstructionPlan, std::string> BodyLowering::plan_construction(CXCursor definition,
                                                                                           const Receiver& receiver) {
    const std::expected<ConstructorParts, std::string> parts = constructor_parts(definition);
    if (!parts) {
        return std::unexpected(parts.error());
    }
    ConstructionPlan plan;
    plan.initialized.assign(receiver.leaves.size(), false);
    const CXType record = clang_getCanonicalType(clang_getCursorType(receiver.record));
    const std::vector<CXCursor> fields = record_fields(record);
    for (std::size_t index = 0; index < fields.size(); ++index) {
        const CXCursor field = fields[index];
        const std::vector<PlaceStep> path{PlaceStep{PlaceStep::Kind::Field, static_cast<std::uint32_t>(index)}};
        const std::string spelled = "this->" + take(clang_getCursorSpelling(field));
        const std::optional<std::size_t> leaf = receiver.leaf_at(path);
        const auto written = std::ranges::find_if(parts->members, [&](const MemberInitializer& member) {
            return clang_equalCursors(member.field, field) != 0;
        });
        if (written != parts->members.end()) {
            // A member of class or array type a braced list initializes takes
            // each of its leaves from the list as a local of its type does: an
            // element, a default member initializer or the zero of its type.
            // All are initializations of the one member, so it is complete
            // after the last.
            if (!leaf.has_value()) {
                const Type model = convert_type(clang_getCursorType(field), 0, ReferenceModel::Opaque, refinements);
                std::vector<AggregateLeaf> leaves;
                if (std::optional<std::string> refused = collect_leaves(model, written->value, spelled, path, leaves)) {
                    return std::unexpected("its mem-initializer of member '" + spelled +
                                           "' is not modeled: " + *refused);
                }
                for (const AggregateLeaf& inner : leaves) {
                    const std::optional<std::size_t> at = receiver.leaf_at(inner.path);
                    if (!at.has_value() || inner.indeterminate) {
                        return std::unexpected("its member '" + inner.spelling + "' is not one of its object's places");
                    }
                    ConstructionStep step{*at, inner.initializer, std::nullopt, written->value};
                    if (inner.value_initialized || inner.member_initializer.has_value()) {
                        step.written = clang_getNullCursor();
                        step.constant = inner.member_initializer.value_or(0);
                    }
                    plan.steps.push_back(step);
                    plan.initialized[*at] = true;
                }
                continue;
            }
            ConstructionStep step{*leaf, written->value, std::nullopt, written->value};
            // `m{v}` initializes `m` as `m(v)` does, and `m{}` and `m()` give
            // it the zero of its type (C++ [dcl.init]).
            if (clang_getCursorKind(written->value) == CXCursor_InitListExpr) {
                const std::vector<CXCursor> elements = children_of(written->value);
                if (elements.size() > 1) {
                    return std::unexpected("its mem-initializer of member '" + spelled + "' is not one value");
                }
                if (elements.empty()) {
                    step.constant = 0;
                } else {
                    step.written = elements.front();
                }
            } else if (children_of(written->value).empty() &&
                       clang_getCursorKind(written->value) == CXCursor_UnexposedExpr) {
                step.constant = evaluated_constant(written->value);
                if (step.constant != std::optional<std::int64_t>{0}) {
                    return std::unexpected("its mem-initializer of member '" + spelled + "' could not be resolved");
                }
            }
            if (step.constant.has_value()) {
                step.written = clang_getNullCursor();
            }
            plan.steps.push_back(step);
            plan.initialized[*leaf] = true;
            continue;
        }
        if (leaf.has_value()) {
            if (has_default_member_initializer(field)) {
                const std::optional<std::int64_t> constant =
                    constant_member_initializer(field, receiver.leaves[*leaf].type);
                if (!constant.has_value()) {
                    return std::unexpected("member '" + spelled +
                                           "' has a default member initializer that is not a constant of its "
                                           "scalar type, which is not modeled");
                }
                plan.steps.push_back(ConstructionStep{*leaf, clang_getNullCursor(), constant, field});
                plan.initialized[*leaf] = true;
            }
            continue;
        }
        // A member of class or array type no mem-initializer names is
        // default-initialized: each scalar inside it is indeterminate unless a
        // default member initializer of its own class gives it a constant.
        const CXType written_type = clang_getCursorType(field);
        const Type model = convert_type(written_type, 0, ReferenceModel::Opaque, refinements);
        std::vector<AggregateLeaf> leaves;
        if (std::optional<std::string> refused =
                left_out(written_type, model, spelled, path, 0, true,
                         "its member '" + spelled + "' is default-initialized, and leaves ", leaves)) {
            return std::unexpected(std::move(*refused));
        }
        for (const AggregateLeaf& inner : leaves) {
            const std::optional<std::size_t> at = receiver.leaf_at(inner.path);
            if (!at.has_value()) {
                return std::unexpected("its member '" + inner.spelling + "' is not one of its object's places");
            }
            if (inner.member_initializer.has_value()) {
                plan.steps.push_back(ConstructionStep{*at, clang_getNullCursor(), inner.member_initializer, field});
                plan.initialized[*at] = true;
            }
        }
    }
    // Whatever place the body may write is initialized where it returns, or the
    // constructor is not shown to return normally.
    Locals places;
    for (const ReceiverLeaf& leaf : receiver.leaves) {
        places.push_back(
            Local{.declaration = receiver.record, .type = leaf.type, .path = leaf.path, .spelling = leaf.spelling});
    }
    std::vector<bool> written(places.size(), false);
    mark_writes(parts->body, places, written);
    for (std::size_t leaf = 0; leaf < written.size(); ++leaf) {
        if (written[leaf]) {
            plan.initialized[leaf] = true;
        }
    }
    return plan;
}

// Each initialization the plan makes, from `step` on, then the body.
std::optional<Expr> BodyLowering::lower_construction(const ConstructionPlan& plan, std::size_t step,
                                                     const std::vector<CXCursor>& statements, const Locals& locals) {
    if (step == 0) {
        if (std::optional<std::string> refused = default_initialized_member(plan, locals)) {
            return reject(std::move(*refused));
        }
    }
    if (step == plan.steps.size()) {
        return lower_statements(Continuation{nullptr, &statements, 0}, locals, 0);
    }
    const ConstructionStep& initialization = plan.steps[step];
    if (!signature.receiver.has_value()) {
        return reject("a constructor's implicit object is not one this implementation models");
    }
    const ReceiverLeaf& leaf = signature.receiver->leaves[initialization.leaf];
    const std::optional<std::size_t> local = find_local(locals, signature.receiver->record, leaf.path);
    if (!local.has_value()) {
        return reject("the implicit object's '" + leaf.spelling +
                      "' is not tracked where its constructor initializes it");
    }
    Locals state = locals;
    Expr value;
    if (initialization.constant.has_value()) {
        value.type = leaf.type;
        value.type.refinements.clear(); // a value is not the storage's type
        value.location = presumed_location(clang_getCursorLocation(initialization.at));
        value.node = IntLiteral{*initialization.constant};
    } else {
        std::vector<std::size_t> invalidated;
        std::optional<Expr> evaluated = evaluate(initialization.written, state, invalidated);
        if (!evaluated) {
            return std::nullopt;
        }
        if (!invalidated.empty()) {
            return reject("the mem-initializer of '" + leaf.spelling +
                          "' makes a call with uncertain aliases, which is not modeled there");
        }
        if (!std::holds_alternative<Unsupported>(evaluated->node) && !same_modeled_value(leaf.type, evaluated->type)) {
            return reject("initializing '" + leaf.spelling + "' of type '" + leaf.type.spelling + "' from '" +
                          evaluated->type.spelling + "' is a conversion that is not modeled");
        }
        value = std::move(*evaluated);
    }
    // The last initialization of a member completes it, and a member whose
    // type states a refinement of the whole owes it there (refined_objects.cpp).
    const bool completes =
        step + 1 == plan.steps.size() || clang_equalCursors(plan.steps[step + 1].at, initialization.at) == 0;
    return write_then(*local, std::move(value), initialization.at, state, [&](const Locals& written) {
        if (!completes) {
            return lower_construction(plan, step + 1, statements, written);
        }
        return owing_objects(written, initialization.at,
                             [&](const Locals& owed) { return lower_construction(plan, step + 1, statements, owed); });
    });
}

// `T t(a);`, `T t{a};`, `T t;` and `T t = T(a);` call the constructor on the
// object `t` is: a call whose implicit object is `t`'s places, each entering at
// a value nothing states and leaving at the value the constructor's
// postcondition describes. The caller owes the precondition and supposes the
// postcondition, as of any call (SPEC.md CONTRACT-011). Each place the
// construction initializes is assigned afterwards, and every other one holds
// an indeterminate value that a read owes a write before (DEFINEDBEHAVIOR-010).
std::optional<Expr> BodyLowering::lower_constructed(CXCursor declaration, const std::string& name,
                                                    CXCursor construction, const Locals& locals, const Branch& rest,
                                                    unsigned depth) {
    const CXCursor constructor = clang_getCursorReferenced(construction);
    const CXCursor constructed =
        clang_getCanonicalCursor(clang_getTypeDeclaration(clang_getCanonicalType(clang_getCursorType(declaration))));
    // A constructor a class inherits is declared in it, `using B::B;`, under
    // its base's name rather than its own.
    const std::string record_name = take(clang_getCursorSpelling(constructed));
    const std::string spelled = take(clang_getCursorSpelling(constructor));
    if (clang_equalCursors(enclosing_record(constructor), constructed) == 0 ||
        spelled != record_name.substr(0, record_name.find('<'))) {
        return reject("local '" + name + "' is initialized by '" + qualified_name_of(constructor) +
                      "', a constructor its class inherits, and inherited construction is not modeled (SPEC.md "
                      "CONTRACT-011, CLASS-015)");
    }
    std::expected<Receiver, std::string> receiver = receiver_of(constructor, refinements);
    if (!receiver) {
        return reject("local '" + name + "' is initialized by '" + qualified_name_of(constructor) +
                      "', whose object is not one this implementation models: " + receiver.error() +
                      " (SPEC.md CLASS-015)");
    }
    // Which places the construction initializes. A constructor defined in
    // another unit initializes none this unit can tell, so none is supposed.
    std::vector<bool> initialized(receiver->leaves.size(), false);
    if (const CXCursor definition = clang_getCursorDefinition(constructor); clang_Cursor_isNull(definition) == 0) {
        std::expected<ConstructionPlan, std::string> plan = plan_construction(definition, *receiver);
        if (!plan) {
            return reject("local '" + name + "' is initialized by '" + qualified_name_of(constructor) +
                          "', which is not modeled: " + plan.error());
        }
        initialized = std::move(plan->initialized);
    }

    // The arguments are evaluated before the object's lifetime begins, and C++
    // puts the object in scope inside them: its storage holds no value yet, and
    // a member function called on it is undefined ([basic.life],
    // DEFINEDBEHAVIOR-010). An argument naming it is refused, and the
    // arguments see none of its places.
    Locals state = locals;
    std::vector<Expr> passed;
    const int count = clang_Cursor_getNumArguments(construction);
    if (count < 0) {
        return reject("the arguments of the construction of '" + name + "' could not be resolved");
    }
    for (int position = 0; position < count; ++position) {
        const CXCursor argument = clang_Cursor_getArgument(construction, static_cast<unsigned>(position));
        if (names(argument, declaration)) {
            return reject("local '" + name + "' is named in the arguments of its own construction, before its " +
                          "lifetime begins: no member of it holds a value and no member function may be called on " +
                          "it there (SPEC.md CONTRACT-011, DEFINEDBEHAVIOR-010)");
        }
        if (is_default_argument(argument)) {
            passed.push_back(lower_default_argument(construction, constructor, static_cast<unsigned>(position),
                                                    argument, signature, depth));
            continue;
        }
        if (!form_places(argument, state)) {
            return std::nullopt;
        }
        passed.push_back(runtime_value(build_expression(argument, signature, state, 0, false), signature.clause));
    }
    // The object's places as the call enters: storage nothing has given a value.
    Locals before = state;
    std::vector<std::size_t> entries;
    for (const ReceiverLeaf& leaf : receiver->leaves) {
        entries.push_back(before.size());
        before.push_back(Local{.declaration = declaration,
                               .version = next_version++,
                               .type = leaf.type,
                               .path = leaf.path,
                               .spelling = member_of(name, leaf.spelling)});
    }
    Call call;
    call.callee_usr = take(clang_getCursorUSR(constructor));
    call.callee_name = qualified_name_of(constructor);
    for (const std::size_t entry : entries) {
        Expr place;
        place.type = before[entry].type;
        place.location = presumed_location(clang_getCursorLocation(construction));
        place.node = PlaceRef{before[entry].version, place_of(before, entry)};
        call.arguments.push_back(std::move(place));
    }
    for (Expr& argument : passed) {
        call.arguments.push_back(std::move(argument));
    }
    // The object's places as the call leaves them: each holds what the
    // constructor's postcondition describes, its refinement owed by the
    // constructor where it returns (REFINEOBL-007).
    Locals declaring = before;
    std::vector<std::size_t> flags;
    for (std::size_t leaf = 0; leaf < entries.size(); ++leaf) {
        const std::uint32_t version = next_version++;
        valid_versions.insert(version);
        call.effects.push_back(CallEffect{static_cast<std::uint32_t>(leaf), version, before[entries[leaf]].type});
        declaring[entries[leaf]].version = version;
    }
    for (std::size_t leaf = 0; leaf < entries.size(); ++leaf) {
        if (initialized[leaf]) {
            continue;
        }
        Local& member = declaring[entries[leaf]];
        member.assigned = false;
        member.left_by_constructor = true;
        member.initialization = declaring.size();
        flags.push_back(declaring.size());
        Local flag{.declaration = declaration,
                   .version = next_version++,
                   .type = boolean_type(),
                   .path = member.path,
                   .spelling = "whether '" + member.spelling + "' has been assigned"};
        flag.tracks_initialization = true;
        declaring.push_back(std::move(flag));
    }

    std::optional<Expr> body = rest(declaring);
    if (!body) {
        return std::nullopt;
    }
    for (const std::size_t flag : std::ranges::reverse_view(flags)) {
        body = bind(declaring[flag].version, place_of(declaring, flag), boolean_literal(false, declaration),
                    std::move(*body), declaration, boolean_type());
    }
    Expr value;
    value.type = convert_type(clang_getCursorResultType(constructor));
    value.location = presumed_location(clang_getCursorLocation(construction));
    value.node = std::move(call);
    body = bind(next_version++, anonymous_place("the construction of '" + name + "'"), std::move(value),
                std::move(*body), construction);
    for (const std::size_t entry : std::ranges::reverse_view(entries)) {
        body = unknown(before, entry, std::move(*body), declaration);
    }
    return body;
}

} // namespace cppl::clangbridge::detail
