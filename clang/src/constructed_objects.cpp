#include "access.hpp"
#include "aggregate_values.hpp"
#include "bound_members.hpp"
#include "constructors.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/storage.hpp"
#include "default_arguments.hpp"
#include "expressions.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "statements.hpp"
#include "symbols.hpp"
#include "types.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <functional>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// An object a verified body makes by a constructor the program provides: a
// local, `T t(a);`, and a temporary, `T(a)` or `T{a}`, standing in an
// expression (SPEC.md CONTRACT-011, CLASS-004). What the constructor itself
// runs is lowered where it is defined (constructions.cpp).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::strip_parens;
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

std::optional<CXCursor> local_construction(CXCursor initializer, const Signature& signature) {
    if (const auto ordinary = provided_construction(initializer))
        return ordinary;
    if (clang_Cursor_isNull(initializer) || !signature.verified)
        return std::nullopt;
    const auto call = strip_parens(initializer);
    const auto target = clang_getCursorReferenced(call);
    if (clang_getCursorKind(call) != CXCursor_CallExpr || clang_getCursorKind(target) != CXCursor_Constructor ||
        (!clang_CXXConstructor_isCopyConstructor(target) && !clang_CXXConstructor_isMoveConstructor(target)) ||
        clang_CXXMethod_isDefaulted(target) || clang_Cursor_isNull(clang_getCursorDefinition(target)) ||
        !std::ranges::contains(*signature.verified, physical_offset(clang_getCanonicalCursor(target))))
        return std::nullopt;
    return call;
}

// Whether `constructor` takes a parameter by reference to const that its unsafe
// code may write through (TRUST.md TCB-UNSAFE-004).
bool writes_read_only_parameter(UnsafeEffects* effects, CXCursor constructor) {
    return writes_unsafely(effects, constructor) &&
           std::ranges::any_of(parameters_of(constructor), [](CXCursor parameter) {
               return source::aliases_storage(passing_of(clang_getCursorType(parameter)));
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
    const std::string object =
        (clang_isExpression(clang_getCursorKind(declaration)) != 0 ? "the temporary '" : "local '") + name + "'";
    // A reference bound to the temporary the constructor makes names it.
    const CXType written = clang_getCanonicalType(clang_getCursorType(declaration));
    const bool reference = written.kind == CXType_LValueReference || written.kind == CXType_RValueReference;
    const CXCursor constructed = clang_getCanonicalCursor(
        clang_getTypeDeclaration(reference ? clang_getCanonicalType(clang_getPointeeType(written)) : written));
    // A constructor a class inherits is declared in it, `using B::B;`, under
    // its base's name rather than its own.
    const std::string record_name = take(clang_getCursorSpelling(constructed));
    const std::string spelled = take(clang_getCursorSpelling(constructor));
    if (clang_equalCursors(enclosing_record(constructor), constructed) == 0 ||
        spelled != record_name.substr(0, record_name.find('<'))) {
        return reject(object + " is initialized by '" + qualified_name_of(constructor) +
                      "', a constructor its class inherits, and inherited construction is not modeled (SPEC.md "
                      "CONTRACT-011, CLASS-015)");
    }
    std::expected<Receiver, std::string> receiver = receiver_of(constructor, refinements);
    if (!receiver) {
        return reject(object + " is initialized by '" + qualified_name_of(constructor) +
                      "', whose object is not one this implementation models: " + receiver.error() +
                      " (SPEC.md CLASS-015)");
    }
    // Which places the construction initializes. A constructor defined in
    // another unit initializes none this unit can tell, so none is supposed.
    std::vector<bool> initialized(receiver->leaves.size(), false);
    if (const CXCursor definition = clang_getCursorDefinition(constructor); clang_Cursor_isNull(definition) == 0) {
        std::expected<ConstructionPlan, std::string> plan = plan_construction(definition, *receiver);
        if (!plan) {
            return reject(object + " is initialized by '" + qualified_name_of(constructor) +
                          "', which is not modeled: " + plan.error());
        }
        initialized = std::move(plan->initialized);
    }

    // A reference member is bound to the variable the construction names for
    // the parameter the constructor binds it to (SPEC.md CLASS-044).
    const std::vector<BoundMember> followed = bound_members(clang_getCursorType(constructed), refinements);
    std::vector<std::uint32_t> binding;
    if (!followed.empty()) {
        const CXCursor definition = clang_getCursorDefinition(constructor);
        std::expected<std::vector<std::uint32_t>, std::string> bound =
            clang_Cursor_isNull(definition) == 0
                ? bound_parameters(definition, followed)
                : std::unexpected(std::string("it is defined in another unit, which does not show what it binds "
                                              "the reference members of its class to (SPEC.md CLASS-044)"));
        if (!bound) {
            return reject(object + " is initialized by '" + qualified_name_of(constructor) +
                          "', which is not modeled: " + bound.error());
        }
        if (reference || clang_getCursorKind(declaration) != CXCursor_VarDecl || !frames.empty() || !inlines.empty() ||
            runs_unsafe) {
            return reject(object + " is of a class holding a reference member, which is followed only for a local "
                                   "declared outside the body of every loop and lambda, in a body that runs no "
                                   "unsafe code (SPEC.md CLASS-044)");
        }
        binding = std::move(*bound);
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
    if (writes_read_only_parameter(unsafe_effects, constructor)) {
        return reject(object + " is initialized by '" + qualified_name_of(constructor) +
                      "', whose unsafe code may write storage it is handed by reference to const, and what a "
                      "construction leaves there is not modeled (TRUST.md TCB-UNSAFE-004)");
    }
    const bool last = !state.evaluates_more();
    if (!begin_unordered(construction, construction, state, Parts::Operands)) {
        return std::nullopt;
    }
    const bool move = clang_CXXConstructor_isMoveConstructor(constructor) != 0;
    const bool transfer = move || clang_CXXConstructor_isCopyConstructor(constructor) != 0;
    if (transfer && (count != 1 || clang_Cursor_getNumArguments(constructor) != 1 || reference ||
                     clang_getCursorKind(declaration) != CXCursor_VarDecl || runs_unsafe))
        return reject(object + " requires a direct copy or move from one live object in a safe body");
    std::vector<aggregates::ArgumentGroup> sources;
    for (int position = 0; position < count; ++position) {
        CXCursor argument = clang_Cursor_getArgument(construction, static_cast<unsigned>(position));
        if (names(argument, declaration)) {
            return reject(object + " is named in the arguments of its own construction, before its " +
                          "lifetime begins: no member of it holds a value and no member function may be called on " +
                          "it there (SPEC.md CONTRACT-011, DEFINEDBEHAVIOR-010)");
        }
        if (transfer) {
            // Use the same identity-preserving casts as the loop write
            // scan. A cast making a temporary must never rebind its operand.
            argument = move ? bridge::designated_object(argument) : strip_parens(argument);
            const auto source = clang_getCursorReferenced(argument);
            const auto type = clang_getCanonicalType(clang_getCursorType(source));
            const auto bound = clang_getPointeeType(
                clang_getCanonicalType(clang_getCursorType(clang_Cursor_getArgument(constructor, 0))));
            if (clang_getCursorKind(argument) != CXCursor_DeclRefExpr ||
                (clang_getCursorKind(source) != CXCursor_VarDecl && clang_getCursorKind(source) != CXCursor_ParmDecl) ||
                type.kind != CXType_Record || clang_isVolatileQualifiedType(type) ||
                (move && clang_isConstQualifiedType(type)) || escaped.contains(clang_hashCursor(source)) ||
                !clang_equalTypes(clang_getUnqualifiedType(type),
                                  clang_getUnqualifiedType(clang_getCanonicalType(bound))))
                return reject(object + " needs a direct unescaped copy or move source of its own class");
            auto group = aggregates::argument_group(argument, bound, state, frame_of(signature));
            if (!group || group->base || !group->prefix.empty() || !group->others.empty() ||
                !clang_equalCursors(group->declaration, source) || group->leaves.size() != receiver->leaves.size() ||
                std::ranges::any_of(group->leaves, [&](std::size_t index) {
                    const auto& leaf = state[index];
                    return leaf.external || !leaf.assigned || leaf.captured || !leaf.type.refinements.empty();
                }))
                return reject(object + " needs a fully initialized local source with all its members tracked");
            if (move) {
                group->argument = static_cast<std::uint32_t>(receiver->leaves.size());
                group->writable = true;
                sources.push_back(std::move(*group));
            }
        }
        if (is_default_argument(argument)) {
            passed.push_back(lower_default_argument(construction, constructor, static_cast<unsigned>(position),
                                                    argument, signature, state, depth));
            continue;
        }
        if (!form_places(argument, state)) {
            return std::nullopt;
        }
        passed.push_back(runtime_value(build_expression(argument, signature, state, 0, false), signature.clause));
    }
    if (last && !end_unordered(state)) {
        return std::nullopt;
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
    call.callee_usr = symbol_of(constructor);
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
    // Unlike the receiver's separate arguments, the moved object is
    // one reference argument. Rebind every leaf from its one post-state.
    std::vector<std::size_t> changed;
    if (!sources.empty()) {
        const std::vector<std::size_t> targets;
        const aggregates::GroupCall transfer_call{construction, constructor, false,
                                                  &sources,     &targets,    [](std::size_t) { return false; }};
        if (StructHooks hooks(*this); !aggregates::post_states(hooks, transfer_call, declaring, changed, call.effects))
            return std::nullopt;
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

    for (std::size_t member = 0; member < followed.size(); ++member) {
        const CXCursor named = strip_parens(clang_Cursor_getArgument(construction, binding[member]));
        const CXCursor variable = clang_getCursorReferenced(named);
        const std::optional<std::size_t> held =
            clang_getCursorKind(named) == CXCursor_DeclRefExpr && (clang_getCursorKind(variable) == CXCursor_VarDecl ||
                                                                   clang_getCursorKind(variable) == CXCursor_ParmDecl)
                ? find_local(declaring, variable, {})
                : std::nullopt;
        const std::optional<std::size_t> place =
            held.has_value() ? std::optional<std::size_t>{declaring[*held].referent.value_or(*held)} : std::nullopt;
        if (!place.has_value() || declaring[*place].is_deref() || declaring[*place].destroyed ||
            declaring[*place].read_only || !bridge::same_modeled_value(followed[member].type, declaring[*place].type) ||
            !declaring[*place].type.refinements.empty()) {
            return reject(object + " binds its reference member '" + followed[member].spelling +
                          "' to what is not a variable or a parameter of this function holding one integer or "
                          "'bool' this body tracks (SPEC.md CLASS-044)");
        }
        if (std::ranges::any_of(declaring, [&](const Local& other) {
                return other.referent == place && clang_equalCursors(other.declaration, declaration) != 0;
            })) {
            return reject(object + " binds two of its reference members to '" + declaring[*place].spelling +
                          "', and a destructor is handed each object once (SPEC.md CLASS-044)");
        }
        declaring.push_back(Local{.declaration = declaration,
                                  .version = next_version++,
                                  .type = followed[member].type,
                                  .referent = place,
                                  .path = {PlaceStep{PlaceStep::Kind::Field, followed[member].ordinal}},
                                  .spelling = member_of(name, followed[member].spelling)});
    }
    // Unsafe code the constructor runs may keep the address of the object and
    // of what it is handed, and change what it reaches beside them.
    Locals after = declaring;
    keep_handed(construction, after);
    if (runs_unsafe && unsafe_effects->of(constructor)) {
        keep_object(declaration, after);
    }
    if (last ? !run_unsafely(construction, constructor, after, before.versions()) : !stay_unordered(after)) {
        return std::nullopt;
    }
    std::optional<Expr> body = rest(after);
    if (!body) {
        return std::nullopt;
    }
    for (const std::size_t flag : std::ranges::reverse_view(flags)) {
        body = bind(declaring[flag].version, place_of(declaring, flag), boolean_literal(false, declaration),
                    std::move(*body), declaration, boolean_type());
    }
    for (const auto leaf : std::ranges::reverse_view(changed))
        body = unknown(declaring, leaf, std::move(*body), construction);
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

// A temporary is tracked member by member as a local is, so one member is read
// at its own place, whatever the constructor left in the others. A member
// reached through a pointer is not the temporary's.
std::optional<std::size_t> made_member(CXCursor cursor, const Locals& locals) {
    std::vector<PlaceStep> path;
    cursor = strip_parens(cursor);
    for (unsigned depth = 0; depth < kMaxPlaceDepth && clang_getCursorKind(cursor) == CXCursor_MemberRefExpr; ++depth) {
        const CXCursor field = clang_getCursorReferenced(cursor);
        const std::vector<CXCursor> children = children_of(cursor);
        if (clang_getCursorKind(field) != CXCursor_FieldDecl || children.size() != 1 ||
            clang_getCanonicalType(clang_getCursorType(strip_parens(children.front()))).kind == CXType_Pointer) {
            return std::nullopt;
        }
        const std::optional<std::uint32_t> index = field_index_of(field, children.front());
        if (!index) {
            return std::nullopt;
        }
        path.push_back(PlaceStep{PlaceStep::Kind::Field, *index});
        cursor = original_base_object(children.front());
    }
    const std::optional<CXCursor> made = path.empty() ? std::nullopt : provided_construction(cursor);
    if (!made) {
        return std::nullopt;
    }
    std::ranges::reverse(path);
    return find_local(locals, *made, path);
}

// `T(a)` or `T{a}` standing in an expression, as an argument, an operand or a
// returned or thrown value, makes an object of its own by its constructor's
// call, as a local `t` of `T t(a)` is made. C++ evaluates it where it stands,
// once, so it is a step of its own before the statement that reads it
// (nested_effects.cpp), and `rest` is handed the object's value: each member
// what the constructor left in it, one it left indeterminate owing a write
// before the read (SPEC.md DEFINEDBEHAVIOR-010). Its places stay the
// temporary's: a member function called on it runs on them. A class whose
// destruction runs a destructor of the program's forms no such step.
std::optional<Expr> BodyLowering::lower_temporary(CXCursor construction, const Locals& locals, unsigned depth,
                                                  const std::function<std::optional<Expr>(const Locals&, Expr)>& rest) {
    const std::string name = take(clang_getTypeSpelling(clang_getCursorType(construction))) + "(...)";
    const Branch made = [&](const Locals& state) -> std::optional<Expr> {
        std::optional<Expr> value =
            aggregates::object_value(construction, construction, state, frame_of(signature), DestructorModel::Refused);
        if (!value) {
            return reject("the temporary '" + name +
                          "' is not an object this implementation states the value of member by member (SPEC.md "
                          "CLASS-015)");
        }
        return rest(state, std::move(*value));
    };
    return lower_constructed(construction, name, construction, locals, made, depth);
}

} // namespace cppl::clangbridge::detail
