#include "ghost.hpp"

#include "access.hpp"
#include "call_objects.hpp"
#include "closures.hpp"
#include "continuation.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/math_domain.hpp"
#include "cppl/source/representation.hpp"
#include "default_arguments.hpp"
#include "domains.hpp"
#include "expressions.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "symbols.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

// Ghost state (SPEC.md 25, GHOST-001, GHOST-002): what a verified body declares
// as ghost state, every error in how it declares or uses it, and its lowering
// as a proof-only term binding. The check is erasure TCB (TRUST.md 21).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::take;

namespace {

// Whether a ghost of `type` is a value of a mathematical domain, which no C++
// object holds (SPEC.md 19.1).
bool mathematical_ghost(CXType type) {
    return mathematical_domain(clang_getCanonicalType(type)).has_value() ||
           collection_type(type, 0, nullptr).has_value();
}

// The first effect a ghost initializer would have if it ran, if any. It never
// runs, so an effect it asks for would silently not happen (SPEC.md GHOST-001).
std::optional<std::string> ghost_effect(CXCursor cursor, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return "an expression nested too deeply to check";
    }
    const CXCursorKind kind = clang_getCursorKind(cursor);
    const std::vector<CXCursor> children = children_of(cursor);
    if ((kind == CXCursor_BinaryOperator && clang_getCursorBinaryOperatorKind(cursor) == CXBinaryOperator_Assign) ||
        kind == CXCursor_CompoundAssignOperator) {
        return "an assignment";
    }
    if (kind == CXCursor_UnaryOperator) {
        const enum CXUnaryOperatorKind op = clang_getCursorUnaryOperatorKind(cursor);
        if (op == CXUnaryOperator_PreInc || op == CXUnaryOperator_PostInc || op == CXUnaryOperator_PreDec ||
            op == CXUnaryOperator_PostDec) {
            return "an increment or decrement";
        }
        if (op == CXUnaryOperator_AddrOf) {
            return "an address taken";
        }
    }
    if (kind == CXCursor_CXXNewExpr || kind == CXCursor_CXXDeleteExpr) {
        return "an allocation";
    }
    if (kind == CXCursor_CXXThrowExpr) {
        return "a throw";
    }
    if (kind == CXCursor_LambdaExpr || kind == CXCursor_StmtExpr) {
        return "code of its own";
    }
    if (const CXType read = clang_getCanonicalType(clang_getCursorType(cursor));
        clang_isExpression(kind) != 0 && (clang_isVolatileQualifiedType(read) != 0 || read.kind == CXType_Atomic)) {
        return read.kind == CXType_Atomic ? "an atomic read" : "a volatile read";
    }
    if (destroys_temporary(cursor)) {
        return "a temporary whose destructor the program provides";
    }
    for (const CXCursor child : children) {
        if (std::optional<std::string> found = ghost_effect(child, depth + 1)) {
            return found;
        }
    }
    // So does a default member initializer of an object the expression makes.
    for (const ImpliedInitializer& implied : implied_initializers(cursor)) {
        if (std::optional<std::string> found = ghost_effect(implied.value, depth + 1)) {
            return *found + " in the default member initializer of '" + implied.member + "'";
        }
    }
    // A default argument a call relies on is evaluated by the call, so its
    // effects are the initializer's too (SPEC.md R.16).
    if (kind == CXCursor_CallExpr) {
        const CXCursor callee = clang_getCursorReferenced(cursor);
        const int count = call_argument_count(cursor, callee);
        for (int index = 0; index < count; ++index) {
            const CXCursor argument = call_argument(cursor, callee, static_cast<unsigned>(index));
            if (!is_default_argument(argument)) {
                continue;
            }
            const std::expected<CXCursor, std::string> initializer =
                default_argument_of(callee, static_cast<unsigned>(index));
            if (!initializer) {
                return "a default argument that is not resolved: " + initializer.error();
            }
            if (std::optional<std::string> found = ghost_effect(*initializer, depth + 1)) {
                return *found + " in the default argument of " + default_owner(callee, static_cast<unsigned>(index));
            }
        }
    }
    return std::nullopt;
}

} // namespace

GhostScan::GhostScan(std::string prefix) : prefix_(std::move(prefix)) {}

void GhostScan::run(CXCursor body) {
    declare(body, 0, false);
    if (!ghosts_.empty()) {
        leaks(body, false, 0);
    }
    if (errors.empty())
        check_tokens(body);
}

void GhostScan::error(std::string message, std::string note, CXCursor at) {
    errors.push_back(
        Function::GhostError{std::move(message), std::move(note), presumed_location(clang_getCursorLocation(at))});
}

bool GhostScan::is_ghost(CXCursor declaration) const {
    return std::ranges::any_of(ghosts_, [&](CXCursor ghost) { return clang_equalCursors(ghost, declaration) != 0; });
}

void GhostScan::declare(CXCursor cursor, unsigned depth, bool in_expression) {
    if (depth > kMaxExpressionDepth) {
        error("statements nested too deeply to check for ghost state", {}, cursor);
        return;
    }
    const std::vector<CXCursor> children = children_of(cursor);
    if (clang_getCursorKind(cursor) == CXCursor_CompoundStmt) {
        for (std::size_t index = 0; index < children.size(); ++index) {
            if (!ghost_marker_of(children[index], prefix_)) {
                continue;
            }
            const auto marker = children_of(children[index]).front();
            if (in_expression) {
                error(
                    "a ghost declaration inside an expression can change its type, captures or exception specification",
                    "declare ghost state in the enclosing verified block (SPEC.md GHOST-002)", marker);
                return;
            }
            markers_.insert(physical_offset(marker));
            if (index + 1 >= children.size() || clang_getCursorKind(children[index + 1]) != CXCursor_DeclStmt) {
                error("this ghost declaration was not resolved", {}, children[index]);
                continue;
            }
            unsigned end = 0;
            clang_getFileLocation(clang_getRangeEnd(clang_getCursorExtent(cursor)), nullptr, nullptr, nullptr, &end);
            for (const CXCursor declared : children_of(children[index + 1])) {
                admit(declared);
                scopes_[take(clang_getCursorSpelling(declared))].push_back({physical_offset(declared), end});
            }
        }
    }
    for (const CXCursor child : children) {
        declare(child, depth + 1, in_expression || clang_isExpression(clang_getCursorKind(cursor)) != 0);
    }
}

void GhostScan::admit(CXCursor declaration) {
    const std::string name = take(clang_getCursorSpelling(declaration));
    if (clang_getCursorKind(declaration) != CXCursor_VarDecl) {
        error("a ghost declaration declares only variables", {}, declaration);
        return;
    }
    ghosts_.push_back(declaration);
    const enum CX_StorageClass storage = clang_Cursor_getStorageClass(declaration);
    if ((storage != CX_SC_None && storage != CX_SC_Auto) || clang_getCursorTLSKind(declaration) != CXTLS_None) {
        error("ghost '" + name + "' is not a local with automatic storage",
              "ghost state is local to one verified body (SPEC.md 25)", declaration);
        return;
    }
    const CXType type = clang_getCursorType(declaration);
    if (const std::optional<std::string> refusal = ghost_type_refusal(type)) {
        error("ghost '" + name + "' has type '" + take(clang_getTypeSpelling(type)) +
                  "', which ghost state may not have: " + *refusal,
              "ghost state is a value: a scalar, an enumeration, a class or an array of such values, or a "
              "mathematical value, whose copy and destruction have no effect (SPEC.md GHOST-001, GHOST-002)",
              declaration);
        return;
    }
    const CXCursor initializer = clang_Cursor_getVarDeclInitializer(declaration);
    if (clang_Cursor_isNull(initializer) == 0) {
        admit_initializer(initializer, name, "the initializer of ghost '" + name + "'", initializer);
        return;
    }
    // Declared without a value, a ghost of a machine type holds what C++ leaves
    // such a local: an indeterminate value no proof may read, or for a class
    // what its default member initializers give. A mathematical value is never
    // indeterminate (SPEC.md 19.1).
    if (mathematical_ghost(type)) {
        error("ghost '" + name + "' is declared without a value",
              "a mathematical value has no indeterminate state, and nothing may write ghost state later", declaration);
        return;
    }
    for (const ImpliedInitializer& implied : default_initializers(type)) {
        if (!admit_initializer(implied.value, name,
                               "the default member initializer of '" + implied.member + "', which ghost '" + name +
                                   "' evaluates,",
                               declaration)) {
            return;
        }
    }
}

bool GhostScan::admit_initializer(CXCursor initializer, const std::string& ghost, const std::string& what,
                                  CXCursor at) {
    if (const std::optional<std::string> effect = ghost_effect(initializer, 0)) {
        error(what + " has " + *effect,
              "a ghost declaration leaves the program whole, so its initializer never runs and may have no effect "
              "(SPEC.md GHOST-001)",
              at);
        return false;
    }
    collect_calls(initializer, ghost, 0);
    return true;
}

void GhostScan::collect_calls(CXCursor cursor, const std::string& ghost, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return;
    }
    for (const ImpliedInitializer& implied : implied_initializers(cursor)) {
        collect_calls(implied.value, ghost, depth + 1);
    }
    if (clang_getCursorKind(cursor) == CXCursor_CallExpr && !mathematical_intrinsic_call(cursor)) {
        const CXCursor callee = clang_getCursorReferenced(cursor);
        if (!evaluates_silently(cursor)) {
            calls.push_back(Function::GhostCall{clang_Cursor_isNull(callee) != 0 ? std::string{} : symbol_of(callee),
                                                take(clang_getCursorSpelling(cursor)), ghost,
                                                presumed_location(clang_getCursorLocation(cursor))});
        }
        // What a default argument the call relies on calls, the initializer
        // calls too (SPEC.md R.16). One that is not resolved has been
        // refused by `ghost_effect` already.
        const int count = call_argument_count(cursor, callee);
        for (int index = 0; index < count; ++index) {
            const CXCursor argument = call_argument(cursor, callee, static_cast<unsigned>(index));
            if (!is_default_argument(argument)) {
                continue;
            }
            if (const std::expected<CXCursor, std::string> initializer =
                    default_argument_of(callee, static_cast<unsigned>(index))) {
                collect_calls(*initializer, ghost, depth + 1);
            }
        }
    }
    for (const CXCursor child : children_of(cursor)) {
        collect_calls(child, ghost, depth + 1);
    }
}

void GhostScan::leaks(CXCursor cursor, bool proof_only, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        error("statements nested too deeply to check for uses of ghost state", {}, cursor);
        return;
    }
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_DeclRefExpr || kind == CXCursor_MemberRefExpr || clang_isDeclaration(kind) != 0)
        resolved_.insert(physical_offset(cursor));
    if (kind == CXCursor_VarDecl) {
        proof_only = proof_only || take(clang_getCursorSpelling(cursor)).starts_with(prefix_) || is_ghost(cursor);
    }
    if (kind == CXCursor_DeclRefExpr && !proof_only) {
        const CXCursor referenced = clang_getCursorReferenced(cursor);
        if (is_ghost(referenced)) {
            error("ghost '" + take(clang_getCursorSpelling(referenced)) + "' is used by code that runs",
                  "ghost state leaves the program before it runs, so no returned value, branch, index, argument, "
                  "initializer or write may depend on it (SPEC.md GHOST-002)",
                  cursor);
        }
    }
    // A name the text only mentions, as `g` in `decltype(g)`, leaks too: its
    // declaration leaves the program.
    for (const CXCursor child : bridge::written_children_of(cursor)) {
        // `[&r = g]` names `g` nowhere among the lambda's children.
        if (const CXCursor bound = capture_initializer(child, cursor);
            clang_getCursorKind(bound) == CXCursor_DeclRefExpr) {
            leaks(bound, proof_only, depth + 1);
        }
        leaks(child, proof_only, depth + 1);
    }
}

// libclang omits some written operands altogether, including lambda default
// template arguments, alignas and bit widths. Every marker must have been
// checked as a statement and every possible use must have a resolution.
void GhostScan::check_tokens(CXCursor body) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(body);
    const auto extent = clang_getCursorExtent(body);
    const std::string marker = prefix_ + "ghost_";
    if (ghosts_.empty()) {
        CXFile first = nullptr;
        CXFile last = nullptr;
        unsigned begin = 0;
        unsigned end = 0;
        clang_getFileLocation(clang_getRangeStart(extent), &first, nullptr, nullptr, &begin);
        clang_getFileLocation(clang_getRangeEnd(extent), &last, nullptr, nullptr, &end);
        std::size_t size = 0;
        const char* text = first != nullptr ? clang_getFileContents(unit, first, &size) : nullptr;
        if (text && first == last && begin < end && end <= size &&
            !std::string_view(text + begin, end - begin).contains(marker))
            return;
    }
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, extent, &tokens, &count);
    if (count == 0)
        error("the tokens of a body could not be checked for ghost state", {}, body);
    for (unsigned i = 0; i < count; ++i) {
        if (clang_getTokenKind(tokens[i]) != CXToken_Identifier)
            continue;
        const auto location = clang_getTokenLocation(unit, tokens[i]);
        unsigned offset = 0;
        clang_getFileLocation(location, nullptr, nullptr, nullptr, &offset);
        const std::string name = take(clang_getTokenSpelling(unit, tokens[i]));
        if (name.starts_with(marker) && !markers_.contains(offset)) {
            errors.push_back({"a ghost declaration is hidden inside a construct the verifier cannot inspect",
                              "declare ghost state in the enclosing verified block (SPEC.md GHOST-002)",
                              presumed_location(location)});
            break;
        }
        const auto found = scopes_.find(name);
        if (found != scopes_.end() && !resolved_.contains(offset) &&
            std::ranges::any_of(found->second,
                                [&](const Scope& scope) { return scope.begin < offset && offset < scope.end; })) {
            errors.push_back({"the use of '" + name + "' in the scope of a ghost cannot be resolved",
                              "code that runs must be independent of ghost state (SPEC.md GHOST-002)",
                              presumed_location(location)});
            break;
        }
    }
    clang_disposeTokens(unit, tokens, count);
}

// Whether `statement` is the declaration the projector put just before a ghost
// declaration (SPEC.md 25), which is then the next statement of the block.
bool ghost_marker_of(CXCursor statement, const std::string& prefix) {
    if (prefix.empty() || clang_getCursorKind(statement) != CXCursor_DeclStmt) {
        return false;
    }
    const std::vector<CXCursor> declared = children_of(statement);
    return declared.size() == 1 && clang_getCursorKind(declared.front()) == CXCursor_VarDecl &&
           take(clang_getCursorSpelling(declared.front())).starts_with(prefix + "ghost_");
}

// Ghost state declared here (SPEC.md 25): each variable the declaration
// after the marker declares is a proof-only value, stated as a term over the
// versions current here. Its initializer never runs, so it is read the way a
// specification expression is, and nothing it names is written. Whether the
// declaration and every use of it are admissible was decided before the body
// was lowered (`GhostScan`).
std::optional<Expr> BodyLowering::lower_ghost(const Continuation& from, const Locals& locals, unsigned depth) {
    const std::vector<CXCursor>& statements = *from.statements;
    if (from.index + 1 >= statements.size() || clang_getCursorKind(statements[from.index + 1]) != CXCursor_DeclStmt) {
        return reject("a ghost declaration was not resolved");
    }
    // No label of a switch follows a ghost declaration in the same body: a
    // jump to it would bypass the declaration's initialization.
    return lower_ghost_declaration(children_of(statements[from.index + 1]), 0,
                                   Continuation{from.outer, from.statements, from.index + 2}, locals, depth);
}

std::optional<Expr> BodyLowering::lower_ghost_declaration(const std::vector<CXCursor>& declared, std::size_t index,
                                                          const Continuation& next, const Locals& locals,
                                                          unsigned depth) {
    if (index == declared.size()) {
        return lower_statements(next, locals, depth + 1);
    }
    // SPEC: GHOST-001, GHOST-002, FLOAT-003. GhostScan has checked the
    // whole declaration for effects. Split a floating initializer before
    // forming its reads, keeping the selected value only in this proof path.
    if (const auto selected = selection_to_split(declared[index])) {
        const auto replay = [&](const Locals& state) {
            return lower_ghost_declaration(declared, index, next, state, depth + 1);
        };
        return lower_selection(*selected, declared[index], replay, locals, depth);
    }
    // The places one declarator reads are bound around it and what follows, as
    // a statement's are.
    return forming(declared[index], [&] {
        return lower_ghost_variable(
            declared[index], locals,
            [&](const Locals& declaring) {
                return lower_ghost_declaration(declared, index + 1, next, declaring, depth);
            },
            depth);
    });
}

// One ghost, then `rest` with it in scope. A ghost of a class or an array is
// tracked member by member, as a local of that type is, and one of a machine
// type without a value as a local nothing has assigned: every read of it owes
// that something has (SPEC.md DEFINEDBEHAVIOR-010), and nothing can, since no
// code that runs names it.
std::optional<Expr> BodyLowering::lower_ghost_variable(CXCursor declaration, const Locals& locals, const Branch& rest,
                                                       unsigned depth) {
    const std::string name = take(clang_getCursorSpelling(declaration));
    if (clang_getCursorKind(declaration) != CXCursor_VarDecl) {
        return reject("ghost '" + name + "' was not resolved");
    }
    const CXType written = clang_getCursorType(declaration);
    auto domain = collection_type(written, 0, refinements, declaration);
    Type type = domain ? std::move(*domain) : convert_type(written, 0, ReferenceModel::Opaque, refinements);
    const bool collection = type.kind == TypeKind::Value && source::is_math_collection(type.representation.identity);
    const bool sum = source::is_sum(type.representation.kind) && type.representation.rejection.empty();
    if (type.kind == TypeKind::Value && !collection && !sum) {
        return lower_object(declaration, name, type, locals, rest, depth);
    }
    if (!scalar_type(type) && !collection && !sum) {
        return reject("ghost '" + name + "' has type '" + type.spelling + "', which is not modeled");
    }
    if (refinements != nullptr) {
        auto resolved = refinements_of(declaration, written, *refinements);
        if (!resolved)
            return reject(resolved.error().message);
        type.refinements = std::move(*resolved);
    }
    CXCursor initializer = clang_Cursor_getVarDeclInitializer(declaration);
    const bool mathematical = mathematical_ghost(written);
    if (clang_Cursor_isNull(initializer) != 0) {
        if (mathematical) {
            return reject("ghost '" + name + "' was not resolved");
        }
        return lower_unassigned(declaration, name, type, locals, rest);
    }
    const bool listed = clang_getCursorKind(initializer) == CXCursor_InitListExpr;
    if (listed) {
        // `T x{}` is the zero of its type, which the list itself evaluates to.
        const std::vector<CXCursor> elements = children_of(initializer);
        if (elements.size() > 1 || (elements.empty() && mathematical)) {
            return reject("the initializer of ghost '" + name + "' is not a single modeled value");
        }
        if (elements.size() == 1) {
            initializer = elements[0];
        }
    }
    Locals declaring = locals;
    if (!form_places(initializer, declaring)) {
        return std::nullopt;
    }
    Expr value = build_expression(initializer, signature, declaring, 0);
    // The element of a braced list is shown as written, without the conversion
    // its initialization performs, which no mathematical domain has (SPEC.md
    // CXXTYPE-007).
    if (listed && scalar_type(type) && !mathematical && (value.type.kind != TypeKind::Int || value.type.width != 0)) {
        Expr given = value;
        if (std::optional<Expr> converted = scalar_conversion(std::move(given), type, initializer)) {
            value = std::move(*converted);
        }
    }
    if (!std::holds_alternative<Unsupported>(value.node) &&
        (!same_modeled_value(type, value.type) || (collection && !same_math_value_type(type, value.type)))) {
        return reject("initializing ghost '" + name + "' of type '" + type.spelling + "' from '" + value.type.spelling +
                      "' is a conversion that is not modeled");
    }
    const std::uint32_t version = next_version++;
    declaring.push_back(Local{.declaration = declaration, .version = version, .type = type, .spelling = name});
    std::optional<Expr> body = rest(declaring);
    if (!body) {
        return std::nullopt;
    }
    return bind(version, place_of(declaring, declaring.size() - 1), std::move(value), std::move(*body), declaration,
                type);
}

} // namespace cppl::clangbridge::detail
