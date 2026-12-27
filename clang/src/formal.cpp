#include "formal.hpp"

#include "access.hpp"
#include "aggregate_values.hpp"
#include "call_objects.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/projection.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "domains.hpp"
#include "expressions.hpp"
#include "intrinsics.hpp"
#include "places.hpp"
#include "refinement_indices.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "smart_pointers.hpp"
#include "specification_effects.hpp"
#include "symbols.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <iterator>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// A contract clause as the projector emitted it (SPEC.md 12.10, ARCHITECTURE.md
// 25): its formal proposition, built from the shape the projector recorded with
// every C++ leaf resolved by Clang, and its memory capabilities, read apart
// from the predicates they are conjoined with.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::strip_parens;
using bridge::take;

namespace {

// Remove only transparent implicit argument wrappers. Keep explicit source
// casts, since they are part of the index expression the author wrote.
CXCursor original_index(CXCursor cursor) {
    const CXCursor index = strip_parens(cursor);
    return clang_getCursorKind(index) == CXCursor_UnexposedExpr ? clang_getNullCursor() : index;
}

bool reads_declaration(CXCursor expression, CXCursor declaration) {
    struct Search {
        CXCursor declaration;
        bool found;
        std::size_t remaining;
    };
    Search search{clang_getCanonicalCursor(declaration), false, 4096};
    const auto visit = [](CXCursor at, CXCursor, CXClientData data) {
        auto& state = *static_cast<Search*>(data);
        if (state.remaining == 0) {
            state.found = true;
            return CXChildVisit_Break;
        }
        --state.remaining;
        if (clang_getCursorKind(at) == CXCursor_DeclRefExpr &&
            clang_equalCursors(clang_getCanonicalCursor(clang_getCursorReferenced(at)), state.declaration)) {
            state.found = true;
            return CXChildVisit_Break;
        }
        return CXChildVisit_Recurse;
    };
    if (visit(expression, clang_getNullCursor(), &search) == CXChildVisit_Recurse)
        clang_visitChildren(expression, visit, &search);
    return search.found;
}

// Whether an expression reads the object of the member function it stands in,
// by name or through `this`.
bool reads_implicit_object(CXCursor expression) {
    bool found = false;
    const auto visit = [](CXCursor at, CXCursor, CXClientData data) {
        const CXCursorKind kind = clang_getCursorKind(at);
        if (kind == CXCursor_CXXThisExpr || (kind == CXCursor_MemberRefExpr && names_no_object(at))) {
            *static_cast<bool*>(data) = true;
            return CXChildVisit_Break;
        }
        return CXChildVisit_Recurse;
    };
    if (visit(expression, clang_getNullCursor(), &found) == CXChildVisit_Recurse)
        clang_visitChildren(expression, visit, &found);
    return found;
}

std::expected<Expr, std::string> dependent_membership(const source::ProjectionShape& shape, CXCursor binder,
                                                      CXCursor marker_statement, CXCursor application,
                                                      const Signature& outer, const Signature& scope,
                                                      const Locals& reading, bool equality = false) {
    const auto known = std::ranges::find_if(outer.refinements, [&](const Selection::Refinement& entry) {
        return entry.probe == shape.dependent_refinement;
    });
    if (known == outer.refinements.end() || known->index_count == 0 || known->index_count > 32)
        return std::unexpected("dependent binder has no resolved indexed refinement declaration");
    const auto declarations = children_of(marker_statement);
    if (clang_getCursorKind(marker_statement) != CXCursor_DeclStmt || declarations.size() != 1 ||
        clang_getCursorKind(declarations[0]) != CXCursor_VarDecl)
        return std::unexpected("malformed dependent binder identity marker");
    const auto marker = declarations[0];
    const auto marker_type = clang_getCursorType(marker);
    if (marker_type.kind != CXType_Pointer)
        return std::unexpected("dependent family marker is not a pointer to its written alias");
    const auto written_carrier = clang_getPointeeType(marker_type);
    auto refined = refinements_of(marker, written_carrier, outer.refinements);
    // In particular a shadowing ordinary alias, or another refinement with
    // the same name, must not inherit the selected family's predicate.
    if (!refined || refined->empty() || refined->front().identity != known->probe ||
        refined->front().arguments.size() != known->index_count)
        return std::unexpected("dependent binder resolves to a different source refinement family");
    const auto carrier =
        clang_getCanonicalType(clang_getUnqualifiedType(equality ? written_carrier : clang_getCursorType(binder)));
    auto model = convert_type(carrier, 0, ReferenceModel::Opaque, &outer.refinements);
    if (auto collection = collection_type(written_carrier, 0, &outer.refinements))
        model = std::move(*collection);
    if ((model.kind != TypeKind::Int && model.kind != TypeKind::Bool && model.kind != TypeKind::Value) ||
        !model.representation.rejection.empty() || !clang_equalTypes(carrier, clang_getCanonicalType(written_carrier)))
        return std::unexpected("dependent binder does not have the family's independent modeled carrier");
    application = original_index(application);
    const auto callee = clang_getCursorReferenced(application);
    if (clang_getCursorKind(application) != CXCursor_CallExpr ||
        (clang_getCursorKind(callee) != CXCursor_FunctionDecl && clang_getCursorKind(callee) != CXCursor_CXXMethod) ||
        take(clang_getCursorSpelling(callee)) != known->probe)
        return std::unexpected("dependent binder's predicate probe was not resolved");
    const auto parameters = parameters_of(callee);
    const int count = clang_Cursor_getNumArguments(application);
    if (count < 0 || parameters.size() != known->index_count + 1 ||
        static_cast<std::size_t>(count) != parameters.size() ||
        !clang_equalTypes(carrier, clang_getCanonicalType(clang_getCursorType(parameters.back()))))
        return std::unexpected("dependent refinement's predicate telescope differs from its resolved alias");
    Call membership;
    membership.callee_usr = symbol_of(callee);
    membership.callee_name = "membership in " + known->name;
    membership.formal_membership = known->probe;
    for (std::size_t index = 0; index < parameters.size(); ++index) {
        const auto argument = clang_Cursor_getArgument(application, static_cast<unsigned>(index));
        const auto original = original_index(argument);
        if (clang_Cursor_isNull(original))
            return std::unexpected("unresolved dependent refinement argument");
        const bool self = index + 1 == parameters.size();
        if (self && equality) {
            // Equality's probe carries a dummy carrier expression, not a
            // source operand. Confirm its type but never admit it as evidence.
            if (!clang_equalTypes(carrier, clang_getCanonicalType(clang_getCursorType(argument))))
                return std::unexpected("dependent equality marker has a different carrier");
            continue;
        }
        if (self) {
            // A structural carrier may have a transparent memberwise copy
            // around the proof-only argument. Only the actual binder can
            // denote self; never accept an arbitrary expression of its type.
            const auto read = original_index(aggregates::copied_value(original));
            if (clang_getCursorKind(read) != CXCursor_DeclRefExpr ||
                !clang_equalCursors(clang_getCanonicalCursor(clang_getCursorReferenced(read)),
                                    clang_getCanonicalCursor(binder)) ||
                !clang_equalTypes(carrier, clang_getCanonicalType(clang_getUnqualifiedType(clang_getCursorType(read)))))
                return std::unexpected("dependent membership does not test its own bound value");
            Expr value = build_expression(read, scope, reading, 0);
            if (std::holds_alternative<Unsupported>(value.node))
                return std::unexpected("dependent carrier binder has no modeled value");
            membership.arguments.push_back(std::move(value));
            continue;
        }
        if (!equality && reads_declaration(original, binder)) {
            // An index is stated before the binder's own name is introduced.
            // Never capture that newly introduced name in its index expression.
            return std::unexpected("a dependent index reads the value it is binding");
        }
        const auto expected = refinement_indices::type(parameters[index]);
        const auto actual = refinement_indices::type(original);
        if (!expected || !actual)
            return std::unexpected("a dependent index is not a modeled integral value");
        if (!refinement_indices::same(*actual, *expected)) {
            // Admit an implicit conversion precisely when the entire source
            // integer domain embeds in the target. For other conversions,
            // only a checked constant (or a source-written explicit cast)
            // can provide the exact index value, never a silently wrapped one.
            const bool widening = refinement_indices::embeds(*actual, *expected);
            if (!widening) {
                const auto before = refinement_indices::constant(original);
                const auto after = refinement_indices::constant(argument);
                if (!before || !after || *before != *after ||
                    !refinement_indices::fits(*expected, refinement_indices::exact(*before)))
                    return std::unexpected("a symbolic index needs an explicit conversion to its declared index type");
            }
        }
        Expr value = build_expression(argument, self ? scope : outer, reading, 0);
        if (std::holds_alternative<Unsupported>(value.node))
            return std::unexpected("a dependent index or its bound value has no modeled expression");
        membership.arguments.push_back(std::move(value));
    }
    Expr result;
    result.type.kind = TypeKind::Proposition;
    result.type.spelling = "Prop";
    result.location = presumed_location(clang_getCursorLocation(application));
    result.node = std::move(membership);
    return result;
}

// The schema describes only syntax emitted by the projector. Every C++ leaf,
// parameter type and declaration reference is resolved independently by Clang.
std::expected<Expr, std::string> build_formal(CXCursor cursor, const source::ProjectionShape& shape,
                                              const Signature& signature, unsigned depth,
                                              const Locals* locals = nullptr) {
    const Locals none;
    const Locals& reading = locals != nullptr ? *locals : none;
    using Kind = source::ProjectionKind;
    if (depth > kMaxExpressionDepth)
        return std::unexpected("formal proposition nests too deeply");
    // A capability is a statement about storage, not a value, so it cannot be an
    // operand of a logical connective that the kernel would then have to check.
    // Combining capabilities is a contract-level matter: state them as separate
    // clauses (SPEC.md 12.10).
    if (shape.kind == Kind::Readable || shape.kind == Kind::Writable || shape.kind == Kind::Capabilities)
        return std::unexpected("a memory capability states storage permission, not a value, so it cannot be an "
                               "operand of a proposition");
    if (shape.kind == Kind::Expression) {
        if (!shape.children.empty())
            return std::unexpected("malformed expression projection");
        return build_expression(cursor, signature, reading, 0);
    }
    cursor = strip_parens(cursor);
    if (clang_getCursorKind(cursor) == CXCursor_UnexposedExpr)
        return std::unexpected("malformed formal expression wrapper");
    Expr result;
    result.type.kind = TypeKind::Proposition;
    result.type.spelling = "Prop";
    result.location = presumed_location(clang_getCursorLocation(cursor));

    if (shape.kind == Kind::DependentMembership) {
        if (!shape.children.empty() || shape.dependent_refinement.empty() || signature.parameters.empty() ||
            signature.parameters.size() > 4096 ||
            (!shape.dependent_result &&
             static_cast<std::size_t>(shape.dependent_parameter) + 1 != signature.parameters.size()) ||
            (shape.dependent_result && shape.executable_parameter) ||
            clang_getCursorKind(cursor) != CXCursor_LambdaExpr)
            return std::unexpected("malformed dependent signature membership projection");
        std::optional<CXCursor> body;
        for (const auto child : children_of(cursor)) {
            if (clang_getCursorKind(child) == CXCursor_ParmDecl)
                return std::unexpected("a dependent signature probe cannot introduce an extra parameter");
            if (clang_getCursorKind(child) != CXCursor_CompoundStmt)
                continue;
            if (body)
                return std::unexpected("dependent signature probe has multiple bodies");
            body = child;
        }
        if (!body)
            return std::unexpected("dependent signature probe has no body");
        const auto statements = children_of(*body);
        if (statements.size() != 3 || clang_getCursorKind(statements[2]) != CXCursor_ReturnStmt)
            return std::unexpected("dependent signature probe has a malformed application");
        // The probe declares the parameters its type is written after and then
        // the value it binds, so no later parameter is in scope to be read.
        const auto ordinal = signature.parameters.size() - 1;
        if (shape.executable_parameter) {
            const auto written = clang_getCursorType(signature.parameters[ordinal]);
            const auto value = convert_type(written, 0, ReferenceModel::Opaque, &signature.refinements);
            const bool record =
                value.kind == TypeKind::Value && value.representation.kind == source::RepresentationKind::Record &&
                value.representation.rejection.empty() && !value.projections.empty() &&
                value.projections.size() == value.representation.components.size() && !has_mutable_member(written);
            if (!clang_isConstQualifiedType(written) || clang_isVolatileQualifiedType(written) ||
                passing_of(written) != source::ParameterPassing::Value ||
                (value.kind != TypeKind::Int && value.kind != TypeKind::Bool && !record))
                return std::unexpected("an executable dependent parameter must be a const scalar value or an immutable "
                                       "modeled record passed by value (SPEC.md DEP-006)");
        }
        const auto application = original_index(statements[1]);
        const int count = clang_Cursor_getNumArguments(application);
        if (count < 2 || count > 33)
            return std::unexpected("dependent signature index arity is invalid");
        // Compare declarations, not spelling, so shadowing cannot manufacture a
        // stable index.
        for (int i = 0; i + 1 < count; ++i) {
            const auto arg = clang_Cursor_getArgument(application, static_cast<unsigned>(i));
            if (shape.dependent_result || shape.executable_parameter) {
                // The body, or a function it calls, may change what the object
                // holds (SPEC.md DEP-002, DEP-006).
                if (signature.receiver.has_value() && reads_implicit_object(arg))
                    return std::unexpected("a dependent signature index must read a by-value parameter the body cannot "
                                           "modify, never the object of the member function");
                for (std::size_t j = 0; j < ordinal; ++j) {
                    const auto type = clang_getCursorType(signature.parameters[j]);
                    // A parameter the body may write, or storage the caller
                    // may reach, has no one value the signature can name
                    // (SPEC.md DEP-002, DEP-006). A reference type is never
                    // `const` itself ([dcl.ref]/1).
                    if (has_mutable_member(type) && reads_declaration(arg, signature.parameters[j]))
                        return std::unexpected("a dependent signature index reads a parameter with a mutable member "
                                               "(SPEC.md DEP-002, DEP-006, CLASS-009)");
                    if ((!clang_isConstQualifiedType(type) || clang_isVolatileQualifiedType(type) ||
                         designates_storage(type)) &&
                        reads_declaration(arg, signature.parameters[j]))
                        return std::unexpected(
                            "a dependent signature index must read a by-value parameter the body cannot modify: "
                            "declare it const");
                }
            }
        }
        return dependent_membership(shape, signature.parameters[ordinal], statements[0], statements[1], signature,
                                    signature, reading);
    }
    if (shape.kind == Kind::Equality && !shape.dependent_refinement.empty()) {
        if (!shape.children.empty() || clang_getCursorKind(cursor) != CXCursor_LambdaExpr)
            return std::unexpected("malformed dependent equality projection");
        std::optional<CXCursor> body;
        for (const auto child : children_of(cursor)) {
            if (clang_getCursorKind(child) == CXCursor_ParmDecl)
                return std::unexpected("dependent equality introduced an unexpected binder");
            if (clang_getCursorKind(child) == CXCursor_CompoundStmt) {
                if (body)
                    return std::unexpected("dependent equality has multiple scopes");
                body = child;
            }
        }
        if (!body)
            return std::unexpected("dependent equality has no scope");
        const auto statements = children_of(*body);
        if (statements.size() != 3 || clang_getCursorKind(statements[2]) != CXCursor_ReturnStmt)
            return std::unexpected("dependent equality has no exact family/operand projection");
        const auto values = children_of(statements[2]);
        if (values.size() != 1)
            return std::unexpected("dependent equality has no operand probe");
        auto application = dependent_membership(shape, clang_getNullCursor(), statements[0], statements[1], signature,
                                                signature, reading, true);
        if (!application)
            return application;
        auto operands =
            build_formal(values[0], source::ProjectionShape{Kind::Equality, {}}, signature, depth + 1, locals);
        if (!operands)
            return operands;
        auto* eq = std::get_if<FormalEquality>(&operands->node);
        auto* member = std::get_if<Call>(&application->node);
        if (!eq || !member || eq->operands.size() != 2)
            return std::unexpected("dependent equality has no exact carrier operands");
        const auto declarations = children_of(statements[0]);
        if (declarations.size() != 1)
            return std::unexpected("dependent equality lost its family marker");
        const auto marker_type = clang_getCursorType(declarations[0]);
        if (marker_type.kind != CXType_Pointer)
            return std::unexpected("dependent equality lost its carrier pointer");
        const auto written = clang_getPointeeType(marker_type);
        auto carrier = convert_type(clang_getCanonicalType(written), 0, ReferenceModel::Opaque, &signature.refinements);
        if (auto collection = collection_type(written, 0, &signature.refinements))
            carrier = std::move(*collection);
        if (!bridge::same_modeled_value(carrier, eq->operand_type))
            return std::unexpected("dependent equality operand carrier differs from its family");
        member->dependent_equality = true;
        for (auto& operand : eq->operands)
            member->arguments.push_back(std::move(operand));
        return application;
    }

    if (shape.kind == Kind::Equality) {
        if (!shape.children.empty() || clang_getCursorKind(cursor) != CXCursor_CallExpr)
            return std::unexpected("malformed equality probe");
        const auto method = clang_getCursorReferenced(cursor);
        const auto formals = parameters_of(method);
        if (clang_getCursorKind(method) != CXCursor_CXXMethod || formals.size() != 2 ||
            clang_Cursor_getNumArguments(cursor) != 3)
            return std::unexpected("malformed equality operands");
        const auto first = clang_getCanonicalType(clang_getCursorType(formals[0]));
        const auto second = clang_getCanonicalType(clang_getCursorType(formals[1]));
        if (clang_equalTypes(first, second) == 0)
            return std::unexpected("equality operand types differ");
        // The equality helper takes its operands by reference so it imposes no
        // copy on the values compared. The operand type is the referent's, with
        // the refinement it is written as, which obligation construction must
        // see to refuse an equality between values of a refinement type.
        FormalEquality equality{convert_type(first, 0, ReferenceModel::Referent, &signature.refinements), {}};
        if (auto collection =
                collection_type(clang_getCursorType(formals[0]), 0, &signature.refinements, formals[0], &signature))
            equality.operand_type = std::move(*collection);
        auto refined =
            refinements_of(formals[0], clang_getPointeeType(clang_getCursorType(formals[0])), signature.refinements);
        if (!refined)
            return std::unexpected("formal equality operand type has " + refined.error().message);
        equality.operand_type.refinements = std::move(*refined);
        // The first operator() argument is the closure object.
        for (unsigned index = 1; index < 3; ++index)
            equality.operands.push_back(
                build_expression(clang_Cursor_getArgument(cursor, index), signature, reading, 0));
        result.node = std::move(equality);
        return result;
    }

    if (clang_getCursorKind(cursor) != CXCursor_LambdaExpr)
        return std::unexpected("Clang did not resolve this implication or quantifier, which C++L states for it as a "
                               "closure; before C++17 a closure is not a literal type (C++ [basic.types])");
    std::vector<CXCursor> binders;
    std::vector<CXCursor> bodies;
    for (const auto child : children_of(cursor)) {
        if (clang_getCursorKind(child) == CXCursor_ParmDecl)
            binders.push_back(child);
        if (clang_getCursorKind(child) == CXCursor_CompoundStmt)
            bodies.push_back(child);
    }
    if (bodies.size() != 1)
        return std::unexpected("formal scope requires one body");
    const auto statements = children_of(bodies[0]);
    if (shape.kind == Kind::Universal || shape.kind == Kind::Existential) {
        const bool existential = shape.kind == Kind::Existential;
        const std::string word = existential ? "exists" : "forall";
        const bool dependent = !shape.dependent_refinement.empty();
        if (binders.empty() || shape.children.size() != 1 || statements.size() != (dependent ? 3u : 1u) ||
            (dependent && binders.size() != 1) || clang_getCursorKind(statements.back()) != CXCursor_ReturnStmt)
            return std::unexpected(word + " requires binders and one proposition");
        const auto values = children_of(statements.back());
        if (values.size() != 1)
            return std::unexpected(word + " has no proposition");
        Signature scope = signature;
        scope.parameters.insert(scope.parameters.end(), binders.begin(), binders.end());
        // DEP-006. The declaration used to apply the predicate and the
        // source name used in the body occupy the same logical slot. The
        // latter comes into scope only after the indices have been read.
        auto expression = values.front();
        if (dependent) {
            const auto lambda = original_index(expression);
            if (clang_getCursorKind(lambda) != CXCursor_LambdaExpr)
                return std::unexpected("a dependent quantifier has no binder scope (SPEC.md DEP-006)");
            std::optional<CXCursor> named, block;
            for (const auto child : children_of(lambda)) {
                if (clang_getCursorKind(child) == CXCursor_ParmDecl) {
                    if (named)
                        return std::unexpected("a dependent quantifier introduces extra binders");
                    named = child;
                } else if (clang_getCursorKind(child) == CXCursor_CompoundStmt) {
                    if (block)
                        return std::unexpected("a dependent quantifier has multiple bodies");
                    block = child;
                }
            }
            if (!named || !block ||
                !clang_equalTypes(clang_getCanonicalType(clang_getCursorType(*named)),
                                  clang_getCanonicalType(clang_getCursorType(binders.front()))))
                return std::unexpected("a dependent quantifier changes its bound type (SPEC.md DEP-006)");
            const auto returned = children_of(*block);
            if (returned.size() != 1 || clang_getCursorKind(returned.front()) != CXCursor_ReturnStmt)
                return std::unexpected("a dependent binder must return one proposition");
            const auto body_value = children_of(returned.front());
            if (body_value.size() != 1)
                return std::unexpected("a dependent quantifier has no proposition");
            scope.parameters.back() = *named;
            expression = body_value.front();
        }
        auto body = build_formal(expression, shape.children[0], scope, depth + 1, locals);
        if (!body)
            return body;
        // A binder ranges over the values of the type it is written with, so a
        // refinement is recovered from the written type exactly as a
        // parameter's is (SPEC.md FORALL-001, EXISTS-001).
        std::vector<Type> quantified;
        for (const auto binder : binders) {
            // Recover declared member types before Clang erases aliases in
            // the projections. The outer alias below only covers the binder.
            Type binder_type =
                convert_type(clang_getCursorType(binder), 0, ReferenceModel::Opaque, &signature.refinements);
            if (auto collection =
                    collection_type(clang_getCursorType(binder), 0, &signature.refinements, binder, &scope))
                binder_type = std::move(*collection);
            auto refined = refinements_of(binder, clang_getCursorType(binder), signature.refinements);
            if (!refined)
                return std::unexpected(word + " binder '" + take(clang_getCursorSpelling(binder)) + "' has " +
                                       refined.error().message);
            binder_type.refinements = std::move(*refined);
            quantified.push_back(std::move(binder_type));
        }
        if (dependent) {
            scope.parameters.back() = binders.front();
            // The helper may be an alias of an already refined scalar. Its
            // membership is part of the resolved family's predicate; keep
            // the binder on the erased carrier so no zero-index restriction
            // from the identity marker can leak into the proof.
            quantified.front().refinements.clear();
            auto guard =
                dependent_membership(shape, binders.front(), statements[0], statements[1], signature, scope, reading);
            if (!guard)
                return guard;
            // Dependent range restriction: universal quantification supposes
            // the instantiated predicate, existential quantification states it
            // of the witness. The usual definedness and connective rules apply.
            Expr ranged;
            ranged.type.kind = TypeKind::Proposition;
            ranged.type.spelling = "Prop";
            ranged.location = result.location;
            if (existential)
                ranged.node = Connective{Connective::Kind::Conjunction, {std::move(*guard), std::move(*body)}};
            else
                ranged.node = Implication{{std::move(*guard), std::move(*body)}};
            *body = std::move(ranged);
        }
        std::vector<Expr> proposition;
        proposition.push_back(std::move(*body));
        if (existential)
            result.node = Existential{std::move(quantified), std::move(proposition)};
        else
            result.node = Universal{std::move(quantified), std::move(proposition)};
        return result;
    }
    if (shape.kind == Kind::Implication || shape.kind == Kind::Conjunction || shape.kind == Kind::Disjunction ||
        shape.kind == Kind::Equivalence) {
        if (!binders.empty() || shape.children.size() != 2 || statements.size() != 2)
            return std::unexpected("logical connective requires exactly two propositions");
        std::vector<Expr> operands;
        for (std::size_t index = 0; index < 2; ++index) {
            auto operand = build_formal(statements[index], shape.children[index], signature, depth + 1, locals);
            if (!operand)
                return operand;
            operands.push_back(std::move(*operand));
        }
        if (shape.kind == Kind::Implication) {
            result.node = Implication{std::move(operands)};
        } else {
            const auto kind = shape.kind == Kind::Conjunction   ? Connective::Kind::Conjunction
                              : shape.kind == Kind::Disjunction ? Connective::Kind::Disjunction
                                                                : Connective::Kind::Equivalence;
            result.node = Connective{kind, std::move(operands)};
        }
        return result;
    }
    return std::unexpected("unknown formal projection form");
}

// A capability probe's body is the projected `([](auto&&...) {})(operands)`:
// a lambda that is declared, called for its operand types and does nothing.
// Decoding it yields the capability's operands, resolved by Clang, and never an
// `Expr` that could reach the kernel.
std::expected<Capability, std::string> build_capability(CXCursor cursor, source::ProjectionKind kind,
                                                        const Signature& signature, bool nullable = false) {
    if (!source::is_memory_capability(kind)) {
        return std::unexpected(is_intrinsic(kind) ? intrinsic_refusal(cursor, kind, signature)
                                                  : std::string("malformed memory capability probe"));
    }
    const std::vector<CXCursor>& parameters = signature.parameters;
    cursor = strip_parens(cursor);
    if (clang_getCursorKind(cursor) == CXCursor_UnexposedExpr)
        return std::unexpected("malformed memory capability wrapper");
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr)
        return std::unexpected("malformed memory capability probe");
    // The first argument of the projected call is the closure object; the
    // capability's own operands follow it.
    const int arguments = clang_Cursor_getNumArguments(cursor);
    if (arguments != 2 && arguments != 3)
        return std::unexpected("a memory capability states a pointer and an optional element count");
    Capability capability;
    capability.kind = kind == source::ProjectionKind::Readable   ? Capability::Kind::Readable
                      : kind == source::ProjectionKind::Writable ? Capability::Kind::Writable
                                                                 : Capability::Kind::ValidRange;
    capability.location = presumed_location(clang_getCursorLocation(cursor));

    // In a contract the capability's pointer is one of the function's
    // parameters, so the place it names is that parameter's storage. Resolving
    // it here keeps Clang the authority on which declaration the spelling
    // refers to.
    const CXCursor pointer = strip_parens(clang_Cursor_getArgument(cursor, 1));
    if (clang_getCursorKind(pointer) != CXCursor_DeclRefExpr)
        return std::unexpected("a memory capability names a pointer parameter");
    const CXCursor declaration = clang_getCursorReferenced(pointer);
    const auto at = std::ranges::find_if(
        parameters, [&](CXCursor candidate) { return clang_equalCursors(candidate, declaration) != 0; });
    if (at == parameters.end())
        return std::unexpected("a memory capability names a pointer parameter of this function");
    // A span parameter states its own extent, so its capability covers every
    // element it views and takes no count (SPEC.md STDMODEL-016).
    const Type named = convert_type(clang_getCursorType(declaration));
    const bool span = source::is_sequence_view(named.representation.kind);
    if (span && nullable)
        return std::unexpected("only a pointer may guard a memory capability by a null test (VERIFIED-046)");
    const bool range = capability.kind == Capability::Kind::ValidRange;
    if (range && (!span || arguments != 2 || nullable ||
                  clang_getCanonicalType(clang_getCursorType(declaration)).kind != CXType_Record))
        return std::unexpected("valid_range requires a by-value span or string_view parameter (VERIFIED-049)");
    if (!range && named.representation.kind == source::RepresentationKind::StringView &&
        (capability.kind != Capability::Kind::Readable || arguments != 2))
        return std::unexpected("a string_view permits only readable(view) for element access (STDOBL-018)");
    if (span && !named.representation.rejection.empty())
        return std::unexpected("'" + named.spelling + "' is not modeled: " + named.representation.rejection);
    if (span && arguments != 2)
        return std::unexpected("a span states its own extent, so a capability of a span takes no element count");
    const CXType canonical = clang_getCanonicalType(clang_getCursorType(declaration));
    const bool owner = smart_pointer_kind(canonical) == source::RepresentationKind::UniquePtr;
    if (owner && (arguments != 2 || nullable || capability.kind != Capability::Kind::Readable))
        return std::unexpected("a unique_ptr parameter admits only readable(owner) (STDOBL-024)");
    if (!span && !owner && canonical.kind != CXType_Pointer)
        return std::unexpected("a memory capability names a pointer or a span");
    // Write access is a property of the access path, never of the storage it
    // reaches: a span or pointer of const elements grants none, whatever the
    // storage behind it permits (SPEC.md VERIFIED-036, STDMODEL-016).
    const CXType element =
        span || owner ? clang_Type_getTemplateArgumentAsType(canonical, 0) : clang_getPointeeType(canonical);
    if (capability.kind == Capability::Kind::Writable && clang_isConstQualifiedType(element) != 0)
        return std::unexpected("'writable(" + take(clang_getCursorSpelling(declaration)) +
                               ")' names elements declared const; no write is permitted through '" + named.spelling +
                               "', so it can only be 'readable'");
    capability.pointer.root.kind = PlaceRoot::Kind::Parameter;
    // The callable position, past a member function's implicit object.
    capability.pointer.root.id = signature.position(static_cast<std::size_t>(at - parameters.begin()));
    capability.pointer.spelling = take(clang_getCursorSpelling(declaration));

    if (arguments == 3)
        capability.extent.push_back(build_expression(clang_Cursor_getArgument(cursor, 2), signature, {}, 0));
    return capability;
}

// A capability clause is either one capability or a conjunction of them, which
// the projector emitted as a lambda holding one statement per operand.
std::expected<std::vector<Capability>, std::string> build_capabilities(CXCursor cursor,
                                                                       const source::ProjectionShape& shape,
                                                                       const Signature& signature, unsigned depth) {
    if (depth > kMaxExpressionDepth)
        return std::unexpected("memory capabilities nest too deeply");
    if (shape.kind == source::ProjectionKind::NullableCapability) {
        if (shape.children.size() != 1) {
            return std::unexpected("malformed memory capability conditioned on a null test");
        }
        auto one = build_capability(cursor, shape.children.front().kind, signature, true);
        if (!one) {
            return std::unexpected(one.error());
        }
        one->nullable = true;
        return std::vector<Capability>{std::move(*one)};
    }
    if (shape.kind != source::ProjectionKind::Capabilities) {
        auto one = build_capability(cursor, shape.kind, signature);
        if (!one)
            return std::unexpected(one.error());
        return std::vector<Capability>{std::move(*one)};
    }
    cursor = strip_parens(cursor);
    if (clang_getCursorKind(cursor) == CXCursor_UnexposedExpr)
        return std::unexpected("malformed memory capability wrapper");
    if (clang_getCursorKind(cursor) != CXCursor_LambdaExpr || shape.children.size() != 2)
        return std::unexpected("malformed conjunction of memory capabilities");
    std::vector<CXCursor> bodies;
    for (const auto child : children_of(cursor)) {
        if (clang_getCursorKind(child) == CXCursor_CompoundStmt)
            bodies.push_back(child);
    }
    if (bodies.size() != 1)
        return std::unexpected("a conjunction of memory capabilities requires one body");
    const auto statements = children_of(bodies[0]);
    if (statements.size() != 2)
        return std::unexpected("a conjunction of memory capabilities requires two operands");
    std::vector<Capability> capabilities;
    for (std::size_t index = 0; index < 2; ++index) {
        auto operand = build_capabilities(statements[index], shape.children[index], signature, depth + 1);
        if (!operand)
            return operand;
        capabilities.insert(capabilities.end(), std::make_move_iterator(operand->begin()),
                            std::make_move_iterator(operand->end()));
    }
    return capabilities;
}

bool is_capability_shape(const source::ProjectionShape& shape) {
    return source::is_memory_capability(shape.kind) || shape.kind == source::ProjectionKind::Capabilities ||
           shape.kind == source::ProjectionKind::NullableCapability || is_intrinsic(shape.kind);
}

// A conjunction of memory capabilities and ordinary predicates, read apart
// (SPEC.md STDMODEL-016, ARCHITECTURE.md 25): each capability leaves on the
// capability channel, and the predicates, conjoined in the order written, are
// the proposition the clause states to the kernel. The two channels together
// mean exactly the conjunction: a caller owes every part, and the body supposes
// every part.
std::expected<void, std::string> split_conjunction(CXCursor cursor, const source::ProjectionShape& shape,
                                                   const Signature& signature, std::vector<Capability>& capabilities,
                                                   std::vector<Expr>& propositions, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return std::unexpected("formal proposition nests too deeply");
    }
    if (is_capability_shape(shape)) {
        auto found = build_capabilities(cursor, shape, signature, depth + 1);
        if (!found) {
            return std::unexpected(found.error());
        }
        capabilities.insert(capabilities.end(), std::make_move_iterator(found->begin()),
                            std::make_move_iterator(found->end()));
        return {};
    }
    if (!mixes_capabilities(shape)) {
        auto proposition = build_formal(cursor, shape, signature, depth + 1);
        if (!proposition) {
            return std::unexpected(proposition.error());
        }
        propositions.push_back(std::move(*proposition));
        return {};
    }
    cursor = strip_parens(cursor);
    if (clang_getCursorKind(cursor) != CXCursor_LambdaExpr || shape.children.size() != 2) {
        return std::unexpected("malformed conjunction of a memory capability and a predicate");
    }
    std::vector<CXCursor> bodies;
    for (const auto child : children_of(cursor)) {
        if (clang_getCursorKind(child) == CXCursor_CompoundStmt) {
            bodies.push_back(child);
        }
    }
    if (bodies.size() != 1 || children_of(bodies.front()).size() != 2) {
        return std::unexpected("malformed conjunction of a memory capability and a predicate");
    }
    const std::vector<CXCursor> operands = children_of(bodies.front());
    for (std::size_t index = 0; index < 2; ++index) {
        if (auto split = split_conjunction(operands[index], shape.children[index], signature, capabilities,
                                           propositions, depth + 1);
            !split) {
            return split;
        }
    }
    return {};
}

} // namespace

// Whether a conjunction joins a memory capability with an ordinary predicate
// somewhere among its conjuncts.
bool mixes_capabilities(const source::ProjectionShape& shape, unsigned depth) {
    if (depth > kMaxExpressionDepth || shape.kind != source::ProjectionKind::Conjunction) {
        return false;
    }
    return std::ranges::any_of(shape.children, [&](const source::ProjectionShape& child) {
        return is_capability_shape(child) || mixes_capabilities(child, depth + 1);
    });
}

void extract_formal(Function& function, CXCursor cursor, const Signature& signature,
                    const source::ProjectionShape& shape) {
    function.has_body = true;
    function.body_rejection = "malformed formal proposition probe";
    const bool is_capability = is_capability_shape(shape);
    const bool mixed = mixes_capabilities(shape);
    for (const auto child : children_of(cursor)) {
        if (clang_getCursorKind(child) != CXCursor_CompoundStmt)
            continue;
        // A proposition states a fact; evaluating it writes nothing (SPEC.md
        // DOMAIN-004). One that would is refused by the write it makes.
        if (std::optional<std::string> effect = specification_effect(child)) {
            function.body_rejection = *effect;
            function.written_effect = std::move(*effect);
            return;
        }
        const auto statements = stated_statements(child);
        if (statements.size() != 1)
            return;
        // A capability probe states no value, so its body is the projected call
        // as a statement rather than a return.
        if (is_capability) {
            auto capabilities = build_capabilities(statements[0], shape, signature, 0);
            if (!capabilities) {
                function.body_rejection = capabilities.error();
                return;
            }
            function.capabilities = std::move(*capabilities);
            function.body_rejection.reset();
            return;
        }
        if (clang_getCursorKind(statements[0]) != CXCursor_ReturnStmt)
            return;
        const auto values = children_of(statements[0]);
        if (values.size() != 1)
            return;
        if (mixed) {
            std::vector<Capability> capabilities;
            std::vector<Expr> propositions;
            if (auto split = split_conjunction(values[0], shape, signature, capabilities, propositions, 0); !split) {
                function.body_rejection = split.error();
                return;
            }
            if (propositions.empty() || capabilities.empty()) {
                return;
            }
            Expr conjoined = std::move(propositions.front());
            for (std::size_t index = 1; index < propositions.size(); ++index) {
                Expr next;
                next.type.kind = TypeKind::Proposition;
                next.type.spelling = "Prop";
                next.location = conjoined.location;
                next.node =
                    Connective{Connective::Kind::Conjunction, {std::move(conjoined), std::move(propositions[index])}};
                conjoined = std::move(next);
            }
            function.capabilities = std::move(capabilities);
            function.returned_value = std::move(conjoined);
            function.body_rejection.reset();
            return;
        }
        auto expression = build_formal(values[0], shape, signature, 0);
        if (!expression) {
            function.body_rejection = expression.error();
            return;
        }
        function.returned_value = std::move(*expression);
        function.body_rejection.reset();
        return;
    }
}

// A loop invariant stating an implication, an equivalence, or a conjunction or
// disjunction of them is the proposition its form builds, each C++ leaf read in
// the loop head's scope at the versions current there, exactly as the leaf of a
// condition invariant is (GRAMMAR.md 25, 29, 30).
std::expected<Expr, std::string> build_invariant(CXCursor cursor, const source::ProjectionShape& shape,
                                                 const Signature& signature, const Locals& head) {
    return build_formal(cursor, shape, signature, 0, &head);
}

} // namespace cppl::clangbridge::detail
