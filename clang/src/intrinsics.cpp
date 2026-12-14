#include "intrinsics.hpp"

#include "cppl/source/projection.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <algorithm>
#include <array>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// A candidate intrinsic reaches the bridge as the probe the projector emitted
// for it:
//
//   (([](auto&&...) {})(operands), (void)[&](auto&&... cppl_lookup) {
//       (void)NAME(static_cast<decltype(cppl_lookup)&&>(cppl_lookup)...);
//   })
//
// The first call has Clang resolve each operand. The lambda is never called;
// the call of NAME inside it is Clang's unqualified lookup of the name where
// the clause stands, made as ordinary C++ would make it, whose result is
// decided here (SPEC.md MEM-026). Its arguments are dependent, so lookup of the
// name is kept for instantiation, and argument-dependent lookup is not made at
// all; what it could find is decided here as well, conservatively.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::strip_parens;
using bridge::take;

namespace {

using Kind = source::ProjectionKind;

std::size_t arity(Kind kind) {
    return kind == Kind::Disjoint ? 4 : (kind == Kind::Aliases || kind == Kind::Borrows) ? 2 : 1;
}

// The first descendant of `cursor` of kind `wanted`, searched breadth first
// through at most `depth` levels.
std::optional<CXCursor> descendant(CXCursor cursor, CXCursorKind wanted, unsigned depth) {
    std::vector<CXCursor> level{cursor};
    for (unsigned at = 0; at <= depth && !level.empty(); ++at) {
        std::vector<CXCursor> next;
        for (const CXCursor& candidate : level) {
            if (clang_getCursorKind(candidate) == wanted) {
                return candidate;
            }
            for (const CXCursor& child : children_of(candidate)) {
                next.push_back(child);
            }
        }
        level = std::move(next);
    }
    return std::nullopt;
}

// What ordinary lookup of the name found where the clause stands: nothing,
// exactly when Clang kept an unresolved lookup of no declaration. Anything
// else, a function, a member, an object or a type, or a form not recognized
// here, is an ordinary interpretation, so a mistaken reading refuses rather
// than admits.
bool lookup_found(CXCursor lookup) {
    const CXCursor callee = strip_parens(lookup);
    if (clang_getCursorKind(callee) != CXCursor_DeclRefExpr) {
        return true;
    }
    const CXCursor referenced = clang_getCursorReferenced(callee);
    return clang_getCursorKind(referenced) != CXCursor_OverloadedDeclRef ||
           clang_getNumOverloadedDecls(referenced) != 0;
}

// Whether argument-dependent lookup for an operand of `type` could look
// anywhere: a type built only from fundamental types has no associated
// namespace or class (C++ [basic.lookup.argdep]).
bool associates(CXType type) {
    for (;;) {
        const CXType canonical = clang_getCanonicalType(type);
        if (canonical.kind == CXType_Pointer || canonical.kind == CXType_LValueReference ||
            canonical.kind == CXType_RValueReference) {
            type = clang_getPointeeType(canonical);
            continue;
        }
        if (canonical.kind == CXType_ConstantArray || canonical.kind == CXType_IncompleteArray) {
            type = clang_getArrayElementType(canonical);
            continue;
        }
        return canonical.kind < CXType_FirstBuiltin || canonical.kind > CXType_LastBuiltin;
    }
}

struct NamedFunction {
    std::string name;
    bool found = false;
};

CXChildVisitResult visit_declarations(CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
    auto& search = *static_cast<NamedFunction*>(data);
    switch (clang_getCursorKind(cursor)) {
        case CXCursor_FunctionDecl:
        case CXCursor_FunctionTemplate:
        case CXCursor_UsingDeclaration:
            if (take(clang_getCursorSpelling(cursor)) == search.name) {
                search.found = true;
                return CXChildVisit_Break;
            }
            return CXChildVisit_Continue;
        case CXCursor_Namespace:
        case CXCursor_LinkageSpec:
        case CXCursor_UnexposedDecl:
        case CXCursor_ClassDecl:
        case CXCursor_StructDecl:
        case CXCursor_UnionDecl:
        case CXCursor_ClassTemplate:
        case CXCursor_ClassTemplatePartialSpecialization:
        case CXCursor_FriendDecl:
            return CXChildVisit_Recurse;
        default:
            return CXChildVisit_Continue;
    }
}

// Whether the unit declares a function, a function template or a
// using-declaration of `name` in a namespace or as a friend, anywhere:
// everything argument-dependent lookup could find, and more.
bool declares_function(CXCursor within, const std::string& name) {
    NamedFunction search{name};
    clang_visitChildren(clang_getTranslationUnitCursor(clang_Cursor_getTranslationUnit(within)), visit_declarations,
                        &search);
    return search.found;
}

std::string ordinal(std::size_t index) {
    static constexpr std::array<std::string_view, 4> kOrdinals = {"first", "second", "third", "fourth"};
    return std::string(kOrdinals.at(index));
}

// The parameter of this clause an operand names, past parentheses and
// implicit conversions, if it names one.
std::optional<CXCursor> named_parameter(CXCursor operand, const Signature& signature) {
    const CXCursor named = strip_parens(operand);
    if (clang_getCursorKind(named) != CXCursor_DeclRefExpr) {
        return std::nullopt;
    }
    const CXCursor declaration = clang_getCursorReferenced(named);
    const auto at = std::ranges::find_if(
        signature.parameters, [&](CXCursor candidate) { return clang_equalCursors(candidate, declaration) != 0; });
    if (at == signature.parameters.end()) {
        return std::nullopt;
    }
    return declaration;
}

CXTypeKind canonical_kind(CXCursor declaration) {
    return clang_getCanonicalType(clang_getCursorType(declaration)).kind;
}

// `result`, as a postcondition's probe binds it: its last parameter.
bool names_result(CXCursor declaration, const Signature& signature) {
    return !signature.parameters.empty() && clang_equalCursors(signature.parameters.back(), declaration) != 0 &&
           take(clang_getCursorSpelling(declaration)) == "result";
}

// Why the operands make the intrinsic interpretation invalid (SPEC.md
// MEM-027), or nothing where they are what it takes.
std::optional<std::string> invalid_operand(Kind kind, const std::vector<CXCursor>& operands,
                                           const Signature& signature) {
    for (std::size_t index = 0; index < operands.size(); ++index) {
        const bool extent = kind == Kind::Disjoint && (index == 1 || index == 3);
        if (extent) {
            const CXTypeKind type = clang_getCanonicalType(clang_getCursorType(operands[index])).kind;
            if (type < CXType_Char_U || type > CXType_Int128) {
                return "its " + ordinal(index) + " operand is not an integral element count";
            }
            continue;
        }
        const std::optional<CXCursor> parameter = named_parameter(operands[index], signature);
        if (kind == Kind::Borrows && index == 0) {
            if (!parameter || !names_result(*parameter, signature) || canonical_kind(*parameter) != CXType_Pointer) {
                return std::string("'borrows' names first 'result', the pointer the function returns");
            }
            continue;
        }
        if (kind == Kind::Borrows) {
            const CXTypeKind type = parameter ? canonical_kind(*parameter) : CXType_Invalid;
            if (!parameter || names_result(*parameter, signature) ||
                (type != CXType_Pointer && type != CXType_LValueReference && type != CXType_RValueReference)) {
                return std::string("its source is not a pointer or reference parameter of the function");
            }
            continue;
        }
        if (!parameter || canonical_kind(*parameter) != CXType_Pointer) {
            return "its " + ordinal(index) +
                   " operand is neither a pointer parameter of the function nor 'result' of one returning a pointer";
        }
    }
    return std::nullopt;
}

} // namespace

bool is_intrinsic(source::ProjectionKind kind) {
    return kind == Kind::Owns || kind == Kind::Alive || kind == Kind::Aliases || kind == Kind::Disjoint ||
           kind == Kind::Borrows;
}

std::string intrinsic_name(source::ProjectionKind kind) {
    return kind == Kind::Owns       ? "owns"
           : kind == Kind::Alive    ? "alive"
           : kind == Kind::Aliases  ? "aliases"
           : kind == Kind::Disjoint ? "disjoint"
                                    : "borrows";
}

std::string intrinsic_refusal(CXCursor cursor, source::ProjectionKind kind, const Signature& signature) {
    const std::string name = intrinsic_name(kind);
    const CXCursor probe = strip_parens(cursor);
    const std::vector<CXCursor> halves = children_of(probe);
    if (clang_getCursorKind(probe) != CXCursor_BinaryOperator || halves.size() != 2) {
        return "malformed resource intrinsic probe";
    }
    const CXCursor call = strip_parens(halves[0]);
    const std::optional<CXCursor> lambda = descendant(halves[1], CXCursor_LambdaExpr, 2);
    const std::optional<CXCursor> body =
        lambda ? descendant(*lambda, CXCursor_CompoundStmt, 1) : std::optional<CXCursor>{};
    const std::optional<CXCursor> lookup = body ? descendant(*body, CXCursor_CallExpr, 2) : std::optional<CXCursor>{};
    const std::vector<CXCursor> looked = lookup ? children_of(*lookup) : std::vector<CXCursor>{};
    // The first argument of the operands' call is the closure object.
    const int arguments = clang_Cursor_getNumArguments(call);
    if (clang_getCursorKind(call) != CXCursor_CallExpr || looked.empty() || arguments < 1 ||
        static_cast<std::size_t>(arguments) != arity(kind) + 1) {
        return "malformed resource intrinsic probe";
    }
    std::vector<CXCursor> operands;
    bool adl = false;
    for (int index = 1; index < arguments; ++index) {
        operands.push_back(clang_Cursor_getArgument(call, static_cast<unsigned>(index)));
        adl = adl || associates(clang_getCursorType(operands.back()));
    }
    // Argument-dependent lookup is not made, so it is assumed to find whatever
    // the unit declares under the name, wherever.
    const bool ordinary = lookup_found(looked.front()) || (adl && declares_function(probe, name));
    const std::string keep = "to keep the ordinary call, qualify it, as '::" + name + "(...)' or 'ns::" + name +
                             "(...)', or call a member through 'this->'";
    if (const std::optional<std::string> invalid = invalid_operand(kind, operands, signature)) {
        if (ordinary) {
            return "'" + name + "' here is not the resource intrinsic, since " + *invalid +
                   " (SPEC.md MEM-027), and an ordinary call in a contract under the memory safety profile is not "
                   "checked yet (SPEC.md MEM-026); " +
                   keep;
        }
        return "'" + name + "' here is neither the resource intrinsic, since " + *invalid +
               " (SPEC.md MEM-027), nor an ordinary call, since ordinary lookup finds no declaration of it (SPEC.md "
               "MEM-026)";
    }
    if (ordinary) {
        return "'" + name + "' here is ambiguous: it is the resource intrinsic, and " +
               (lookup_found(looked.front())
                    ? std::string("ordinary lookup finds a declaration of it where the clause stands")
                    : std::string("argument-dependent lookup may find a declaration of it by an operand's type, "
                                  "which is not decided yet")) +
               " (SPEC.md MEM-026); " + keep + "; to state the intrinsic, rename the declaration";
    }
    return "'" + name +
           "' is a resource specification intrinsic of the memory safety profile (SPEC.md MEM-024); no contract "
           "stating one is checked yet, since no resource certificate is produced for the resource checker to "
           "check it by (RFC 0031 MSP-055)";
}

} // namespace cppl::clangbridge::detail
