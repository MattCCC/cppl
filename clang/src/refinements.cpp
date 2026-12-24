#include "refinements.hpp"

#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/refinement_index.hpp"
#include "domains.hpp"
#include "places.hpp"
#include "refinement_indices.hpp"
#include "refinement_scope.hpp"
#include "symbols.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <iterator>
#include <limits>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// The refinements a declaration's written type names, recovered through the
// aliases Clang canonicalizes away (SPEC.md 17, 18), and the element type a
// modeled sequence is written with.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;
using bridge::written_children_of;

namespace {

using IndexBindings = refinement_indices::Bindings;

// Clang may fold a call that violates a C++L precondition. Consult it
// directly only when the expression cannot reach such a call. Otherwise
// let the bounded interpreter check the path actually evaluated, including
// calls under substitution and inside constexpr wrappers (PURE-008).
struct IndexValues {
    const RefinementScope& scope;
    bool guarded = false;

    bool may_apply_guard(CXCursor cursor, refinement_indices::Budget& budget, unsigned depth) const {
        if (!budget.take(depth))
            return true;
        const auto kind = clang_getCursorKind(cursor);
        if (kind == CXCursor_UnaryExpr || kind == CXCursor_SizeOfPackExpr)
            return false;
        if (kind == CXCursor_CallExpr) {
            const auto callee = clang_getCursorReferenced(cursor);
            const auto definition = clang_getCursorDefinition(callee);
            const auto primary = clang_getSpecializedCursorTemplate(callee);
            // A pointer's initializer is not its target's body. Only
            // inspect an actual definition, including a concrete template
            // specialization whose body Clang made available.
            if (scope.guarded.contains(symbol_of(callee)) || clang_Cursor_isNull(definition) ||
                (!clang_Cursor_isNull(primary) && scope.guarded.contains(symbol_of(primary))) ||
                !refinement_indices::constant_body(definition) || may_apply_guard(definition, budget, depth + 1))
                return true;
        }
        // Whatever a type in the expression mentions decides its value too.
        return std::ranges::any_of(written_children_of(cursor),
                                   [&](CXCursor child) { return may_apply_guard(child, budget, depth + 1); });
    }

    bool needs_check(CXCursor cursor) const {
        refinement_indices::Budget budget;
        return !scope.guarded.empty() && may_apply_guard(cursor, budget, 0);
    }

    std::optional<source::RefinementIndex> read(CXCursor cursor, const IndexBindings& bindings) {
        const auto resolved = bindings.empty() ? refinement_indices::constant(cursor) : std::nullopt;
        if (resolved && !needs_check(cursor))
            return resolved;
        refinement_indices::Budget budget{.scope = &scope};
        const auto value = refinement_indices::evaluate(cursor, bindings, budget);
        guarded |= budget.guarded_call || (resolved && !value);
        if (resolved && value != resolved)
            return std::nullopt;
        return value;
    }
};

CXCursor owning_alias_template(CXCursor alias) {
    const auto identity = clang_getCanonicalCursor(alias);
    const auto owns = [&](CXCursor candidate) {
        if (clang_getCursorKind(candidate) != CXCursor_TypeAliasTemplateDecl)
            return false;
        return std::ranges::any_of(children_of(candidate), [&](CXCursor child) {
            return clang_getCursorKind(child) == CXCursor_TypeAliasDecl &&
                   clang_equalCursors(clang_getCanonicalCursor(child), identity) != 0;
        });
    };
    CXCursor found = clang_getNullCursor();
    const CXCursor parents[] = {clang_getCursorLexicalParent(alias), clang_getCursorSemanticParent(alias)};
    for (const auto parent : parents) {
        if (clang_Cursor_isNull(parent))
            continue;
        if (owns(parent))
            return parent;
        for (const auto candidate : children_of(parent)) {
            if (!owns(candidate))
                continue;
            if (!clang_Cursor_isNull(found) && !clang_equalCursors(found, candidate))
                return clang_getNullCursor();
            found = candidate;
        }
        if (clang_equalCursors(parents[0], parents[1]))
            break;
    }
    return found;
}

IndexBindings index_bindings(CXCursor alias_template, const std::vector<source::RefinementIndex>& arguments) {
    IndexBindings bindings;
    if (clang_getCursorKind(alias_template) != CXCursor_TypeAliasTemplateDecl)
        return bindings;
    for (const auto child : children_of(alias_template)) {
        const auto kind = clang_getCursorKind(child);
        if (kind == CXCursor_TemplateTypeParameter || kind == CXCursor_TemplateTemplateParameter)
            return {}; // no inferred position in a mixed type/value list
        if (kind != CXCursor_NonTypeTemplateParameter)
            continue;
        if (bindings.size() >= arguments.size())
            return {};
        const auto parameter = refinement_indices::type(child);
        if (!parameter || !refinement_indices::fits(*parameter, refinement_indices::exact(arguments[bindings.size()])))
            return {};
        bindings.emplace_back(clang_getCanonicalCursor(child), arguments[bindings.size()]);
    }
    if (bindings.size() != arguments.size())
        return {};
    return bindings;
}

struct IndexTokens {
    struct Token {
        unsigned begin;
        unsigned end;
        std::string spelling;
    };
    CXFile file = nullptr;
    std::vector<Token> tokens;
};

std::optional<IndexTokens> index_tokens(CXCursor owner) {
    const auto unit = clang_Cursor_getTranslationUnit(owner);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(owner), &tokens, &count);
    struct Cleanup {
        CXTranslationUnit unit;
        CXToken* tokens;
        unsigned count;
        ~Cleanup() {
            clang_disposeTokens(unit, tokens, count);
        }
    } cleanup{unit, tokens, count};
    if (count == 0 || count > 16384)
        return std::nullopt;
    IndexTokens result;
    clang_getFileLocation(clang_getCursorLocation(owner), &result.file, nullptr, nullptr, nullptr);
    if (result.file == nullptr)
        return std::nullopt;
    for (unsigned i = 0; i < count; ++i) {
        CXFile first = nullptr, last = nullptr;
        unsigned begin = 0, end = 0;
        const auto extent = clang_getTokenExtent(unit, tokens[i]);
        clang_getFileLocation(clang_getRangeStart(extent), &first, nullptr, nullptr, &begin);
        clang_getFileLocation(clang_getRangeEnd(extent), &last, nullptr, nullptr, &end);
        if (!first || !last || !clang_File_isEqual(first, result.file) || !clang_File_isEqual(last, result.file) ||
            end <= begin || (!result.tokens.empty() && result.tokens.back().end > begin))
            return std::nullopt;
        result.tokens.push_back({begin, end, take(clang_getTokenSpelling(unit, tokens[i]))});
    }
    return result;
}

std::optional<std::pair<unsigned, unsigned>> index_extent(CXCursor cursor, CXFile file) {
    CXFile first = nullptr, last = nullptr;
    unsigned begin = 0, end = 0;
    const auto range = clang_getCursorExtent(cursor);
    clang_getFileLocation(clang_getRangeStart(range), &first, nullptr, nullptr, &begin);
    clang_getFileLocation(clang_getRangeEnd(range), &last, nullptr, nullptr, &end);
    if (!first || !last || !file || !clang_File_isEqual(first, file) || !clang_File_isEqual(last, file) || end <= begin)
        return std::nullopt;
    return std::pair{begin, end};
}

// A default belongs to the target declaration, not to the source site using
// it. Read its one expression after '=' and bind earlier parameters by their
// canonical declarations. A missing cursor is a refusal, never an index of 0.
std::optional<source::RefinementIndex> default_index(CXCursor parameter, const IndexBindings& bindings,
                                                     IndexValues& values) {
    const auto tokens = index_tokens(parameter);
    if (!tokens)
        return std::nullopt;
    const auto equals = std::ranges::find(tokens->tokens, std::string("="), &IndexTokens::Token::spelling);
    if (equals == tokens->tokens.end() || equals + 1 == tokens->tokens.end())
        return std::nullopt;
    std::optional<CXCursor> expression;
    for (const auto child : children_of(parameter)) {
        if (!clang_isExpression(clang_getCursorKind(child)))
            continue;
        const auto range = index_extent(child, tokens->file);
        if (!range || range->first != (equals + 1)->begin || range->second != tokens->tokens.back().end)
            continue;
        if (expression)
            return std::nullopt;
        expression = child;
    }
    return expression ? values.read(*expression, bindings) : std::nullopt;
}

struct ExactIndexApplication {
    bool resolved_reference = false;
    std::optional<std::vector<source::RefinementIndex>> arguments;
};

// REFINE-015. For an alias template whose carrier is a record or enum,
// clang_getTypeDeclaration may return the carrier's declaration, even
// though the written type still has the alias's template arguments.
// Recover the actual TemplateRef from the type's owner. Spelling only
// filters out references to other templates (including nested arguments).
// Identity, the argument list and the alias chain are checked as usual.
std::optional<CXCursor> written_family(CXCursor owner, CXType written, CXCursor declaration,
                                       std::optional<CXCursor> occurrence) {
    if (written.kind != CXType_Unexposed || clang_Type_getNumTemplateArguments(written) < 0 ||
        !clang_isDeclaration(clang_getCursorKind(declaration)) ||
        clang_getCursorKind(declaration) == CXCursor_TypeAliasTemplateDecl)
        return declaration;
    const auto spelling = take(clang_getTypeSpelling(written));
    std::string_view head(spelling);
    const auto open = head.find('<');
    if (open == std::string_view::npos)
        return declaration;
    head = head.substr(0, open);
    const auto last = head.find_last_of(" :");
    if (last != std::string_view::npos)
        head.remove_prefix(last + 1);
    std::optional<CXCursor> selected;
    if (!clang_Cursor_isNull(owner)) {
        for (const auto child : written_children_of(owner)) {
            if (clang_getCursorKind(child) != CXCursor_TemplateRef || take(clang_getCursorSpelling(child)) != head)
                continue;
            const auto target = clang_getCursorReferenced(child);
            // Distinct namespaces may use the same short name for two
            // families in one map. Only this argument's alias can match.
            if (occurrence && clang_getCursorKind(target) == CXCursor_TypeAliasTemplateDecl &&
                !clang_equalLocations(clang_getCursorLocation(child), clang_getCursorLocation(*occurrence)))
                continue;
            if (clang_Cursor_isNull(target) || (selected && !clang_equalCursors(*selected, target)))
                return std::nullopt;
            selected = target;
        }
    }
    if (selected && clang_getCursorKind(*selected) == CXCursor_TypeAliasTemplateDecl)
        return selected;
    // A real class specialization names its own template. Never silently
    // use a different underlying record if the alias reference is missing.
    if (head != take(clang_getCursorSpelling(declaration)) ||
        clang_Type_getNumTemplateArguments(clang_getCanonicalType(written)) < 0)
        return std::nullopt;
    return declaration;
}

ExactIndexApplication exact_index_application(CXCursor owner, CXCursor alias_template, const IndexBindings& outer,
                                              std::optional<CXCursor> occurrence, IndexValues& values) {
    if (clang_getCursorKind(alias_template) != CXCursor_TypeAliasTemplateDecl)
        return {};
    const auto identity = clang_getCanonicalCursor(alias_template);
    std::optional<CXCursor> reference;
    // The indices stand in the type `owner` writes, so they are none of its
    // operands (SPEC.md EXPR-031).
    const auto children = written_children_of(owner);
    for (const auto child : children) {
        if (clang_getCursorKind(child) != CXCursor_TemplateRef)
            continue;
        const auto named = clang_getCanonicalCursor(clang_getCursorReferenced(child));
        if (!clang_equalCursors(named, identity))
            continue;
        if (occurrence && !clang_equalLocations(clang_getCursorLocation(child), clang_getCursorLocation(*occurrence)))
            continue;
        if (reference)
            return {true, std::nullopt}; // indistinguishable applications, not a guessed position
        reference = child;
    }
    if (!reference)
        return {};
    const auto tokens = index_tokens(owner);
    if (!tokens)
        return {true, std::nullopt};
    CXFile file = nullptr;
    unsigned offset = 0;
    clang_getFileLocation(clang_getCursorLocation(*reference), &file, nullptr, nullptr, &offset);
    if (!file || !clang_File_isEqual(file, tokens->file))
        return {true, std::nullopt};
    const auto& written = tokens->tokens;
    const auto named = std::ranges::find(written, offset, &IndexTokens::Token::begin);
    if (named == written.end() || named + 1 == written.end() || (named + 1)->spelling != "<")
        return {true, std::nullopt};
    std::vector<CXCursor> parameters;
    for (const auto child : children_of(alias_template)) {
        const auto kind = clang_getCursorKind(child);
        if (kind == CXCursor_TemplateTypeParameter || kind == CXCursor_TemplateTemplateParameter)
            return {}; // existing mixed template path remains conservative
        if (kind == CXCursor_NonTypeTemplateParameter)
            parameters.push_back(child);
    }
    if (parameters.empty() || parameters.size() > 64)
        return {true, std::nullopt};
    auto token = named + 2;
    const auto closing = [](const auto& t) {
        return t.spelling == ">" || t.spelling == ">>";
    };
    std::vector<source::RefinementIndex> arguments;
    while (token != written.end() && !closing(*token)) {
        if (arguments.size() >= parameters.size())
            return {true, std::nullopt};
        std::optional<CXCursor> expression;
        unsigned end = 0;
        for (const auto child : children) {
            if (!clang_isExpression(clang_getCursorKind(child)))
                continue;
            const auto range = index_extent(child, tokens->file);
            if (!range || range->first != token->begin)
                continue;
            if (expression)
                return {true, std::nullopt};
            expression = child;
            end = range->second;
        }
        if (!expression)
            return {true, std::nullopt};
        const auto value = values.read(*expression, outer);
        const auto type = refinement_indices::type(parameters[arguments.size()]);
        if (!value || !type || !refinement_indices::fits(*type, refinement_indices::exact(*value)))
            return {true, std::nullopt};
        arguments.push_back(*value);
        // Consume the exact resolved expression extent, including nested
        // template arguments, casts, relational/shift operators and commas.
        // Only a separator outside that expression may end the argument.
        while (token != written.end() && token->begin < end)
            ++token;
        if (token == written.end() || token == written.begin() || (token - 1)->end != end)
            return {true, std::nullopt};
        if (closing(*token))
            break;
        if (token->spelling != ",")
            return {true, std::nullopt};
        ++token;
        if (token == written.end() || closing(*token))
            return {true, std::nullopt};
    }
    if (token == written.end() || !closing(*token))
        return {true, std::nullopt};
    // The complete explicit list has been accounted for. Only now may an
    // omitted trailing argument use a declared default.
    IndexBindings local;
    for (std::size_t i = 0; i < parameters.size(); ++i) {
        if (i == arguments.size()) {
            auto value = default_index(parameters[i], local, values);
            const auto type = refinement_indices::type(parameters[i]);
            if (!value || !type || !refinement_indices::fits(*type, refinement_indices::exact(*value)))
                return {true, std::nullopt};
            arguments.push_back(*value);
        }
        local.emplace_back(clang_getCanonicalCursor(parameters[i]), arguments[i]);
    }
    return {true, std::move(arguments)};
}

std::vector<source::RefinementIndex> refinement_arguments(CXCursor declared, IndexValues& values,
                                                          const IndexBindings& bindings = {}) {
    std::vector<source::RefinementIndex> arguments;
    const CXCursor initializer = clang_Cursor_getVarDeclInitializer(declared);
    // In a member, variable or parameter, index arguments are written in the
    // type, before the declared name; a member's default initializer, like a
    // variable's or a parameter's default, comes after it. (An alias declares
    // its name before its type.)
    unsigned name_offset = 0;
    const CXCursorKind declared_kind = clang_getCursorKind(declared);
    if (declared_kind == CXCursor_FieldDecl || declared_kind == CXCursor_VarDecl ||
        declared_kind == CXCursor_ParmDecl) {
        clang_getFileLocation(clang_getCursorLocation(declared), nullptr, nullptr, nullptr, &name_offset);
    }
    for (const CXCursor child : written_children_of(declared)) {
        if (!clang_Cursor_isNull(initializer) && clang_equalCursors(child, initializer))
            break;
        unsigned child_offset = 0;
        clang_getFileLocation(clang_getCursorLocation(child), nullptr, nullptr, nullptr, &child_offset);
        if (name_offset != 0 && child_offset > name_offset)
            break;
        const auto kind = clang_getCursorKind(child);
        if (kind == CXCursor_TemplateRef || kind == CXCursor_TypeRef || kind == CXCursor_NamespaceRef)
            continue;
        if (clang_isDeclaration(kind) || clang_isStatement(kind))
            break;
        if (auto forwarded = values.read(child, bindings)) {
            arguments.push_back(*forwarded);
            continue;
        }
        // The independent Clang fallback is only for a nondependent
        // application. Never bypass a failed binding-aware evaluation.
        if (!bindings.empty() || values.needs_check(child))
            break;
        if (CXEvalResult evaluated = clang_Cursor_Evaluate(child)) {
            const bool integral = clang_EvalResult_getKind(evaluated) == CXEval_Int;
            const auto size = clang_Type_getSizeOf(clang_getCanonicalType(clang_getCursorType(child)));
            // libclang's integer evaluation accessors are 64-bit. Never let
            // an unsupported wider argument be truncated into a valid index.
            if (integral && size > 0 && size <= 8) {
                const auto value =
                    clang_EvalResult_isUnsignedInt(evaluated) != 0
                        ? source::RefinementIndex::from_unsigned(clang_EvalResult_getAsUnsigned(evaluated))
                        : source::RefinementIndex{clang_EvalResult_getAsLongLong(evaluated)};
                clang_EvalResult_dispose(evaluated);
                arguments.push_back(value);
                continue;
            }
            clang_EvalResult_dispose(evaluated);
        }
        break;
    }
    return arguments;
}

// Whether `written` has the name of its canonical type, as a substituted
// template parameter does, and so names no refinement. A using-declaration may
// name a refinement that is called what its base type is called, so the names
// are compared in full.
bool spelled_canonically(CXType written) {
    const CXType canonical = clang_getCanonicalType(written);
    if (take(clang_getTypeSpelling(written)) != take(clang_getTypeSpelling(canonical)))
        return false;
    const CXCursor declaration = clang_getTypeDeclaration(canonical);
    if (clang_getCursorKind(declaration) == CXCursor_NoDeclFound)
        return true;
    CXPrintingPolicy policy = clang_getCursorPrintingPolicy(declaration);
    const bool same = take(clang_getFullyQualifiedName(written, policy, 1)) ==
                      take(clang_getFullyQualifiedName(canonical, policy, 1));
    clang_PrintingPolicy_dispose(policy);
    return same;
}

} // namespace

// Why a type is refused whose spelling leads to no declaration, as that of
// `decltype(...)` or of the member an alias template like `std::type_identity_t`
// reaches: it may stand for a refinement, and reading it as its base type would
// drop the predicate that names (SPEC.md STDMODEL-020, FORALL-001).
std::string unfollowed_spelling(CXType written) {
    return "a type written as '" + take(clang_getTypeSpelling(written)) +
           "', which may name a refinement through a spelling this implementation does not follow; write the "
           "refinement or its base type directly";
}

// The refinements a declaration's written type names, outermost first (SPEC.md
// 17, 18).
//
// Clang canonicalizes `Percentage` to `int`, which is exactly right for the
// runtime program and loses the verification-level identity, so the alias
// declaration the type came through is what names it here. A refinement of a
// refinement contributes every predicate that applies to the value, because each
// alias is followed to the type it stands for.
//
// An indexed refinement was applied at values rather than at types, and those
// values are not reachable through the type. They stand as the declaration's own
// leading children, after the reference to the alias template, where Clang has
// already evaluated them.
std::expected<std::vector<Refinement>, RefinementFailure> refinements_of(CXCursor declared, CXType written,
                                                                         const RefinementScope& known,
                                                                         std::span<const CXCursor>* applications) {
    const auto fail = [](Category category, std::string message) {
        return std::unexpected(RefinementFailure{category, std::move(message)});
    };
    std::vector<Refinement> found;
    if (known.empty())
        return found;
    if (written.kind == CXType_Invalid)
        return fail(Category::Internal, "no type to read refinements of"); // libclang would dereference it
    // Never use an enclosing collection's other index expressions as
    // arguments of this component. Each requires its own resolved reference.
    IndexValues values{known};
    auto arguments = applications ? std::vector<source::RefinementIndex>{} : refinement_arguments(declared, values);
    CXCursor argument_owner = declared;
    IndexBindings outer_bindings;
    std::vector<CXCursor> visited;
    for (unsigned step = 0; step < kMaxExpressionDepth; ++step) {
        std::optional<CXCursor> occurrence;
        if (applications && step == 0 && !applications->empty())
            occurrence = applications->front();
        const auto resolved_declaration =
            written_family(argument_owner, written, clang_getTypeDeclaration(written), occurrence);
        if (!resolved_declaration)
            return fail(Category::UnsupportedSemantics,
                        "an indexed type application has no unique resolved declaration (SPEC.md REFINE-015, DEP-006)");
        CXCursor declaration = *resolved_declaration;
        CXCursor alias_template = clang_getNullCursor();
        if (clang_getCursorKind(declaration) == CXCursor_TypeAliasTemplateDecl) {
            alias_template = declaration;
            const auto children = children_of(declaration);
            const auto alias = std::ranges::find_if(
                children, [](CXCursor child) { return clang_getCursorKind(child) == CXCursor_TypeAliasDecl; });
            if (alias == children.end())
                return fail(Category::Elaboration, "refinement alias template has no resolved alias declaration");
            declaration = *alias;
        } else if (clang_getCursorKind(declaration) == CXCursor_TypeAliasDecl) {
            alias_template = owning_alias_template(declaration);
        }
        if (!clang_Cursor_isNull(alias_template)) {
            if (applications && step == 0) {
                if (!occurrence)
                    return fail(Category::UnsupportedSemantics,
                                "missing collection argument reference (SPEC.md CXXTYPE-015, REFINE-015)");
                *applications = applications->subspan(1);
            }
            auto exact = exact_index_application(argument_owner, alias_template, outer_bindings, occurrence, values);
            if (values.guarded)
                return fail(Category::UnsupportedSemantics,
                            "a constant refinement index cannot discharge a call precondition "
                            "(SPEC.md PURE-008, DEP-009)");
            if (occurrence && !exact.resolved_reference)
                return fail(Category::UnsupportedSemantics,
                            "collection argument does not resolve to its alias (SPEC.md CXXTYPE-015, REFINE-015)");
            if (exact.resolved_reference) {
                if (!exact.arguments)
                    return fail(Category::Elaboration,
                                "an indexed type application has incomplete or ambiguous argument metadata "
                                "(SPEC.md REFINE-015, DEP-002)");
                arguments = std::move(*exact.arguments);
            }
        }
        const CXCursorKind kind = clang_getCursorKind(declaration);
        if (kind != CXCursor_TypeAliasDecl && kind != CXCursor_TypedefDecl && kind != CXCursor_TypeAliasTemplateDecl) {
            // A substituted template parameter leads to no declaration either,
            // and is followed as the canonical type it spells.
            const bool unnamed = clang_Cursor_isNull(declaration) != 0 || kind == CXCursor_NoDeclFound ||
                                 kind == CXCursor_TemplateTypeParameter;
            // `@N` and `@Z` are reached by a using-declaration, which libclang
            // does not follow either; no program can give another type that name.
            const std::string named = take(clang_getTypeSpelling(clang_getUnqualifiedType(written)));
            const bool domain =
                mathematical_domain(clang_getCanonicalType(written)).has_value() && (named == "$N" || named == "$Z");
            if (written.kind == CXType_Unexposed && unnamed && !domain && !spelled_canonically(written))
                return fail(Category::UnsupportedSemantics, unfollowed_spelling(written));
            return found;
        }
        if (std::ranges::any_of(visited, [&](CXCursor previous) { return clang_equalCursors(previous, declaration); }))
            return fail(Category::Internal, "cyclic refinement alias metadata"); // Clang accepts no alias cycle
        visited.push_back(declaration);
        // The projector records the generated alias's physical identity. Source
        // spelling and presumed #line locations cannot identify a refinement.
        const auto entry = std::ranges::find(known, physical_offset(declaration), &Selection::Refinement::alias_offset);
        if (entry != known.end()) {
            if (entry->index_count != 0) {
                // The projected parameter text can contain commas within a
                // C++ type-id. Only Clang's resolved parameter declarations
                // establish the actual number and types of stable indices.
                if (clang_Cursor_isNull(alias_template))
                    return fail(Category::Elaboration, "refinement '" + entry->name + "' lost its template identity");
                std::size_t arity = 0;
                for (const auto parameter : children_of(alias_template)) {
                    const auto parameter_kind = clang_getCursorKind(parameter);
                    if (parameter_kind == CXCursor_TemplateTypeParameter ||
                        parameter_kind == CXCursor_TemplateTemplateParameter)
                        return fail(Category::UnsupportedSemantics, "a refinement index must be a value parameter");
                    if (parameter_kind == CXCursor_NonTypeTemplateParameter)
                        ++arity;
                }
                const auto resolved = index_bindings(alias_template, arguments);
                if (arity == 0 || arguments.size() != arity || resolved.size() != arity)
                    return fail(Category::Elaboration, "refinement '" + entry->name +
                                                           "' has unresolved or ill-typed index arguments "
                                                           "(SPEC.md REFINE-015, DEP-002)");
            } else if (!arguments.empty() || !clang_Cursor_isNull(alias_template)) {
                return fail(Category::Elaboration,
                            "unindexed refinement '" + entry->name + "' has unexpected template arguments");
            }
            found.push_back(Refinement{entry->name, arguments, entry->probe});
        }
        const CXType underlying = clang_getTypedefDeclUnderlyingType(declaration);
        if (underlying.kind == CXType_Invalid) {
            if (kind == CXCursor_TypeAliasTemplateDecl)
                return fail(Category::Elaboration,
                            "dependent refinement alias substitution is not resolved by the Clang bridge");
            return found;
        }
        // A direct decltype of a built-in size or alignment query has
        // the compiler's unsigned size type, independent of the operand.
        // libc++ declares size_t this way. Do not follow a call, cast or
        // name returning the same native type through a refinement.
        if (underlying.kind == CXType_Unexposed && take(clang_getTypeSpelling(underlying)).starts_with("decltype(")) {
            const auto children = children_of(declaration);
            const auto canonical = clang_getCanonicalType(underlying);
            if (children.size() == 1 && clang_getCursorKind(children.front()) == CXCursor_UnaryExpr &&
                (canonical.kind == CXType_UInt || canonical.kind == CXType_ULong ||
                 canonical.kind == CXType_ULongLong) &&
                clang_equalTypes(canonical, clang_getCanonicalType(clang_getCursorType(children.front()))))
                return found;
        }
        written = underlying;
        // Read a fresh application of the inner alias. For a dependent alias
        // template, substitute only its actual bound parameter declarations;
        // names, spelling and argument position in another template are not
        // evidence of identity. Constant expressions still use Clang's evaluator.
        auto bindings = index_bindings(alias_template, arguments);
        arguments = refinement_arguments(declaration, values, bindings);
        argument_owner = declaration;
        outer_bindings = std::move(bindings);
    }
    return fail(Category::UnsupportedSemantics, "refinement alias chain exceeds the analysis limit");
}

// Stop at the array, before resolving aliases of its element. Those aliases
// carry the predicates a write or an argument crossing owes (REFINE-055).
CXType written_array_element(CXType written) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        if (written.kind == CXType_ConstantArray)
            return clang_getArrayElementType(written);
        if (written.kind == CXType_Elaborated) {
            written = clang_Type_getNamedType(written);
            continue;
        }
        const auto underlying = clang_getTypedefDeclUnderlyingType(clang_getTypeDeclaration(written));
        if (underlying.kind == CXType_Invalid)
            return clang_getArrayElementType(spelled_canonically(written) ? clang_getCanonicalType(written) : written);
        written = underlying;
    }
    return CXType{CXType_Invalid, {nullptr, nullptr}};
}

namespace {

// The argument the pattern of `alias_template` points to, `T*` or `const T*`,
// in its specialization `written`. That pattern names no type but the
// parameter, so only the argument may name a refinement.
CXType pointed_argument(CXType written, CXCursor alias_template, CXCursor alias) {
    const auto named = children_of(alias);
    const auto parts = children_of(alias_template);
    const auto parameter = std::ranges::find_if(parts, [&](CXCursor part) {
        return named.size() == 1 && clang_equalCursors(part, clang_getCursorReferenced(named.front())) != 0;
    });
    return parameter == parts.end() ? CXType{CXType_Invalid, {nullptr, nullptr}}
                                    : clang_Type_getTemplateArgumentAsType(
                                          written, static_cast<unsigned>(std::distance(parts.begin(), parameter)));
}

} // namespace

// What the pointer type `written` designates, as it is written where aliases
// and alias templates lead: that spelling carries the predicates a write
// through the pointer owes (SPEC.md 17.3). A type that is not a pointer, or
// one spelled so that a refinement could be missed, gives an invalid type.
CXType written_pointee(CXType written) {
    constexpr CXType kUnfollowed{CXType_Invalid, {nullptr, nullptr}};
    const CXType canonical = clang_getCanonicalType(written);
    if (canonical.kind != CXType_Pointer)
        return kUnfollowed;
    const CXType designated = clang_getPointeeType(canonical);
    CXType argument = kUnfollowed;
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        if (const CXType pointee = clang_getPointeeType(written); pointee.kind != CXType_Invalid) {
            if (clang_equalTypes(clang_getCanonicalType(pointee), designated) != 0)
                return pointee;
            // A pattern that depends on its parameter. What it adds to the
            // argument is `const` at most.
            const bool substituted = argument.kind != CXType_Invalid &&
                                     clang_isVolatileQualifiedType(designated) == 0 &&
                                     clang_equalTypes(clang_getUnqualifiedType(clang_getCanonicalType(argument)),
                                                      clang_getUnqualifiedType(designated)) != 0;
            return substituted ? argument : kUnfollowed;
        }
        CXCursor declaration = clang_getTypeDeclaration(written);
        argument = kUnfollowed;
        if (clang_getCursorKind(declaration) == CXCursor_TypeAliasTemplateDecl) {
            const auto parts = children_of(declaration);
            const auto alias = std::ranges::find(parts, CXCursor_TypeAliasDecl, clang_getCursorKind);
            if (alias == parts.end())
                return kUnfollowed;
            argument = pointed_argument(written, declaration, *alias);
            declaration = *alias;
        }
        const CXType underlying = clang_getTypedefDeclUnderlyingType(declaration);
        if (underlying.kind == CXType_Invalid)
            return spelled_canonically(written) ? designated : kUnfollowed;
        written = underlying;
    }
    return kUnfollowed;
}

// The element type of a modeled sequence as `written` spells it, with the
// refinements that spelling names (SPEC.md 17.6, RFC 0020 §6).
//
// Clang canonicalizes `std::vector<Positive>` to `std::vector<int>`, which is
// the runtime type and loses what verification needs, so the written type is
// followed through its aliases to the specialization as written, whose first
// argument keeps the alias a refinement is named by. A spelling this cannot
// follow is refused rather than read as an unrefined element.
// The first template argument of a specialization as `written` spells it, past
// references, elaboration and aliases, or an invalid type when the spelling
// cannot be followed.
CXType written_element_type(CXType written) {
    for (unsigned step = 0; step < kMaxExpressionDepth; ++step) {
        if (written.kind == CXType_LValueReference || written.kind == CXType_RValueReference) {
            written = clang_getPointeeType(written);
            continue;
        }
        if (clang_Type_getNumTemplateArguments(written) >= 1) {
            return clang_Type_getTemplateArgumentAsType(written, 0);
        }
        if (written.kind == CXType_Elaborated) {
            written = clang_Type_getNamedType(written);
            continue;
        }
        const CXType underlying = clang_getTypedefDeclUnderlyingType(clang_getTypeDeclaration(written));
        if (underlying.kind == CXType_Invalid) {
            break;
        }
        written = underlying;
    }
    return CXType{CXType_Invalid, {nullptr, nullptr}};
}

std::expected<Type, std::string> sequence_element(CXCursor declared, CXType written, const RefinementScope* known) {
    const CXType element = written_element_type(written);
    if (element.kind == CXType_Invalid) {
        return std::unexpected("its element type could not be read from how its type is written");
    }
    Type converted = convert_type(element);
    if (!scalar_type(converted)) {
        return std::unexpected("its element type '" + converted.spelling + "' is not modeled");
    }
    if (known != nullptr) {
        auto refinements = refinements_of(declared, element, *known);
        if (!refinements) {
            return std::unexpected("its element type has " + refinements.error().message);
        }
        converted.refinements = std::move(*refinements);
    }
    return converted;
}

// RUNTIMECHECK-018. A prefix is not authority to assume a predicate.
// Both the definition and the call must be the ones projection emitted.
// Compare the operand before Clang's implicit parameter conversion, so
// the corresponding fact describes the value the program actually wrote.
std::optional<std::string> validation_refusal(CXCursor call, CXCursor predicate, const RefinementScope& known) {
    const auto found = std::ranges::find(known, physical_offset(predicate), &Selection::Refinement::predicate_offset);
    if (found == known.end() || found->probe != take(clang_getCursorSpelling(predicate)) ||
        !std::ranges::binary_search(found->validation_calls, physical_offset(call)))
        return "a validation must call the declared predicate at a validate<R> site (SPEC.md RUNTIMECHECK-018)";
    if (clang_Cursor_getNumArguments(call) != 1 || clang_Cursor_getNumArguments(predicate) != 1)
        return "validate<" + found->name + "> takes one argument (SPEC.md RUNTIMECHECK-018)";
    const auto type = [](CXCursor value) {
        return clang_getUnqualifiedType(clang_getCanonicalType(clang_getCursorType(value)));
    };
    const auto operand = bridge::strip_parens(clang_Cursor_getArgument(call, 0));
    if (!clang_equalTypes(type(operand), type(clang_Cursor_getArgument(predicate, 0))))
        return "validate<" + found->name +
               "> requires an expression of the refinement's base type "
               "(SPEC.md RUNTIMECHECK-018)";
    return std::nullopt;
}

namespace {

// What `physical_offset` gives for the place `offset` of `file`, which is not
// the unit's own text: a value with the highest bit set, which no offset of
// that text has, and which two places of one file do not share.
std::size_t offset_elsewhere(CXFile file, unsigned offset) {
    std::uint64_t key = 0;
    CXFileUniqueID identity{};
    if (clang_getFileUniqueID(file, &identity) == 0) {
        for (const unsigned long long part : identity.data) {
            key = (key ^ part) * 0x100000001b3ULL;
        }
    }
    constexpr std::size_t elsewhere = ~(std::numeric_limits<std::size_t>::max() >> 1U);
    return elsewhere | (static_cast<std::size_t>(key * 0x9e3779b97f4a7c15ULL + offset) & ~elsewhere);
}

} // namespace

// The offsets of a selection are offsets of the unit's own text, and whatever
// is asked whether a declaration is one the frontend marked compares this with
// them. A declaration of another file, which a module the unit imports or a
// precompiled header keeps out of that text, stands at an offset of that file:
// it is none of the unit's, whatever the unit declares at the same number
// (SPEC.md REFINEOBL-001, TEMPLATE-001).
std::size_t physical_offset(CXCursor cursor) {
    const CXSourceLocation location = clang_getCursorLocation(cursor);
    CXFile file = nullptr;
    unsigned offset = 0;
    clang_getFileLocation(location, &file, nullptr, nullptr, &offset);
    if (file == nullptr || clang_Location_isFromMainFile(location) != 0) {
        return static_cast<std::size_t>(offset);
    }
    // A place a macro expands to is in no file as it stands; the place of the
    // file it was resolved to is.
    const CXSourceLocation resolved = clang_getLocationForOffset(clang_Cursor_getTranslationUnit(cursor), file, offset);
    if (clang_Location_isFromMainFile(resolved) != 0) {
        return static_cast<std::size_t>(offset);
    }
    return offset_elsewhere(file, offset);
}

} // namespace cppl::clangbridge::detail
