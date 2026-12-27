#include "refinements.hpp"

#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/refinement_index.hpp"
#include "domains.hpp"
#include "places.hpp"
#include "proof_instantiation_checker.hpp"
#include "refinement_indices.hpp"
#include "refinement_scope.hpp"
#include "symbols.hpp"
#include "types.hpp"
#include "written_types.hpp"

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

// The alias an alias template makes one of its specializations by, the null
// cursor where it states none.
CXCursor pattern_of(CXCursor alias_template) {
    const auto parts = children_of(alias_template);
    const auto alias = std::ranges::find(parts, CXCursor_TypeAliasDecl, clang_getCursorKind);
    return alias == parts.end() ? clang_getNullCursor() : *alias;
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
std::optional<CXCursor> default_expression(CXCursor parameter) {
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
    return expression;
}

// The arithmetic model also represents enumerations as integers. An
// enumeration can participate in argument-dependent lookup (ERASE-019).
bool builtin_index(CXCursor cursor) {
    return clang_getCanonicalType(clang_getCursorType(cursor)).kind != CXType_Enum &&
           refinement_indices::type(cursor).has_value();
}

// REFINE-067, ERASE-019. Check structure independently of evaluation.
// Every operand, even an unselected arm, must be built-in arithmetic
// over integral literals or earlier value parameters of this family.
bool neutral_expression(CXCursor cursor, std::span<const CXCursor> earlier, refinement_indices::Budget& budget,
                        unsigned depth) {
    if (!budget.take(depth) || !builtin_index(cursor))
        return false;
    const auto children = children_of(cursor);
    switch (clang_getCursorKind(cursor)) {
        case CXCursor_IntegerLiteral:
        case CXCursor_CharacterLiteral:
        case CXCursor_CXXBoolLiteralExpr:
            return children.empty();
        case CXCursor_DeclRefExpr: {
            const auto target = clang_getCanonicalCursor(clang_getCursorReferenced(cursor));
            return children.empty() && std::ranges::any_of(earlier, [&](CXCursor parameter) {
                       return clang_equalCursors(target, parameter) != 0;
                   });
        }
        case CXCursor_UnexposedExpr:
            if (!bridge::implicit_operand(cursor))
                return false;
            [[fallthrough]];
        case CXCursor_ParenExpr:
        case CXCursor_UnaryOperator:
        case CXCursor_CXXStaticCastExpr:
        case CXCursor_CStyleCastExpr:
        case CXCursor_CXXFunctionalCastExpr:
            if (children.size() != 1)
                return false;
            break;
        case CXCursor_BinaryOperator:
            if (children.size() != 2)
                return false;
            break;
        case CXCursor_ConditionalOperator:
            if (children.size() != 3)
                return false;
            break;
        default:
            return false;
    }
    return std::ranges::all_of(children,
                               [&](CXCursor child) { return neutral_expression(child, earlier, budget, depth + 1); });
}

struct ExactIndexApplication {
    bool resolved_reference = false;
    std::optional<std::vector<source::RefinementIndex>> arguments;
};

// Where the types and templates that `parts` of a declaration name stand in its
// text, in order. One that `::` follows, with its arguments, is a scope of the
// next.
std::vector<unsigned> named_types(const std::vector<CXCursor>& parts, const IndexTokens& written) {
    const auto& tokens = written.tokens;
    // Past the expression that begins at a token, whose `<` and `>` are its own.
    const auto past = [&](std::size_t at) {
        for (const auto part : parts) {
            const auto range =
                clang_isExpression(clang_getCursorKind(part)) ? index_extent(part, written.file) : std::nullopt;
            if (range && range->first == tokens[at].begin) {
                while (at < tokens.size() && tokens[at].begin < range->second)
                    ++at;
                return at;
            }
        }
        return at + 1;
    };
    std::vector<unsigned> names;
    unsigned scope = 0; // where the scope read last ends
    for (const auto part : parts) {
        const auto kind = clang_getCursorKind(part);
        unsigned offset = 0;
        clang_getFileLocation(clang_getCursorLocation(part), nullptr, nullptr, nullptr, &offset);
        if ((kind != CXCursor_TypeRef && kind != CXCursor_TemplateRef) || offset < scope)
            continue;
        auto next = static_cast<std::size_t>(
                        std::distance(tokens.begin(), std::ranges::find(tokens, offset, &IndexTokens::Token::begin))) +
                    1;
        int open = next < tokens.size() && tokens[next].spelling == "<" ? 1 : 0;
        for (next += static_cast<std::size_t>(open); open > 0 && next < tokens.size();) {
            const auto& token = tokens[next].spelling;
            open += token == "<" ? 1 : token == ">" ? -1 : token == ">>" ? -2 : 0;
            next = past(next);
        }
        if (next < tokens.size() && tokens[next].spelling == "::")
            scope = tokens[next].begin;
        else
            names.push_back(offset);
    }
    return names;
}

// The indices of the application of `alias_template` that `owner` writes: the one
// at `occurrence`, or the one that names the type read of it. Nothing is resolved
// where no such application stands there, or where the template takes a type.
ExactIndexApplication exact_index_application(CXCursor owner, CXCursor alias_template, const IndexBindings& outer,
                                              std::optional<CXCursor> occurrence, bool argument, IndexValues& values) {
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
    // libclang passes over an alias of a reference, and over one whose type
    // carries an attribute, to the type behind it. `owner` then names that alias
    // first, and the family of this type as an argument at most, with the
    // indices of another application (SPEC.md REFINE-015).
    if (!occurrence) {
        const auto names = named_types(children, *tokens);
        const bool written_there =
            argument ? names.size() == 2 && names.back() == offset : !names.empty() && names.front() == offset;
        if (!written_there)
            return {};
    }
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
    // REFINE-066. The complete explicit list has been accounted for. Only now may an
    // omitted trailing argument use a declared default.
    IndexBindings local;
    for (std::size_t i = 0; i < parameters.size(); ++i) {
        if (i == arguments.size()) {
            const auto expression = default_expression(parameters[i]);
            const auto value = expression ? values.read(*expression, local) : std::nullopt;
            const auto type = refinement_indices::type(parameters[i]);
            if (!value || !type || !refinement_indices::fits(*type, refinement_indices::exact(*value)))
                return {true, std::nullopt};
            arguments.push_back(*value);
        }
        local.emplace_back(clang_getCanonicalCursor(parameters[i]), arguments[i]);
    }
    return {true, std::move(arguments)};
}

bool is_reference(CXType type) {
    return type.kind == CXType_LValueReference || type.kind == CXType_RValueReference;
}

// Whether an alias template takes a type or a template, which no index is.
bool takes_types(CXCursor alias_template) {
    return std::ranges::any_of(children_of(alias_template), [](CXCursor parameter) {
        const auto kind = clang_getCursorKind(parameter);
        return kind == CXCursor_TemplateTypeParameter || kind == CXCursor_TemplateTemplateParameter;
    });
}

} // namespace

bool neutral_refinement_alias(CXCursor declaration, std::span<const Selection::Refinement> families) {
    const auto alias = pattern_of(declaration);
    if (clang_Cursor_isNull(alias))
        return false;
    const auto offset = bridge::main_file_offset(clang_getCursorLocation(alias));
    if (!offset)
        return false;
    const auto family = std::ranges::find(families, *offset, &Selection::Refinement::alias_offset);
    if (family == families.end() || family->index_count == 0 || family->index_count > 64 ||
        family->name != take(clang_getCursorSpelling(alias)) || instantiation::states_constraint(declaration))
        return false;
    std::vector<CXCursor> earlier;
    refinement_indices::Budget budget;
    bool has_default = false;
    for (const auto member : children_of(declaration)) {
        if (clang_equalCursors(member, alias)) {
            if (!instantiation::inert_member(member))
                return false;
            continue;
        }
        if (clang_getCursorKind(member) != CXCursor_NonTypeTemplateParameter || !builtin_index(member))
            return false;
        const auto expression = default_expression(member);
        for (const auto child : children_of(member)) {
            const auto kind = clang_getCursorKind(child);
            if (kind != CXCursor_TypeRef && kind != CXCursor_NamespaceRef &&
                (!expression || !clang_equalCursors(child, *expression)))
                return false;
        }
        if (expression) {
            if (!neutral_expression(*expression, earlier, budget, 0))
                return false;
            has_default = true;
        } else if (has_default)
            return false;
        earlier.push_back(clang_getCanonicalCursor(member));
    }
    return has_default && earlier.size() == family->index_count;
}

// Why a type is refused whose spelling leads to no declaration, as that of
// `decltype(...)` or of the member an alias template like `std::type_identity_t`
// reaches: it may stand for a refinement, and reading it as its base type would
// drop the predicate that names (SPEC.md STDMODEL-020, FORALL-001).
std::string unfollowed_spelling(CXType written) {
    return "a type written as '" + take(clang_getTypeSpelling(written)) +
           "', which may name a refinement through a spelling this implementation does not follow; write the "
           "refinement or its base type directly";
}

namespace {

// How a written type is read.
struct Reading {
    bool argument = false; // as an argument of the template that its owner's type is a specialization of
    bool computed = false; // where it is written, if `auto` or `decltype` computes it
    bool referred = false; // through a reference, as the type referred to
};

// The refinements a written type names, outermost first (SPEC.md 17, 18).
//
// Clang canonicalizes `Percentage` to `int`, which is exactly right for the
// runtime program and loses the verification-level identity, so the alias
// declaration the type came through is what names it here. A refinement of a
// refinement contributes every predicate that applies to the value, because each
// alias is followed to the type it stands for.
//
// An indexed refinement was applied at values rather than at types, and those
// values are not reachable through the type. They stand in what writes it, after
// the reference to the alias template. A type that is followed to another keeps
// the owner of that one with it, and the values its alias template was given:
// what no owner writes has no indices, and those of another application are never
// taken for them (SPEC.md REFINE-015).
std::expected<std::vector<Refinement>, RefinementFailure> named_refinements(
    WrittenType written, const RefinementScope& known, Reading reading,
    std::span<const CXCursor>* applications = nullptr) {
    const auto fail = [](Category category, std::string message) {
        return std::unexpected(RefinementFailure{category, std::move(message)});
    };
    std::vector<Refinement> found;
    if (known.empty())
        return found;
    if (written.type.kind == CXType_Invalid)
        return fail(Category::Internal, "no type to read refinements of"); // libclang would dereference it
    IndexValues values{known};
    IndexBindings outer_bindings;
    std::vector<CXCursor> visited;
    const auto follow = [&](const WrittenType& next, IndexBindings bindings = {}) {
        written = next;
        reading.argument = false;
        outer_bindings = std::move(bindings);
    };
    for (unsigned step = 0; step < kMaxExpressionDepth; ++step) {
        if (const auto origin = reading.computed ? computed_from(written.owner, written.type) : std::nullopt) {
            follow(*origin);
            continue;
        }
        const bool refers = reading.referred && is_reference(clang_getCanonicalType(written.type));
        if (refers && is_reference(written.type)) {
            written.type = clang_getPointeeType(written.type);
            continue;
        }
        std::optional<CXCursor> occurrence;
        if (applications && step == 0 && !applications->empty())
            occurrence = applications->front();
        const auto resolved_declaration =
            written_family(written.owner, written.type, clang_getTypeDeclaration(written.type), occurrence);
        if (!resolved_declaration)
            return fail(Category::UnsupportedSemantics,
                        "an indexed type application has no unique resolved declaration (SPEC.md REFINE-015, DEP-006)");
        CXCursor declaration = *resolved_declaration;
        CXCursor alias_template = clang_getNullCursor();
        if (clang_getCursorKind(declaration) == CXCursor_TypeAliasTemplateDecl) {
            alias_template = declaration;
            declaration = pattern_of(declaration);
            if (clang_Cursor_isNull(declaration))
                return fail(Category::Elaboration, "refinement alias template has no resolved alias declaration");
        } else if (clang_getCursorKind(declaration) == CXCursor_TypeAliasDecl) {
            alias_template = owning_alias_template(declaration);
        }
        const CXCursorKind kind = clang_getCursorKind(declaration);
        const bool named_by_alias =
            kind == CXCursor_TypeAliasDecl || kind == CXCursor_TypedefDecl || kind == CXCursor_TypeAliasTemplateDecl;
        if (refers && (!named_by_alias || takes_types(alias_template))) {
            // An argument or an expression says what is referred to. Its type is
            // known, and nothing that writes it.
            follow({clang_getNullCursor(), clang_getNonReferenceType(written.type)});
            continue;
        }
        std::vector<source::RefinementIndex> arguments;
        if (!clang_Cursor_isNull(alias_template)) {
            if (applications && step == 0) {
                if (!occurrence)
                    return fail(Category::UnsupportedSemantics,
                                "missing collection argument reference (SPEC.md CXXTYPE-015, REFINE-015)");
                *applications = applications->subspan(1);
            }
            auto exact = exact_index_application(written.owner, alias_template, outer_bindings, occurrence,
                                                 reading.argument, values);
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
                                "an application of '" + take(clang_getCursorSpelling(alias_template)) +
                                    "' has incomplete or ambiguous index arguments (SPEC.md REFINE-015, DEP-002)");
                arguments = std::move(*exact.arguments);
            }
        }
        if (!named_by_alias) {
            // A substituted template parameter leads to no declaration either,
            // and is followed as the canonical type it spells.
            const bool unnamed = clang_Cursor_isNull(declaration) != 0 || kind == CXCursor_NoDeclFound ||
                                 kind == CXCursor_TemplateTypeParameter;
            // `@N` and `@Z` are reached by a using-declaration, which libclang
            // does not follow either; no program can give another type that name.
            const std::string named = take(clang_getTypeSpelling(clang_getUnqualifiedType(written.type)));
            const bool domain = mathematical_domain(clang_getCanonicalType(written.type)).has_value() &&
                                (named == "$N" || named == "$Z");
            if (written.type.kind == CXType_Unexposed && unnamed && !domain && !spelled_canonically(written.type))
                return fail(Category::UnsupportedSemantics, unfollowed_spelling(written.type));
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
            } else if (!clang_Cursor_isNull(alias_template)) {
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
        // Read a fresh application of the inner alias. For a dependent alias
        // template, substitute only its actual bound parameter declarations;
        // names, spelling and argument position in another template are not
        // evidence of identity. Constant expressions still use Clang's evaluator.
        follow({declaration, underlying}, index_bindings(alias_template, arguments));
    }
    return fail(Category::UnsupportedSemantics, "refinement alias chain exceeds the analysis limit");
}

} // namespace

// The refinements `written`, the type `declared` writes, names. One that
// `decltype` computes is refused, and a reference has none of its own.
std::expected<std::vector<Refinement>, RefinementFailure> refinements_of(CXCursor declared, CXType written,
                                                                         const RefinementScope& known,
                                                                         std::span<const CXCursor>* applications) {
    return named_refinements({declared, written}, known, {}, applications);
}

// The refinements of the value `declaration` names: those of what it refers to,
// however the reference is spelled, where its type is one.
std::expected<std::vector<Refinement>, RefinementFailure> value_refinements(CXCursor declaration,
                                                                            const RefinementScope& known) {
    return named_refinements({declaration, clang_getCursorType(declaration)}, known, {.referred = true});
}

// The refinements of the whole object `declaration` declares, whose type is
// followed as that of the elements of a sequence is (written_element_type).
std::expected<std::vector<Refinement>, RefinementFailure> object_refinements(CXCursor declaration,
                                                                             const RefinementScope& known) {
    return named_refinements({declaration, clang_getCursorType(declaration)}, known,
                             {.computed = true, .referred = true});
}

// The refinements of the unit that a use of them does not lead to, each refused
// where it is declared: every use would be read at the base type alone, and its
// predicate owed by no write (SPEC.md REFINE-003, REFINE-010). libclang gives the
// type behind the attribute for each alias that leads to one, the refinement's
// own included. A reference is no value a predicate could restrict, and the type
// referred to is all that is left of one in a reference to it ([dcl.ref]).
std::vector<Diagnostic> hidden_refinement_refusals(CXTranslationUnit unit, const ParseRequest& request) {
    std::vector<Diagnostic> refusals;
    auto* const file = clang_getFile(unit, request.path.c_str());
    for (const Selection::Refinement& refinement : request.selection.refinements) {
        if (file == nullptr || !std::in_range<unsigned>(refinement.alias_offset))
            continue;
        CXCursor alias = clang_getCursor(
            unit, clang_getLocationForOffset(unit, file, static_cast<unsigned>(refinement.alias_offset)));
        if (clang_getCursorKind(alias) == CXCursor_TypeAliasTemplateDecl)
            alias = pattern_of(alias);
        if (clang_getCursorKind(alias) != CXCursor_TypeAliasDecl)
            continue;
        const CXType own = clang_getCursorType(alias);
        const bool hidden = clang_equalCursors(clang_getCanonicalCursor(clang_getTypeDeclaration(own)),
                                               clang_getCanonicalCursor(alias)) == 0;
        if (!hidden && !is_reference(clang_getCanonicalType(own)))
            continue;
        refusals.push_back(
            {Severity::Error, Category::UnsupportedSemantics,
             "refinement '" + refinement.name + "' has a base type " +
                 (hidden ? "that carries an attribute, which hides the refinement where a declaration names it; write "
                           "the base type without the attribute (SPEC.md REFINE-003)"
                         : "that is a reference, which has no value a predicate could restrict; refine the type "
                           "referred to (SPEC.md REFINE-001)"),
             bridge::presumed_location(clang_getCursorLocation(alias))});
    }
    return refusals;
}

// The element type of a modeled sequence as `written` spells it, with the
// refinements that spelling names (SPEC.md 17.6, RFC 0020 §6). A spelling that
// is not followed is refused where it could hide one.
std::expected<Type, std::string> sequence_element(CXCursor declared, CXType written, const RefinementScope* known) {
    WrittenType element = written_element_type(declared, written);
    if (element.type.kind == CXType_Invalid && (known == nullptr || known->empty())) {
        element.type = first_argument(written);
    }
    if (element.type.kind == CXType_Invalid) {
        return std::unexpected("its element type could not be read from how its type is written");
    }
    Type converted = convert_type(element.type);
    if (!scalar_type(converted)) {
        return std::unexpected("its element type '" + converted.spelling + "' is not modeled");
    }
    if (known != nullptr) {
        auto refinements = named_refinements(element, *known, {.argument = true});
        if (!refinements) {
            return std::unexpected("its element type has " + refinements.error().message);
        }
        converted.refinements = std::move(*refinements);
    }
    return converted;
}

// The refinements the element type of the `std::array` `written` names, each a
// reason to refuse it (SPEC.md STDMODEL-020). Nothing here leads from the type to
// an alias template, so a refinement given to one is taken for its element's.
std::expected<std::vector<Refinement>, RefinementFailure> array_element_refinements(CXType written,
                                                                                    const RefinementScope& known) {
    if (known.empty()) {
        return std::vector<Refinement>{};
    }
    std::vector<CXType> stated{written_element_type(clang_getNullCursor(), written).type};
    if (stated.front().kind == CXType_Invalid) {
        return std::unexpected(RefinementFailure{Category::UnsupportedSemantics, unfollowed_spelling(written)});
    }
    const CXType array = clang_getNonReferenceType(written);
    for (int at = 0; at < clang_Type_getNumTemplateArguments(array); ++at) {
        stated.push_back(clang_Type_getTemplateArgumentAsType(array, static_cast<unsigned>(at)));
    }
    for (const CXType type : stated) {
        // An argument that is a value, as the extent is, is no type.
        if (type.kind == CXType_Invalid) {
            continue;
        }
        if (auto refinements = refinements_of(clang_getNullCursor(), type, known);
            !refinements || !refinements->empty()) {
            return refinements;
        }
    }
    return std::vector<Refinement>{};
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
