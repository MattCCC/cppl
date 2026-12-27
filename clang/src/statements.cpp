#include "statements.hpp"

#include "aggregate_values.hpp"
#include "closures.hpp"
#include "constant_values.hpp"
#include "cppl/clang/ast.hpp"
#include "places.hpp"

#include <algorithm>
#include <cctype>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::clangbridge::detail {

namespace {

// How deep a statement or expression is followed, as the bridge bounds it.
constexpr unsigned kMaxStatementDepth = 128;

using bridge::children_of;
using bridge::take;

std::size_t file_offset(CXSourceLocation location) {
    unsigned offset = 0;
    clang_getFileLocation(location, nullptr, nullptr, nullptr, &offset);
    return static_cast<std::size_t>(offset);
}

Expr short_circuit(Expr value, unsigned depth = 0) {
    if (depth > kMaxStatementDepth) {
        return value;
    }
    std::visit(
        [depth](auto& node) {
            if constexpr (requires { node.operands; }) {
                for (Expr& operand : node.operands) {
                    operand = short_circuit(std::move(operand), depth + 1);
                }
            } else if constexpr (requires { node.arguments; }) {
                for (Expr& argument : node.arguments) {
                    argument = short_circuit(std::move(argument), depth + 1);
                }
            }
        },
        value.node);
    auto* binary = std::get_if<Binary>(&value.node);
    if (binary == nullptr || (binary->op != BinaryOp::And && binary->op != BinaryOp::Or) ||
        binary->operands.size() != 2 || value.type.kind != TypeKind::Bool) {
        return value;
    }
    const bool conjunction = binary->op == BinaryOp::And;
    Expr constant;
    constant.type = value.type;
    constant.location = value.location;
    constant.node = IntLiteral{conjunction ? 0 : 1};
    Expr first = std::move(binary->operands[0]);
    Expr second = std::move(binary->operands[1]);
    Expr chosen;
    chosen.type = value.type;
    chosen.location = value.location;
    chosen.node = conjunction ? Conditional{{std::move(first), std::move(second), std::move(constant)}}
                              : Conditional{{std::move(first), std::move(constant), std::move(second)}};
    return chosen;
}

// The operators a fold expression may fold over (C++ [expr.prim.fold]).
bool is_fold_operator(const std::string& spelled) {
    static const std::vector<std::string> operators{
        "+",  "-",  "*",   "/",   "%", "^",  "&",  "|", "<<", ">>", "+=", "-=", "*=", "/=", "%=", "^=",
        "&=", "|=", "<<=", ">>=", "=", "==", "!=", "<", ">",  "<=", ">=", "&&", "||", ",",  ".*", "->*"};
    return std::ranges::contains(operators, spelled);
}

FilePosition file_position(CXSourceLocation location) {
    FilePosition position;
    clang_getFileLocation(location, &position.file, nullptr, nullptr, &position.offset);
    return position;
}

} // namespace

bool is_switch_label(CXCursor statement) {
    const CXCursorKind kind = clang_getCursorKind(statement);
    return kind == CXCursor_CaseStmt || kind == CXCursor_DefaultStmt;
}

bool holds_switch_label(CXCursor root, unsigned depth) {
    if (depth > kMaxStatementDepth) {
        return true;
    }
    const CXCursorKind kind = clang_getCursorKind(root);
    if (kind == CXCursor_SwitchStmt || kind == CXCursor_LambdaExpr) {
        return false;
    }
    return std::ranges::any_of(children_of(root), [depth](CXCursor child) {
        return is_switch_label(child) || holds_switch_label(child, depth + 1);
    });
}

FilePosition start_of(CXCursor cursor) {
    return file_position(clang_getRangeStart(clang_getCursorExtent(cursor)));
}

bool before(const FilePosition& position, CXFile file, unsigned offset) {
    return position.file != nullptr && clang_File_isEqual(position.file, file) != 0 && position.offset < offset;
}

bool stands_at(const FilePosition& position, CXFile file, unsigned offset) {
    return position.file != nullptr && clang_File_isEqual(position.file, file) != 0 && position.offset == offset;
}

bool within_fold(const FilePosition& position, const SelectionHead& head) {
    return head.fold && position.file != nullptr && clang_File_isEqual(position.file, head.file) != 0 &&
           position.offset > head.first && position.offset < head.close;
}

std::optional<SelectionHead> selection_head(CXCursor statement) {
    const std::vector<CXCursor> parts = children_of(statement);
    if (parts.empty()) {
        return std::nullopt;
    }
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(statement);
    const CXSourceRange range = clang_getRange(clang_getRangeStart(clang_getCursorExtent(statement)),
                                               clang_getRangeStart(clang_getCursorExtent(parts.back())));
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, range, &tokens, &count);
    SelectionHead head;
    bool read = false;
    std::size_t nesting = 0;
    // A fold: the first token inside is `(`, its match is the last, and an
    // ellipsis beside a fold operator stands directly inside that group.
    std::optional<unsigned> group;
    std::optional<unsigned> group_end;
    bool ellipsis = false;
    const auto spelling = [&](unsigned index) {
        return index < count ? take(clang_getTokenSpelling(unit, tokens[index])) : std::string{};
    };
    const auto line_of = [&](unsigned index) {
        unsigned line = 0;
        clang_getFileLocation(clang_getTokenLocation(unit, tokens[index]), nullptr, &line, nullptr, nullptr);
        return line;
    };
    for (unsigned index = 0; index < count && !read; ++index) {
        const std::string spelled = take(clang_getTokenSpelling(unit, tokens[index]));
        // A directive line standing inside the head is no part of it.
        if (spelled == "#") {
            const unsigned directive = line_of(index);
            while (index + 1 < count && line_of(index + 1) == directive) {
                ++index;
            }
            continue;
        }
        if (nesting == 1 && head.file == nullptr && spelled == "(") {
            group = index;
        }
        if (nesting == 2 && group.has_value() && !group_end.has_value() && spelled == "..." && index > 0 &&
            spelling(index - 1) != "sizeof" &&
            (is_fold_operator(spelling(index - 1)) || is_fold_operator(spelling(index + 1)))) {
            ellipsis = true;
        }
        if (index == 1 && spelled == "constexpr") {
            head.constant = true;
        }
        if ((index == 1 || index == 2) && spelled == "consteval") {
            head.immediate = true;
            read = true;
            break;
        }
        const FilePosition at = file_position(clang_getTokenLocation(unit, tokens[index]));
        if (nesting == 1 && head.file == nullptr) {
            head.file = at.file;
            head.first = at.offset;
        }
        if (clang_getTokenKind(tokens[index]) != CXToken_Punctuation) {
            continue;
        }
        if (spelled == "(" || spelled == "[" || spelled == "{") {
            ++nesting;
        } else if ((spelled == ")" || spelled == "]" || spelled == "}") && nesting > 0) {
            if (--nesting == 0) {
                head.close = at.offset;
                head.fold = ellipsis && group_end.has_value() && *group_end + 1 == index;
                read = head.file != nullptr && at.file != nullptr && clang_File_isEqual(at.file, head.file) != 0;
                break;
            }
            if (nesting == 1 && group.has_value() && !group_end.has_value()) {
                group_end = index;
            }
        } else if (spelled == ";" && nesting == 1) {
            if (!head.separator.has_value()) {
                head.separator = at.offset;
            }
        }
    }
    clang_disposeTokens(unit, tokens, count);
    if (!read) {
        return std::nullopt;
    }
    return head;
}

bool is_fallthrough(CXCursor statement) {
    if (clang_getCursorKind(statement) != CXCursor_UnexposedStmt) {
        return false;
    }
    const std::vector<CXCursor> parts = children_of(statement);
    if (parts.size() != 1 || clang_getCursorKind(parts.front()) != CXCursor_NullStmt) {
        return false;
    }
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(statement);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(statement), &tokens, &count);
    std::vector<std::string> spelled;
    spelled.reserve(count);
    for (unsigned index = 0; index < count; ++index) {
        spelled.push_back(take(clang_getTokenSpelling(unit, tokens[index])));
    }
    clang_disposeTokens(unit, tokens, count);
    if (!spelled.empty() && spelled.back() == ";") {
        spelled.pop_back();
    }
    const std::vector<std::string> standard{"[", "[", "fallthrough", "]", "]"};
    const std::vector<std::string> qualified{"[", "[", "clang", "::", "fallthrough", "]", "]"};
    return spelled == standard || spelled == qualified;
}

namespace {

std::vector<std::string> spelled_tokens(CXCursor cursor) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(cursor);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(cursor), &tokens, &count);
    std::vector<std::string> spelled;
    spelled.reserve(count);
    for (unsigned index = 0; index < count; ++index) {
        spelled.push_back(take(clang_getTokenSpelling(unit, tokens[index])));
    }
    clang_disposeTokens(unit, tokens, count);
    return spelled;
}

} // namespace

std::optional<std::string> statement_attributes(CXCursor statement) {
    if (clang_getCursorKind(statement) != CXCursor_UnexposedStmt) {
        return std::nullopt;
    }
    const std::vector<std::string> spelled = spelled_tokens(statement);
    if (spelled.size() < 4 || spelled[0] != "[" || spelled[1] != "[") {
        return std::nullopt;
    }
    const auto word = [](const std::string& token) {
        return !token.empty() && (std::isalnum(static_cast<unsigned char>(token.front())) != 0 || token.front() == '_');
    };
    std::string text;
    int open = 0;
    for (std::size_t at = 0; at < spelled.size(); ++at) {
        if (at > 0 && word(spelled[at - 1]) && word(spelled[at])) {
            text += ' ';
        }
        text += spelled[at];
        open += spelled[at] == "[" ? 1 : (spelled[at] == "]" ? -1 : 0);
        if (open == 0 && (at + 1 == spelled.size() || spelled[at + 1] != "[")) {
            return text;
        }
    }
    return std::nullopt;
}

std::optional<CXCursor> likelihood_marked(CXCursor statement) {
    if (clang_getCursorKind(statement) != CXCursor_UnexposedStmt) {
        return std::nullopt;
    }
    const std::vector<CXCursor> parts = children_of(statement);
    if (parts.size() != 1 || (clang_isStatement(clang_getCursorKind(parts.front())) == 0 &&
                              clang_isExpression(clang_getCursorKind(parts.front())) == 0)) {
        return std::nullopt;
    }
    // The marked statement's own tokens follow the attributes, each of which
    // is exactly `[[likely]]` or `[[unlikely]]`.
    std::vector<std::string> whole = spelled_tokens(statement);
    const std::vector<std::string> marked = spelled_tokens(parts.front());
    // A statement's extent may end before the `;` that ends it.
    if (!whole.empty() && whole.back() == ";" && (marked.empty() || marked.back() != ";")) {
        whole.pop_back();
    }
    if (marked.empty() || whole.size() <= marked.size() ||
        !std::equal(marked.begin(), marked.end(), whole.end() - static_cast<std::ptrdiff_t>(marked.size()))) {
        return std::nullopt;
    }
    const std::size_t attributes = whole.size() - marked.size();
    if (attributes % 5 != 0) {
        return std::nullopt;
    }
    for (std::size_t at = 0; at < attributes; at += 5) {
        const bool hint = whole[at + 2] == "likely" || whole[at + 2] == "unlikely";
        if (whole[at] != "[" || whole[at + 1] != "[" || !hint || whole[at + 3] != "]" || whole[at + 4] != "]") {
            return std::nullopt;
        }
    }
    return parts.front();
}

bool is_empty_comma_fold(CXCursor statement) {
    if (clang_getCursorKind(statement) != CXCursor_UnexposedExpr ||
        clang_getCursorType(statement).kind != CXType_Void || !children_of(statement).empty()) {
        return false;
    }
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(statement);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(statement), &tokens, &count);
    const bool ellipsis = count == 1 && take(clang_getTokenSpelling(unit, tokens[0])) == "...";
    clang_disposeTokens(unit, tokens, count);
    return ellipsis;
}

std::optional<ForParts> for_parts(CXCursor statement) {
    const std::vector<CXCursor> children = children_of(statement);
    if (children.empty()) {
        return std::nullopt;
    }
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(statement);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(statement), &tokens, &count);
    struct Release {
        CXTranslationUnit unit;
        CXToken* tokens;
        unsigned count;
        ~Release() {
            if (tokens != nullptr) {
                clang_disposeTokens(unit, tokens, count);
            }
        }
    } release{unit, tokens, count};

    std::vector<std::size_t> separators;
    int nesting = 0;
    for (unsigned index = 0; index < count; ++index) {
        if (clang_getTokenKind(tokens[index]) != CXToken_Punctuation) {
            continue;
        }
        const std::string spelling = take(clang_getTokenSpelling(unit, tokens[index]));
        if (spelling == "(" || spelling == "[" || spelling == "{") {
            ++nesting;
        } else if (spelling == ")" || spelling == "]" || spelling == "}") {
            if (--nesting == 0) {
                break;
            }
        } else if (spelling == ";" && nesting == 1) {
            separators.push_back(file_offset(clang_getTokenLocation(unit, tokens[index])));
        }
    }
    if (separators.size() != 2) {
        return std::nullopt;
    }

    ForParts parts;
    parts.body = children.back();
    for (std::size_t index = 0; index + 1 < children.size(); ++index) {
        const std::size_t start = file_offset(clang_getRangeStart(clang_getCursorExtent(children[index])));
        // A condition variable comes before the condition that tests it.
        const bool variable =
            start >= separators[0] && start < separators[1] && clang_getCursorKind(children[index]) == CXCursor_VarDecl;
        std::optional<CXCursor>& part = start < separators[0]   ? parts.initialization
                                        : variable              ? parts.variable
                                        : start < separators[1] ? parts.condition
                                                                : parts.increment;
        if (part.has_value()) {
            return std::nullopt;
        }
        part = children[index];
    }
    return parts;
}

std::optional<SelectedValue> selected_value(CXCursor value) {
    for (std::optional<CXCursor> wrapped = bridge::enclosed_operand(value);
         wrapped.has_value() && bridge::same_modeled_value(bridge::convert_type(clang_getCursorType(value)),
                                                           bridge::convert_type(clang_getCursorType(*wrapped)));
         wrapped = bridge::enclosed_operand(value)) {
        value = *wrapped;
    }
    const std::vector<CXCursor> parts = children_of(value);
    const Type type = bridge::convert_type(clang_getCursorType(value));
    if (type.kind != TypeKind::Int && type.kind != TypeKind::Bool && type.kind != TypeKind::Float) {
        return std::nullopt;
    }
    SelectedValue selected{parts.empty() ? value : parts.front(), std::nullopt, std::nullopt, {}, value};
    selected.constant.type = type;
    selected.constant.location = bridge::presumed_location(clang_getCursorLocation(value));
    if (clang_getCursorKind(value) == CXCursor_ConditionalOperator && parts.size() == 3) {
        selected.when_true = parts[1];
        selected.when_false = parts[2];
        return selected;
    }
    if (clang_getCursorKind(value) != CXCursor_BinaryOperator || parts.size() != 2) {
        return std::nullopt;
    }
    if (clang_getCursorBinaryOperatorKind(value) == CXBinaryOperator_LAnd) {
        selected.when_true = parts[1];
        selected.constant.node = IntLiteral{0};
        return selected;
    }
    if (clang_getCursorBinaryOperatorKind(value) == CXBinaryOperator_LOr) {
        selected.when_false = parts[1];
        selected.constant.node = IntLiteral{1};
        return selected;
    }
    return std::nullopt;
}

namespace {

// Whether `cursor` selects a floating value, which no term of the core states:
// its selection is over integers.
bool selects_floating(CXCursor cursor) {
    return clang_getCursorKind(cursor) == CXCursor_ConditionalOperator &&
           bridge::convert_type(clang_getCursorType(cursor)).kind == TypeKind::Float;
}

// Whether `cursor` reads storage through a subscript or a pointer, or selects a
// floating value, anywhere: what is evaluated only on the route that reaches it.
bool needs_route(CXCursor cursor, unsigned depth = 0) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (depth > kMaxStatementDepth || kind == CXCursor_ArraySubscriptExpr || selects_floating(cursor) ||
        (kind == CXCursor_UnaryOperator && clang_getCursorUnaryOperatorKind(cursor) == CXUnaryOperator_Deref) ||
        (kind == CXCursor_CallExpr && take(clang_getCursorSpelling(cursor)) == "operator[]")) {
        return true;
    }
    return std::ranges::any_of(children_of(cursor), [depth](CXCursor child) { return needs_route(child, depth + 1); });
}

// The first selection in `cursor` that the route having taken `chosen` has not
// chosen an arm of and that selects a floating value or whose arm needs a route
// of its own, walking only what C++ evaluates whatever an unchosen selection
// does: a chosen selection is its chosen arm, and a selection none of whose arms
// needs a route is its condition, the one part of it always evaluated. A
// lambda's body and the operand of `sizeof` are evaluated nowhere in it.
std::optional<SelectedValue> first_reading(CXCursor cursor, const std::vector<ChosenArm>& chosen, unsigned depth) {
    if (depth > kMaxStatementDepth || clang_getCursorKind(cursor) == CXCursor_LambdaExpr ||
        clang_getCursorKind(cursor) == CXCursor_UnaryExpr) {
        return std::nullopt;
    }
    if (const ChosenArm* taken = chosen_for(chosen, cursor)) {
        return taken->arm ? first_reading(*taken->arm, chosen, depth + 1) : std::nullopt;
    }
    if (std::optional<SelectedValue> selected = selected_value(cursor)) {
        if (chosen_for(chosen, selected->selection) != nullptr) {
            return first_reading(selected->selection, chosen, depth + 1);
        }
        if (selects_floating(selected->selection) || (selected->when_true && needs_route(*selected->when_true)) ||
            (selected->when_false && needs_route(*selected->when_false))) {
            return selected;
        }
        return first_reading(selected->condition, chosen, depth + 1);
    }
    for (const CXCursor child : children_of(cursor)) {
        if (std::optional<SelectedValue> found = first_reading(child, chosen, depth + 1)) {
            return found;
        }
    }
    return std::nullopt;
}

// The whole value of a class or an array `statement` initializes its one local
// from, assigns or returns, where it does one of them. A reference is bound to
// an object rather than initialized from its value.
std::optional<CXCursor> whole_object(CXCursor statement, const std::vector<CXCursor>& parts) {
    const CXCursorKind kind = clang_getCursorKind(statement);
    if (kind == CXCursor_DeclStmt && parts.size() == 1 && clang_getCursorKind(parts.front()) == CXCursor_VarDecl) {
        const CXTypeKind declared = clang_getCanonicalType(clang_getCursorType(parts.front())).kind;
        if (declared != CXType_LValueReference && declared != CXType_RValueReference) {
            return clang_Cursor_getVarDeclInitializer(parts.front());
        }
    } else if (kind == CXCursor_CallExpr && aggregates::assigns_whole(statement)) {
        return bridge::designated_object(clang_Cursor_getArgument(statement, 1));
    } else if (kind == CXCursor_ReturnStmt && parts.size() == 1) {
        return parts.front();
    }
    return std::nullopt;
}

} // namespace

std::optional<SelectedValue> selected_reading(CXCursor statement, const std::vector<ChosenArm>& chosen) {
    std::optional<CXCursor> value;
    const CXCursorKind kind = clang_getCursorKind(statement);
    // Ghost declarations arrive one declarator at a time. Only the
    // initializer is evaluated, after any earlier declarators are bound.
    if (kind == CXCursor_VarDecl) {
        const CXCursor initializer = clang_Cursor_getVarDeclInitializer(statement);
        if (clang_Cursor_isNull(initializer) != 0 ||
            bridge::convert_type(clang_getCursorType(statement)).kind != TypeKind::Float)
            return std::nullopt;
        return first_reading(initializer, chosen, 0);
    }
    const std::vector<CXCursor> parts = children_of(statement);
    if (const std::optional<CXCursor> object = whole_object(statement, parts)) {
        if (std::optional<SelectedValue> selected = selected_object(given_object(*object, chosen))) {
            return selected;
        }
    }
    if (kind == CXCursor_DeclStmt && parts.size() == 1 && clang_getCursorKind(parts.front()) == CXCursor_VarDecl &&
        clang_Cursor_isNull(clang_Cursor_getVarDeclInitializer(parts.front())) == 0) {
        value = clang_Cursor_getVarDeclInitializer(parts.front());
    } else if ((kind == CXCursor_BinaryOperator &&
                clang_getCursorBinaryOperatorKind(statement) == CXBinaryOperator_Assign) ||
               kind == CXCursor_CompoundAssignOperator) {
        if (parts.size() == 2) {
            value = parts[1];
        }
    } else if (kind == CXCursor_CallExpr) {
        value = statement;
    } else if (kind == CXCursor_ReturnStmt && parts.size() == 1) {
        value = parts.front();
    }
    // A whole scalar initializer, right operand or return value admits a
    // split before its effects. A selection nested beside other operands
    // cannot move ahead of them merely because an arm calls a lambda.
    for (std::size_t step = 0; value && step <= chosen.size(); ++step) {
        // A built-in ! has one operand and introduces no sibling effect.
        // Look through it to find a route, keeping the operator itself in
        // the expression replayed on each branch.
        auto candidate = *value;
        for (unsigned depth = 0; depth < kMaxStatementDepth; ++depth) {
            const auto inner = bridge::strip_parens(candidate);
            if (clang_getCursorKind(inner) != CXCursor_UnaryOperator ||
                clang_getCursorUnaryOperatorKind(inner) != CXUnaryOperator_LNot)
                break;
            const auto operands = children_of(inner);
            if (operands.size() != 1)
                break;
            candidate = operands.front();
        }
        auto selected = selected_value(candidate);
        if (!selected)
            break;
        if (const auto* taken = chosen_for(chosen, selected->selection)) {
            if (!taken->sequenced)
                break;
            // The test has already run. A nested choice starts with the
            // versions its enclosing route left, including closure state.
            value = taken->arm;
            continue;
        }
        // EXPR-015. A whole short-circuit initializer with a constant
        // left operand still uses the normal branch lowering. This keeps
        // the test and the right operand's writes on their own routes.
        const bool constant_test = kind == CXCursor_DeclStmt && (!selected->when_true || !selected->when_false) &&
                                   constant_value(selected->condition).has_value();
        if (constant_test || selects_closure(selected->when_true, selected->when_false)) {
            selected->sequenced = true;
            return selected;
        }
        if (kind == CXCursor_ReturnStmt)
            return std::nullopt;
        break;
    }
    return value ? first_reading(*value, chosen, 0) : std::nullopt;
}

std::optional<SelectedValue> selected_operand(CXCursor operand, const std::vector<ChosenArm>& chosen) {
    if (std::optional<SelectedValue> selected = selected_object(given_object(operand, chosen))) {
        return selected;
    }
    return first_reading(operand, chosen, 0);
}

const ChosenArm* chosen_for(const std::vector<ChosenArm>& chosen, CXCursor selection) {
    const auto at = std::ranges::find_if(
        chosen, [&](const ChosenArm& entry) { return clang_equalCursors(entry.selection, selection) != 0; });
    return at == chosen.end() ? nullptr : &*at;
}

Expr runtime_value(Expr value, bool clause) {
    return clause ? std::move(value) : short_circuit(std::move(value));
}

} // namespace cppl::clangbridge::detail
