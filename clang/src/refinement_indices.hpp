#pragma once

#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/refinement_index.hpp"
#include "places.hpp"
#include "refinement_scope.hpp"
#include "statements.hpp"
#include "symbols.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <optional>
#include <span>
#include <utility>
#include <vector>

namespace cppl::clangbridge::detail::refinement_indices {

using Index = source::RefinementIndex;
using Bindings = std::vector<std::pair<CXCursor, Index>>;
// The result of any signed operation on two 64-bit signed values fits in
// this intermediate. No wide division or target runtime helper is needed.
__extension__ using Wide = __int128;

struct Integer {
    unsigned width;
    bool signedness;
    bool boolean;
};

inline std::optional<Integer> type(CXCursor cursor) {
    const auto model = convert_type(clang_getCursorType(cursor));
    if (model.kind == TypeKind::Bool)
        return Integer{1, false, true};
    if (model.kind != TypeKind::Int || model.width == 0 || model.width > 64 || model.bit_width != 0 ||
        !model.representation.rejection.empty())
        return std::nullopt;
    return Integer{model.width, model.is_signed, false};
}

inline bool embeds(Integer actual, Integer expected) {
    return actual.boolean ||
           (!expected.boolean && ((actual.signedness == expected.signedness && actual.width <= expected.width) ||
                                  (!actual.signedness && expected.signedness && actual.width < expected.width)));
}

inline std::uint64_t mask(Integer t) {
    return t.width == 64 ? std::numeric_limits<std::uint64_t>::max() : (std::uint64_t{1} << t.width) - 1;
}
inline Wide exact(Index v) {
    const auto magnitude = static_cast<Wide>(v.magnitude());
    return v.negative() ? -magnitude : magnitude;
}
inline bool fits(Integer t, Wide value) {
    if (!t.signedness)
        return value >= 0 && value <= static_cast<Wide>(mask(t));
    const auto half = Wide{1} << (t.width - 1);
    return -half <= value && value < half;
}
inline std::optional<Index> checked(Integer t, Wide value) {
    if (!fits(t, value))
        return std::nullopt;
    if (value < 0)
        return Index{static_cast<std::int64_t>(value)};
    return Index::from_unsigned(static_cast<std::uint64_t>(value));
}
inline std::uint64_t bits(Integer t, Index value) {
    return (value.negative() ? std::uint64_t{0} - value.magnitude() : value.magnitude()) & mask(t);
}
inline Index from_bits(Integer t, std::uint64_t value) {
    value &= mask(t);
    if (!t.signedness || (value & (std::uint64_t{1} << (t.width - 1))) == 0)
        return Index::from_unsigned(value);
    // Subtract in the wide domain, not in an implementation-defined cast.
    return Index{static_cast<std::int64_t>(static_cast<Wide>(value) - (Wide{1} << t.width))};
}
inline bool truth(Index v) {
    return v.magnitude() != 0;
}
inline bool same(Integer a, Integer b) {
    return a.width == b.width && a.signedness == b.signedness && a.boolean == b.boolean;
}

// A conversion to signed outside its range is deliberately refused: its
// exact behavior depends on the selected C++ standard and expression kind.
// Boolean conversion is a truth test; unsigned conversion is modulo 2^width.
inline std::optional<Index> convert(Integer t, Index value) {
    if (t.boolean)
        return Index::from_unsigned(truth(value) ? 1 : 0);
    if (!t.signedness)
        return from_bits(t, bits(t, value));
    return checked(t, exact(value));
}

inline std::optional<Index> constant(CXCursor cursor) {
    CXEvalResult evaluated = clang_Cursor_Evaluate(cursor);
    if (evaluated == nullptr)
        return std::nullopt;
    struct Dispose {
        CXEvalResult value;
        ~Dispose() {
            clang_EvalResult_dispose(value);
        }
    } dispose{evaluated};
    if (clang_EvalResult_getKind(evaluated) != CXEval_Int)
        return std::nullopt;
    const auto size = clang_Type_getSizeOf(clang_getCanonicalType(clang_getCursorType(cursor)));
    if (size <= 0 || size > 8)
        return std::nullopt;
    const auto value = clang_EvalResult_isUnsignedInt(evaluated) != 0
                           ? Index::from_unsigned(clang_EvalResult_getAsUnsigned(evaluated))
                           : Index{clang_EvalResult_getAsLongLong(evaluated)};
    const auto t = type(cursor);
    return t ? checked(*t, exact(value)) : std::nullopt;
}

inline std::optional<Index> unary(CXUnaryOperatorKind op, Integer result, Index argument) {
    switch (op) {
        case CXUnaryOperator_Plus:
            return convert(result, argument);
        case CXUnaryOperator_Minus:
            if (!result.signedness)
                return from_bits(result, std::uint64_t{0} - bits(result, argument));
            return checked(result, -exact(argument));
        case CXUnaryOperator_Not:
            return from_bits(result, ~bits(result, argument));
        case CXUnaryOperator_LNot:
            if (!result.boolean)
                return std::nullopt;
            return Index::from_unsigned(truth(argument) ? 0 : 1);
        default:
            return std::nullopt;
    }
}

inline std::optional<Index> binary(CXBinaryOperatorKind op, Integer result, Integer operand, Index left, Index right) {
    const Wide a = exact(left), b = exact(right);
    const auto boolean = [&](bool value) -> std::optional<Index> {
        return result.boolean ? std::optional{Index::from_unsigned(value ? 1 : 0)} : std::nullopt;
    };
    switch (op) {
        case CXBinaryOperator_EQ:
            return boolean(a == b);
        case CXBinaryOperator_NE:
            return boolean(a != b);
        case CXBinaryOperator_LT:
            return boolean(a < b);
        case CXBinaryOperator_LE:
            return boolean(a <= b);
        case CXBinaryOperator_GT:
            return boolean(a > b);
        case CXBinaryOperator_GE:
            return boolean(a >= b);
        case CXBinaryOperator_LAnd:
            return boolean(truth(left) && truth(right));
        case CXBinaryOperator_LOr:
            return boolean(truth(left) || truth(right));
        default:
            break;
    }
    if (!same(result, operand) || result.boolean)
        return std::nullopt;
    const auto x = bits(result, left), y = bits(result, right);
    switch (op) {
        case CXBinaryOperator_Add:
            return result.signedness ? checked(result, a + b) : std::optional{from_bits(result, x + y)};
        case CXBinaryOperator_Sub:
            return result.signedness ? checked(result, a - b) : std::optional{from_bits(result, x - y)};
        case CXBinaryOperator_Mul:
            return result.signedness ? checked(result, a * b) : std::optional{from_bits(result, x * y)};
        case CXBinaryOperator_Div:
        case CXBinaryOperator_Rem: {
            if (right.magnitude() == 0)
                return std::nullopt;
            // Division of magnitudes is defined on all nonzero divisors. Check
            // quotient representability even when the requested result is %.
            const auto q = left.magnitude() / right.magnitude();
            const auto r = left.magnitude() % right.magnitude();
            const auto quotient = left.negative() != right.negative() ? -static_cast<Wide>(q) : static_cast<Wide>(q);
            if (!fits(result, quotient))
                return std::nullopt;
            return op == CXBinaryOperator_Div
                       ? checked(result, quotient)
                       : checked(result, left.negative() ? -static_cast<Wide>(r) : static_cast<Wide>(r));
        }
        case CXBinaryOperator_And:
            return from_bits(result, x & y);
        case CXBinaryOperator_Or:
            return from_bits(result, x | y);
        case CXBinaryOperator_Xor:
            return from_bits(result, x ^ y);
        case CXBinaryOperator_Shl:
        case CXBinaryOperator_Shr: {
            if (b < 0 || b >= result.width)
                return std::nullopt;
            const auto shift = static_cast<unsigned>(b);
            // No target/standard-dependent signed right shift, and no signed
            // left shift that is undefined in any supported language mode.
            if (result.signedness && a < 0)
                return std::nullopt;
            if (op == CXBinaryOperator_Shr)
                return from_bits(result, x >> shift);
            return result.signedness ? checked(result, a * (Wide{1} << shift))
                                     : std::optional{from_bits(result, x << shift)};
        }
        default:
            return std::nullopt;
    }
}

struct Budget {
    std::size_t remaining = 512;
    const RefinementScope* scope = nullptr;
    bool guarded_call = false;
    bool take(unsigned depth) {
        if (depth >= 64 || remaining == 0)
            return false;
        --remaining;
        return true;
    }
};

inline bool reads_binding(CXCursor cursor, const Bindings& bindings, Budget& budget, unsigned depth = 0) {
    // Exhaustion is conservatively dependent: it may not be folded as an
    // independent Clang constant. The ordinary evaluator has its own budget.
    if (!budget.take(depth))
        return true;
    if (clang_getCursorKind(cursor) == CXCursor_DeclRefExpr) {
        const auto declaration = clang_getCanonicalCursor(clang_getCursorReferenced(cursor));
        if (std::ranges::any_of(bindings,
                                [&](const auto& entry) { return clang_equalCursors(declaration, entry.first) != 0; }))
            return true;
    }
    for (const auto child : bridge::written_children_of(cursor))
        if (reads_binding(child, bindings, budget, depth + 1))
            return true;
    return false;
}

// A static member has no implicit object parameter, but C++ still evaluates
// the object expression in a call such as object().f(). Admit only a direct
// declaration reference to the selected method, never a MemberRefExpr or an
// arbitrary expression producing a callable. Wrapper traversal is bounded.
inline bool static_call_without_receiver(CXCursor call, CXCursor function) {
    const auto children = bridge::children_of(call);
    if (children.empty())
        return false;
    auto callee = children.front();
    for (unsigned depth = 0; depth < 8; ++depth) {
        if (clang_getCursorKind(callee) == CXCursor_DeclRefExpr) {
            if (!clang_equalCursors(clang_getCanonicalCursor(clang_getCursorReferenced(callee)),
                                    clang_getCanonicalCursor(function)))
                return false;
            const auto qualifiers = bridge::written_children_of(callee);
            return std::ranges::all_of(qualifiers, [](CXCursor child) {
                const auto qualifier = clang_getCursorKind(child);
                return qualifier == CXCursor_TypeRef || qualifier == CXCursor_NamespaceRef;
            });
        }
        const auto wrapped = bridge::enclosed_operand(callee);
        if (!wrapped)
            return false;
        callee = *wrapped;
    }
    return false;
}

// This evaluator handles a bounded, side-effect-free constexpr fragment.
// A callable's complete selected control flow must be read; unmodeled
// statements, mutable locals, references and nonlocal effects are refused.
inline bool constant_callable(CXCursor function) {
    const auto kind = clang_getCursorKind(function);
    const bool direct_function = kind == CXCursor_FunctionDecl;
    const bool static_method = kind == CXCursor_CXXMethod && clang_CXXMethod_isStatic(function) != 0;
    if ((!direct_function && !static_method) || clang_Cursor_isVariadic(function) ||
        !clang_Cursor_isNull(clang_getSpecializedCursorTemplate(function)))
        return false;
    const auto unit = clang_Cursor_getTranslationUnit(function);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(function), &tokens, &count);
    struct Cleanup {
        CXTranslationUnit unit;
        CXToken* tokens;
        unsigned count;
        ~Cleanup() {
            clang_disposeTokens(unit, tokens, count);
        }
    } cleanup{unit, tokens, count};
    if (count == 0 || count > 4096)
        return false;
    CXFile file = nullptr;
    unsigned name = 0;
    clang_getFileLocation(clang_getCursorLocation(function), &file, nullptr, nullptr, &name);
    if (!file)
        return false;
    for (unsigned i = 0; i < count; ++i) {
        CXFile at = nullptr;
        unsigned offset = 0;
        clang_getFileLocation(clang_getTokenLocation(unit, tokens[i]), &at, nullptr, nullptr, &offset);
        if (!at || !clang_File_isEqual(file, at) || offset >= name)
            break;
        const auto token = bridge::take(clang_getTokenSpelling(unit, tokens[i]));
        if (clang_getTokenKind(tokens[i]) == CXToken_Keyword && (token == "constexpr" || token == "consteval"))
            return true;
    }
    return false;
}

inline std::optional<CXCursor> constant_body(CXCursor definition) {
    std::optional<CXCursor> body;
    for (const auto child : bridge::children_of(definition)) {
        if (clang_getCursorKind(child) != CXCursor_CompoundStmt)
            continue;
        if (body)
            return std::nullopt;
        body = child;
    }
    return body;
}

inline std::optional<Index> evaluate(CXCursor cursor, const Bindings& bindings, Budget& budget, unsigned depth);

// A selected statement executes either normally, returns a value or transfers
// to the immediately enclosing loop. There is no implicit return value.
enum class Transfer : std::uint8_t { Normal, Return, Break, Continue };
struct Flow {
    Transfer transfer = Transfer::Normal;
    std::optional<Index> value;
};
using StatementResult = std::expected<Flow, bool>;

// A block removes declarations introduced within it, not writes to variables
// declared outside it. Cursor identity (rather than spelling) handles shadowing.
struct BindingScope {
    Bindings& bindings;
    std::size_t size = bindings.size();
    ~BindingScope() {
        while (bindings.size() > size) {
            bindings.pop_back();
        }
    }
};

inline bool scalar_local(CXCursor declaration, bool writable) {
    const auto kind = clang_getCursorKind(declaration);
    if (kind != CXCursor_VarDecl && kind != CXCursor_ParmDecl)
        return false;
    const auto written = clang_getCanonicalType(clang_getCursorType(declaration));
    if (written.kind == CXType_LValueReference || written.kind == CXType_RValueReference ||
        clang_isVolatileQualifiedType(written) || (writable && clang_isConstQualifiedType(written)))
        return false;
    if (kind == CXCursor_VarDecl &&
        (clang_Cursor_getStorageClass(declaration) != CX_SC_None || clang_getCursorTLSKind(declaration) != CXTLS_None))
        return false;
    return type(declaration).has_value();
}

inline std::optional<CXBinaryOperatorKind> compound_operation(CXBinaryOperatorKind op) {
    switch (op) {
        case CXBinaryOperator_MulAssign:
            return CXBinaryOperator_Mul;
        case CXBinaryOperator_DivAssign:
            return CXBinaryOperator_Div;
        case CXBinaryOperator_RemAssign:
            return CXBinaryOperator_Rem;
        case CXBinaryOperator_AddAssign:
            return CXBinaryOperator_Add;
        case CXBinaryOperator_SubAssign:
            return CXBinaryOperator_Sub;
        case CXBinaryOperator_ShlAssign:
            return CXBinaryOperator_Shl;
        case CXBinaryOperator_ShrAssign:
            return CXBinaryOperator_Shr;
        case CXBinaryOperator_AndAssign:
            return CXBinaryOperator_And;
        case CXBinaryOperator_XorAssign:
            return CXBinaryOperator_Xor;
        case CXBinaryOperator_OrAssign:
            return CXBinaryOperator_Or;
        default:
            return std::nullopt;
    }
}

inline bool mutate(CXCursor statement, Bindings& bindings, Budget& budget, unsigned depth) {
    if (!budget.take(depth))
        return false;
    const auto children = bridge::children_of(statement);
    const auto kind = clang_getCursorKind(statement);
    if (children.empty())
        return false;
    const auto target = children.front();
    if (clang_getCursorKind(target) != CXCursor_DeclRefExpr)
        return false;
    const auto identity = clang_getCanonicalCursor(clang_getCursorReferenced(target));
    if (!scalar_local(identity, true))
        return false;
    const auto at = std::ranges::find_if(
        bindings, [&](const auto& bound) { return clang_equalCursors(identity, bound.first) != 0; });
    if (at == bindings.end())
        return false;
    const auto model = type(identity);
    if (!model)
        return false;
    std::optional<Index> value;
    if (kind == CXCursor_BinaryOperator && children.size() == 2 &&
        clang_getCursorBinaryOperatorKind(statement) == CXBinaryOperator_Assign) {
        // evaluate() cannot mutate any binding, so the selected destination
        // remains valid until after the entire right-hand side has been read.
        value = evaluate(children[1], bindings, budget, depth + 1);
        if (value)
            value = convert(*model, *value);
    } else if (kind == CXCursor_CompoundAssignOperator && children.size() == 2) {
        const auto operation = compound_operation(clang_getCursorBinaryOperatorKind(statement));
        const auto right_type = type(children[1]);
        const auto computed = clang_getCanonicalType(clang_getCursorType(children[1]));
        if (!operation || !right_type || promoted_before_arithmetic(computed))
            return false;
        // ARITH-003, ARITH-005, REFINE-015. As in updated_value, Clang
        // converts the right operand to the common computation type except
        // on a shift. A shift promotes the left independently. The index
        // evaluator has no target int width unless the count exposes it.
        const bool shift = *operation == CXBinaryOperator_Shl || *operation == CXBinaryOperator_Shr;
        Integer computation = *right_type;
        if (shift) {
            const auto written = clang_getCursorType(identity);
            const std::uint16_t int_width = computed.kind == CXType_Int || computed.kind == CXType_UInt
                                                ? static_cast<std::uint16_t>(right_type->width)
                                                : std::uint16_t{0};
            const auto promoted = promoted_type(convert_type(written), written, int_width);
            if (!promoted || !integral(*promoted))
                return false;
            computation = Integer{promoted->width, promoted->is_signed, false};
        }
        const auto left = convert(computation, at->second);
        const auto right = evaluate(children[1], bindings, budget, depth + 1);
        if (!left || !right)
            return false;
        const auto updated = binary(*operation, computation, computation, *left, *right);
        if (updated)
            value = convert(*model, *updated);
    } else if (kind == CXCursor_UnaryOperator && children.size() == 1 && !model->boolean) {
        const auto operation = clang_getCursorUnaryOperatorKind(statement);
        const bool increment = operation == CXUnaryOperator_PreInc || operation == CXUnaryOperator_PostInc;
        if (!increment && operation != CXUnaryOperator_PreDec && operation != CXUnaryOperator_PostDec)
            return false;
        // The discarded value of a postfix operation is not observed. Signed
        // out-of-range results are refused even for narrow promoted operands;
        // unsigned conversion has its exact modulo semantics.
        const auto next = exact(at->second) + (increment ? Wide{1} : Wide{-1});
        value = model->signedness
                    ? checked(*model, next)
                    : std::optional{from_bits(*model, bits(*model, at->second) +
                                                          (increment ? std::uint64_t{1} : ~std::uint64_t{0}))};
    }
    if (!value)
        return false;
    at->second = *value;
    return true;
}

// Evaluate a discarded-value expression without extending the value evaluator
// to unsequenced effects. Comma, ?: and logical operators have a specified
// evaluation order; all other effects must be one existing scalar update.
inline bool discard(CXCursor cursor, Bindings& bindings, Budget& budget, unsigned depth) {
    if (!budget.take(depth))
        return false;
    const auto kind = clang_getCursorKind(cursor);
    const auto children = bridge::children_of(cursor);
    if (kind == CXCursor_ParenExpr && children.size() == 1)
        return discard(children[0], bindings, budget, depth + 1);
    if (kind == CXCursor_ConditionalOperator && children.size() == 3) {
        const auto condition = evaluate(children[0], bindings, budget, depth + 1);
        return condition && discard(children[truth(*condition) ? 1u : 2u], bindings, budget, depth + 1);
    }
    if (kind == CXCursor_BinaryOperator && children.size() == 2) {
        const auto operation = clang_getCursorBinaryOperatorKind(cursor);
        if (operation == CXBinaryOperator_Comma)
            return discard(children[0], bindings, budget, depth + 1) &&
                   discard(children[1], bindings, budget, depth + 1);
        if (operation == CXBinaryOperator_LAnd || operation == CXBinaryOperator_LOr) {
            const auto left = evaluate(children[0], bindings, budget, depth + 1);
            if (!left)
                return false;
            const bool selected = operation == CXBinaryOperator_LAnd ? truth(*left) : !truth(*left);
            return !selected || discard(children[1], bindings, budget, depth + 1);
        }
        if (operation == CXBinaryOperator_Assign)
            return mutate(cursor, bindings, budget, depth + 1);
    }
    if (kind == CXCursor_CompoundAssignOperator)
        return mutate(cursor, bindings, budget, depth + 1);
    if (kind == CXCursor_UnaryOperator) {
        const auto op = clang_getCursorUnaryOperatorKind(cursor);
        if (op == CXUnaryOperator_PreInc || op == CXUnaryOperator_PostInc || op == CXUnaryOperator_PreDec ||
            op == CXUnaryOperator_PostDec)
            return mutate(cursor, bindings, budget, depth + 1);
    }
    return evaluate(cursor, bindings, budget, depth + 1).has_value();
}

// Resolve a switch's flat compound statement into ordered entries and label
// positions. Labels may be stacked, and a selected entry falls through into
// later entries unless it transfers control. Do not recurse into nested
// scopes when collecting labels: jumps into them are outside this model.
struct SwitchCase {
    std::optional<Index> value; // none is default
    std::size_t entry;
};
struct SwitchPlan {
    std::vector<SwitchCase> labels;
    std::vector<CXCursor> entries;
};
inline bool nested_label(CXCursor statement, Budget& budget, unsigned depth) {
    if (!budget.take(depth))
        return true;
    const auto kind = clang_getCursorKind(statement);
    if (kind == CXCursor_CaseStmt || kind == CXCursor_DefaultStmt)
        return true;
    if (kind == CXCursor_SwitchStmt)
        return false; // belongs to a different switch
    for (const auto child : bridge::children_of(statement))
        if (nested_label(child, budget, depth + 1))
            return true;
    return false;
}
inline std::optional<SwitchPlan> switch_plan(CXCursor body, Integer promoted, Budget& budget, unsigned depth) {
    if (clang_getCursorKind(body) != CXCursor_CompoundStmt)
        return std::nullopt;
    SwitchPlan plan;
    for (auto statement : bridge::children_of(body)) {
        for (unsigned nesting = depth;; ++nesting) {
            if (!budget.take(nesting))
                return std::nullopt;
            const auto kind = clang_getCursorKind(statement);
            if (kind != CXCursor_CaseStmt && kind != CXCursor_DefaultStmt)
                break;
            const auto parts = bridge::children_of(statement);
            std::optional<Index> value;
            if (kind == CXCursor_CaseStmt) {
                // A C++ case label is a converted constant expression. Do
                // not accept GNU ranges or substitute a runtime binding.
                if (parts.size() != 2 || !clang_isExpression(clang_getCursorKind(parts[0])))
                    return std::nullopt;
                const auto resolved = constant(parts[0]);
                if (!resolved)
                    return std::nullopt;
                value = convert(promoted, *resolved);
                if (!value)
                    return std::nullopt;
            } else if (parts.size() != 1)
                return std::nullopt;
            if (std::ranges::any_of(plan.labels, [&](const SwitchCase& old) { return old.value == value; }))
                return std::nullopt;
            plan.labels.push_back(SwitchCase{value, plan.entries.size()});
            statement = parts.back();
        }
        if (nested_label(statement, budget, depth + 1))
            return std::nullopt;
        plan.entries.push_back(statement);
    }
    return plan;
}

inline StatementResult execute(CXCursor statement, Bindings& bindings, Budget& budget, unsigned depth,
                               unsigned loops = 0, unsigned switches = 0) {
    if (!budget.take(depth))
        return std::unexpected(false);
    const auto kind = clang_getCursorKind(statement);
    const auto children = bridge::children_of(statement);
    const auto scoped = [&](CXCursor child, unsigned nesting) -> StatementResult {
        BindingScope scope{bindings};
        return execute(child, bindings, budget, depth + 1, nesting, switches);
    };
    if (kind == CXCursor_CompoundStmt) {
        BindingScope scope{bindings};
        for (const auto child : children) {
            auto flow = execute(child, bindings, budget, depth + 1, loops, switches);
            if (!flow || flow->transfer != Transfer::Normal)
                return flow;
        }
        return Flow{};
    }
    if (kind == CXCursor_ReturnStmt) {
        if (children.size() != 1 || !clang_isExpression(clang_getCursorKind(children[0])))
            return std::unexpected(false);
        auto value = evaluate(children[0], bindings, budget, depth + 1);
        if (!value)
            return std::unexpected(false);
        return Flow{Transfer::Return, value};
    }
    if (kind == CXCursor_DeclStmt || kind == CXCursor_VarDecl) {
        const auto declarations =
            kind == CXCursor_DeclStmt ? std::span<const CXCursor>(children) : std::span<const CXCursor>(&statement, 1);
        if (declarations.empty())
            return std::unexpected(false);
        for (const auto declaration : declarations) {
            if (!budget.take(depth + 1) || clang_getCursorKind(declaration) != CXCursor_VarDecl ||
                !scalar_local(declaration, false))
                return std::unexpected(false);
            const auto model = type(declaration);
            const auto initializer = clang_Cursor_getVarDeclInitializer(declaration);
            if (!model || clang_Cursor_isNull(initializer))
                return std::unexpected(false);
            auto value = evaluate(initializer, bindings, budget, depth + 1);
            if (!value)
                return std::unexpected(false);
            value = convert(*model, *value);
            if (!value)
                return std::unexpected(false);
            const auto identity = clang_getCanonicalCursor(declaration);
            if (std::ranges::any_of(bindings,
                                    [&](const auto& bound) { return clang_equalCursors(identity, bound.first) != 0; }))
                return std::unexpected(false);
            bindings.emplace_back(identity, *value);
        }
        return Flow{};
    }
    if (kind == CXCursor_BreakStmt || kind == CXCursor_ContinueStmt) {
        if (!children.empty() || (kind == CXCursor_ContinueStmt ? loops == 0 : loops == 0 && switches == 0))
            return std::unexpected(false);
        return Flow{kind == CXCursor_BreakStmt ? Transfer::Break : Transfer::Continue, std::nullopt};
    }
    const auto initialize = [&](CXCursor declaration) {
        auto flow = execute(declaration, bindings, budget, depth + 1, loops, switches);
        return flow && flow->transfer == Transfer::Normal;
    };
    if (kind == CXCursor_IfStmt || kind == CXCursor_SwitchStmt) {
        // Use the same physical header boundaries as body lowering. Two
        // leading expressions can be an initializer and a condition just
        // as easily as a condition and the first arm.
        BindingScope header_scope{bindings};
        const auto head = selection_head(statement);
        if (!head || head->immediate || children.empty() ||
            !stands_at(start_of(children.front()), head->file, head->first))
            return std::unexpected(false);
        std::size_t test = 0;
        if (head->separator && before(start_of(children.front()), head->file, *head->separator)) {
            if (!initialize(children.front()))
                return std::unexpected(false);
            ++test;
        }
        if (test < children.size() && clang_getCursorKind(children[test]) == CXCursor_VarDecl) {
            if (!initialize(children[test]))
                return std::unexpected(false);
            ++test;
        }
        if (test + 1 >= children.size() || !clang_isExpression(clang_getCursorKind(children[test])) ||
            !before(start_of(children[test]), head->file, head->close) ||
            before(start_of(children[test + 1]), head->file, head->close))
            return std::unexpected(false);
        const auto selected = evaluate(children[test], bindings, budget, depth + 1);
        if (!selected)
            return std::unexpected(false);
        const auto arms = std::span(children).subspan(test + 1);
        if (kind == CXCursor_IfStmt) {
            if (arms.size() > 2)
                return std::unexpected(false);
            if (!truth(*selected) && arms.size() == 1)
                return Flow{};
            return scoped(arms[truth(*selected) ? 0u : 1u], loops);
        }
        const auto promoted = type(children[test]);
        if (arms.size() != 1 || !promoted || promoted->boolean ||
            promoted_before_arithmetic(clang_getCursorType(children[test])))
            return std::unexpected(false);
        auto plan = switch_plan(arms.front(), *promoted, budget, depth + 1);
        if (!plan)
            return std::unexpected(false);
        std::optional<std::size_t> first, fallback;
        for (const auto& label : plan->labels) {
            if (!label.value)
                fallback = label.entry;
            else if (*label.value == *selected)
                first = label.entry;
        }
        if (!first)
            first = fallback;
        if (!first)
            return Flow{};
        // Do not jump past a declaration into the flat switch scope. This
        // conservative restriction also excludes indeterminate local state.
        for (std::size_t i = 0; i < *first; ++i)
            if (clang_getCursorKind(plan->entries[i]) == CXCursor_DeclStmt)
                return std::unexpected(false);
        BindingScope scope{bindings};
        for (std::size_t i = *first; i < plan->entries.size(); ++i) {
            auto flow = execute(plan->entries[i], bindings, budget, depth + 1, loops, switches + 1);
            if (!flow)
                return flow;
            if (flow->transfer == Transfer::Break)
                return Flow{};
            if (flow->transfer != Transfer::Normal)
                return flow;
        }
        return Flow{};
    }
    if (kind == CXCursor_WhileStmt || kind == CXCursor_DoStmt || kind == CXCursor_ForStmt) {
        BindingScope scope{bindings};
        CXCursor condition = clang_getNullCursor();
        std::optional<CXCursor> variable;
        CXCursor body = clang_getNullCursor();
        CXCursor step = clang_getNullCursor();
        const bool post_test = kind == CXCursor_DoStmt;
        if (kind == CXCursor_ForStmt) {
            const auto parts = for_parts(statement);
            if (!parts || (parts->variable && !parts->condition) ||
                (parts->initialization && !initialize(*parts->initialization)))
                return std::unexpected(false);
            variable = parts->variable;
            condition = parts->condition.value_or(clang_getNullCursor());
            step = parts->increment.value_or(clang_getNullCursor());
            body = parts->body;
        } else {
            if (!post_test && children.size() == 3 && clang_getCursorKind(children[0]) == CXCursor_VarDecl)
                variable = children[0];
            else if (children.size() != 2)
                return std::unexpected(false);
            condition = children[post_test || variable ? 1 : 0];
            body = post_test ? children.front() : children.back();
        }
        if ((!clang_Cursor_isNull(condition) && !clang_isExpression(clang_getCursorKind(condition))) ||
            (!clang_Cursor_isNull(step) && !clang_isExpression(clang_getCursorKind(step))))
            return std::unexpected(false);
        bool first = true;
        for (;;) {
            // Each iteration spends from the same budget as recursion. A
            // loop which never returns cannot produce an index value.
            if (!budget.take(depth))
                return std::unexpected(false);
            // The condition declaration lives through the increment and
            // is initialized afresh even on a continue edge.
            BindingScope iteration{bindings};
            if (variable && !initialize(*variable))
                return std::unexpected(false);
            if ((!post_test || !first) && !clang_Cursor_isNull(condition)) {
                auto test = evaluate(condition, bindings, budget, depth + 1);
                if (!test)
                    return std::unexpected(false);
                if (!truth(*test))
                    return Flow{};
            }
            first = false;
            auto flow = scoped(body, loops + 1);
            if (!flow || flow->transfer == Transfer::Return)
                return flow;
            if (flow->transfer == Transfer::Break)
                return Flow{};
            if (!clang_Cursor_isNull(step) && !discard(step, bindings, budget, depth + 1))
                return std::unexpected(false);
        }
    }
    if (kind == CXCursor_NullStmt && children.empty())
        return Flow{};
    if (clang_isExpression(kind) && discard(statement, bindings, budget, depth + 1))
        return Flow{};
    return std::unexpected(false);
}

// What a conversion, an operator or a selection computes exactly from its
// operands, each of which `value_of` gives, where C++ defines it.
// An operand C++ does not evaluate is never asked for.
template <class Operand> std::optional<Index> operation(CXCursor cursor, Integer result, const Operand& value_of) {
    const auto kind = clang_getCursorKind(cursor);
    const auto children = bridge::children_of(cursor);
    const auto read = [&](std::size_t i) {
        return value_of(children[i]);
    };
    // Both substituted indices and ordinary scalar constants use the
    // initializer's resolved conversion ([dcl.init.list]).
    if (kind == CXCursor_InitListExpr) {
        if (children.empty())
            return Index{};
        if (children.size() != 1)
            return std::nullopt;
        const auto value = read(0);
        return value ? convert(result, *value) : std::nullopt;
    }
    // SPEC: EXPR-031. What Clang exposes no kind of has the value of what it
    // holds only where it is an implicit node around it.
    if (kind == CXCursor_ParenExpr || kind == CXCursor_UnexposedExpr) {
        const auto operand = bridge::enclosed_operand(cursor);
        const auto value = operand ? value_of(*operand) : std::nullopt;
        return value ? convert(result, *value) : std::nullopt;
    }
    if (kind == CXCursor_CXXStaticCastExpr || kind == CXCursor_CStyleCastExpr ||
        kind == CXCursor_CXXFunctionalCastExpr) {
        // The trailing list is the complete operand of a braced scalar cast,
        // whatever names its type, as in Slot<N>{value}. Evaluate that list,
        // including its conversion.
        if (kind == CXCursor_CXXFunctionalCastExpr && !children.empty() &&
            clang_getCursorKind(children.back()) == CXCursor_InitListExpr &&
            clang_equalTypes(clang_getCanonicalType(clang_getCursorType(children.back())),
                             clang_getCanonicalType(clang_getCursorType(cursor)))) {
            const auto value = value_of(children.back());
            return value ? convert(result, *value) : std::nullopt;
        }
        // A cast can contain a TypeRef as well as an expression. Read exactly
        // one expression operand and refuse all other shapes.
        std::optional<std::size_t> operand;
        for (std::size_t i = 0; i < children.size(); ++i) {
            if (clang_isExpression(clang_getCursorKind(children[i]))) {
                if (operand)
                    return std::nullopt;
                operand = i;
            } else if (clang_getCursorKind(children[i]) != CXCursor_TypeRef &&
                       clang_getCursorKind(children[i]) != CXCursor_NamespaceRef)
                return std::nullopt;
        }
        if (!operand)
            return std::nullopt;
        const auto value = read(*operand);
        return value ? convert(result, *value) : std::nullopt;
    }
    if (kind == CXCursor_ConditionalOperator && children.size() == 3) {
        const auto condition = read(0);
        if (!condition)
            return std::nullopt;
        const auto selected = read(truth(*condition) ? 1u : 2u);
        return selected ? convert(result, *selected) : std::nullopt;
    }
    if (kind == CXCursor_UnaryOperator && children.size() == 1) {
        auto value = read(0);
        if (!value)
            return std::nullopt;
        const auto op = clang_getCursorUnaryOperatorKind(cursor);
        if (op != CXUnaryOperator_LNot)
            value = convert(result, *value);
        return value ? unary(op, result, *value) : std::nullopt;
    }
    if (kind != CXCursor_BinaryOperator || children.size() != 2)
        return std::nullopt;
    const auto op = clang_getCursorBinaryOperatorKind(cursor);
    auto left = read(0);
    if (!left)
        return std::nullopt;
    // Do not evaluate an unselected operand, including a zero divisor.
    if (op == CXBinaryOperator_LAnd && !truth(*left))
        return result.boolean ? std::optional{Index::from_unsigned(0)} : std::nullopt;
    if (op == CXBinaryOperator_LOr && truth(*left))
        return result.boolean ? std::optional{Index::from_unsigned(1)} : std::nullopt;
    auto right = read(1);
    const auto a = type(children[0]);
    const auto b = type(children[1]);
    if (!right || !a || !b)
        return std::nullopt;
    if (op == CXBinaryOperator_LAnd || op == CXBinaryOperator_LOr)
        return binary(op, result, *a, *left, *right);
    if (op == CXBinaryOperator_Shl || op == CXBinaryOperator_Shr) {
        left = convert(result, *left);
        return left ? binary(op, result, result, *left, *right) : std::nullopt;
    }
    if (result.boolean) {
        // Clang must expose the common promoted type for comparisons. Do
        // not guess a usual arithmetic conversion from mixed source types.
        if (!same(*a, *b))
            return std::nullopt;
        return binary(op, result, *a, *left, *right);
    }
    left = convert(result, *left);
    right = convert(result, *right);
    return left && right ? binary(op, result, result, *left, *right) : std::nullopt;
}

inline std::optional<Index> evaluate(CXCursor cursor, const Bindings& bindings, Budget& budget, unsigned depth = 0) {
    if (!budget.take(depth))
        return std::nullopt;
    const auto cursor_kind = clang_getCursorKind(cursor);
    if (cursor_kind == CXCursor_CompoundAssignOperator || cursor_kind == CXCursor_CXXNewExpr ||
        cursor_kind == CXCursor_CXXDeleteExpr || cursor_kind == CXCursor_CXXThrowExpr)
        return std::nullopt;
    if (cursor_kind == CXCursor_BinaryOperator &&
        (clang_getCursorBinaryOperatorKind(cursor) == CXBinaryOperator_Assign ||
         clang_getCursorBinaryOperatorKind(cursor) == CXBinaryOperator_Comma))
        return std::nullopt;
    if (cursor_kind == CXCursor_UnaryOperator) {
        const auto operation = clang_getCursorUnaryOperatorKind(cursor);
        if (operation == CXUnaryOperator_PreInc || operation == CXUnaryOperator_PreDec ||
            operation == CXUnaryOperator_PostInc || operation == CXUnaryOperator_PostDec)
            return std::nullopt;
    }
    Budget dependencies;
    if (!reads_binding(cursor, bindings, dependencies)) {
        // Clang's evaluator is not a proof that a mutable runtime read is a
        // constant expression. Inside a substituted expression only fold
        // atomic literals, enum constants and immutable integral declarations.
        // All arithmetic/calls/control flow below follow their explicit rules.
        const auto referenced = clang_getCursorReferenced(cursor);
        const auto declaration_kind = clang_getCursorKind(referenced);
        const auto declared_type = clang_getCanonicalType(clang_getCursorType(referenced));
        const auto owner = clang_getCursorSemanticParent(referenced);
        const auto owner_kind = clang_getCursorKind(owner);
        const bool nonlocal = owner_kind == CXCursor_TranslationUnit || owner_kind == CXCursor_Namespace ||
                              owner_kind == CXCursor_StructDecl || owner_kind == CXCursor_ClassDecl ||
                              owner_kind == CXCursor_UnionDecl;
        // An unbound local (including a const local belonging to another
        // invocation) cannot be recovered by asking Clang to fold its original
        // declaration. Locals in this invocation must be in bindings.
        const bool immutable =
            cursor_kind == CXCursor_DeclRefExpr &&
            (declaration_kind == CXCursor_EnumConstantDecl ||
             (declaration_kind == CXCursor_VarDecl && nonlocal && clang_isConstQualifiedType(declared_type) &&
              !clang_isVolatileQualifiedType(declared_type) && clang_getCursorTLSKind(referenced) == CXTLS_None));
        if (cursor_kind == CXCursor_IntegerLiteral || cursor_kind == CXCursor_CharacterLiteral ||
            cursor_kind == CXCursor_CXXBoolLiteralExpr || cursor_kind == CXCursor_UnaryExpr || immutable) {
            if (auto independent = constant(cursor))
                return independent;
        }
    }
    const auto result = type(cursor);
    if (!result || clang_isVolatileQualifiedType(clang_getCursorType(cursor)))
        return std::nullopt;
    const auto kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_DeclRefExpr) {
        const auto declaration = clang_getCanonicalCursor(clang_getCursorReferenced(cursor));
        const auto bound = std::ranges::find_if(
            bindings, [&](const auto& entry) { return clang_equalCursors(declaration, entry.first) != 0; });
        // Never read a mutable runtime value or infer an index from its name.
        if (bound == bindings.end())
            return std::nullopt;
        return checked(*result, exact(bound->second));
    }
    if (kind == CXCursor_CallExpr) {
        const auto function = clang_getCursorReferenced(cursor);
        const auto definition = clang_getCursorDefinition(function);
        if (budget.scope && !budget.scope->guarded.empty() && budget.scope->guarded.contains(symbol_of(function))) {
            budget.guarded_call = true;
            return std::nullopt;
        }
        if (clang_Cursor_isNull(definition) || !constant_callable(definition))
            return std::nullopt;
        // Unlike a direct free call, a static method may have an evaluated
        // object expression. Do not silently drop it during substitution.
        if (clang_getCursorKind(definition) == CXCursor_CXXMethod && !static_call_without_receiver(cursor, function))
            return std::nullopt;
        const int count = clang_Cursor_getNumArguments(cursor);
        if (count < 0 || count > 32 || count != clang_Cursor_getNumArguments(definition))
            return std::nullopt;
        const auto body = constant_body(definition);
        if (!body)
            return std::nullopt;
        Bindings local;
        local.reserve(static_cast<std::size_t>(count));
        for (int i = 0; i < count; ++i) {
            const auto parameter = clang_Cursor_getArgument(definition, static_cast<unsigned>(i));
            const auto argument = clang_Cursor_getArgument(cursor, static_cast<unsigned>(i));
            const auto parameter_type = clang_getCanonicalType(clang_getCursorType(parameter));
            if (parameter_type.kind == CXType_LValueReference || parameter_type.kind == CXType_RValueReference ||
                clang_isVolatileQualifiedType(parameter_type))
                return std::nullopt;
            const auto t = type(parameter);
            const auto value = evaluate(argument, bindings, budget, depth + 1);
            if (!t || !value)
                return std::nullopt;
            const auto converted = convert(*t, *value);
            if (!converted)
                return std::nullopt;
            local.emplace_back(clang_getCanonicalCursor(parameter), *converted);
        }
        // Share the original evaluation budget across nested constexpr calls.
        // Recursive constexpr functions therefore fail closed at exhaustion.
        auto flow = execute(*body, local, budget, depth + 1);
        if (!flow || flow->transfer != Transfer::Return || !flow->value)
            return std::nullopt;
        return convert(*result, *flow->value);
    }
    return operation(cursor, *result, [&](CXCursor operand) { return evaluate(operand, bindings, budget, depth + 1); });
}

} // namespace cppl::clangbridge::detail::refinement_indices
