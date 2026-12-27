#include "closures.hpp"

#include "access.hpp"
#include "aggregate_values.hpp"
#include "call_objects.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/storage.hpp"
#include "nested_effects.hpp"
#include "places.hpp"
#include "statements.hpp"

#include <algorithm>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// Lambdas in a verified body (SPEC.md EXPR-029, F.13, CONSTRUCT-078). A
// lambda's call is an ordinary member call whose callee is the lambda's body,
// so a call this implementation follows is one whose body it can lower where
// the call stands: that of a closure local the body creates from a lambda
// expression and only ever calls, or of a lambda called where it is written.
// What a lambda captures is read from Clang's resolution of it and, for how
// each variable is captured, from the capture list as written, which libclang
// does not otherwise report.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::strip_parens;
using bridge::take;

// Whether `inner` is written inside the text of `outer`. A declaration an
// instantiation makes keeps the location of the one it instantiates.
bool written_inside(CXCursor inner, CXCursor outer) {
    const CXSourceRange extent = clang_getCursorExtent(outer);
    CXFile file = nullptr;
    CXFile declared = nullptr;
    unsigned begin = 0;
    unsigned end = 0;
    unsigned at = 0;
    clang_getSpellingLocation(clang_getRangeStart(extent), &file, nullptr, nullptr, &begin);
    clang_getSpellingLocation(clang_getRangeEnd(extent), nullptr, nullptr, nullptr, &end);
    clang_getSpellingLocation(clang_getCursorLocation(inner), &declared, nullptr, nullptr, &at);
    return file != nullptr && declared != nullptr && clang_File_isEqual(file, declared) != 0 && at >= begin && at < end;
}

namespace {

// Calls of lambdas inside lambdas' bodies nest, and nothing else bounds how
// deeply a body's instantiations are followed.
constexpr unsigned kMaxLambdaNesting = 16;

unsigned offset_of(CXSourceLocation location) {
    unsigned offset = 0;
    clang_getSpellingLocation(location, nullptr, nullptr, nullptr, &offset);
    return offset;
}

std::string line_of(CXCursor cursor) {
    return "line " + std::to_string(presumed_location(clang_getCursorLocation(cursor)).line);
}

// One capture of a capture list as written, `&x`, `x`, `=`, `n = e`: its
// tokens and where the first stands.
struct CaptureItem {
    std::vector<std::string> spelled;
    unsigned offset = 0;
};

// The capture list `[...]` a lambda expression opens with, capture by
// capture, split at the commas between them.
std::optional<std::vector<CaptureItem>> capture_items(CXCursor lambda) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(lambda);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(lambda), &tokens, &count);
    struct Release {
        CXTranslationUnit unit;
        CXToken* tokens;
        unsigned count;
        ~Release() {
            clang_disposeTokens(unit, tokens, count);
        }
    } release{unit, tokens, count};
    const auto spelling = [&](unsigned index) {
        return take(clang_getTokenSpelling(unit, tokens[index]));
    };
    if (count == 0 || spelling(0) != "[") {
        return std::nullopt;
    }
    std::vector<CaptureItem> items;
    CaptureItem item;
    int depth = 0;
    for (unsigned index = 1; index < count; ++index) {
        const std::string token = spelling(index);
        if (depth == 0 && (token == "]" || token == ",")) {
            if (!item.spelled.empty()) {
                items.push_back(std::move(item));
            } else if (token == ",") {
                return std::nullopt;
            }
            item = CaptureItem{};
            if (token == "]") {
                return items;
            }
            continue;
        }
        if (token == "(" || token == "[" || token == "{") {
            ++depth;
        } else if (token == ")" || token == "]" || token == "}") {
            --depth;
        }
        if (item.spelled.empty()) {
            item.offset = offset_of(clang_getTokenLocation(unit, tokens[index]));
        }
        item.spelled.push_back(token);
    }
    return std::nullopt;
}

// Whether `expression` may do anything but compute a value: an assignment, an
// update, a call, a lambda, a comma, `new`, `delete` or `throw`.
bool acts(CXCursor expression, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return true;
    }
    switch (clang_getCursorKind(expression)) {
        // A copy or a move C++ defines memberwise is the value it copies.
        case CXCursor_CallExpr:
            if (const CXCursor copied = aggregates::copied_value(expression);
                clang_equalCursors(copied, expression) == 0) {
                return acts(copied, depth + 1);
            }
            return true;
        case CXCursor_CompoundAssignOperator:
        case CXCursor_LambdaExpr:
        case CXCursor_CXXNewExpr:
        case CXCursor_CXXDeleteExpr:
        case CXCursor_CXXThrowExpr:
        case CXCursor_StmtExpr:
            return true;
        case CXCursor_BinaryOperator: {
            const CXBinaryOperatorKind op = clang_getCursorBinaryOperatorKind(expression);
            if (op == CXBinaryOperator_Assign || op == CXBinaryOperator_Comma) {
                return true;
            }
            break;
        }
        case CXCursor_UnaryOperator: {
            const CXUnaryOperatorKind op = clang_getCursorUnaryOperatorKind(expression);
            if (op == CXUnaryOperator_PreInc || op == CXUnaryOperator_PostInc || op == CXUnaryOperator_PreDec ||
                op == CXUnaryOperator_PostDec) {
                return true;
            }
            break;
        }
        default:
            break;
    }
    return std::ranges::any_of(children_of(expression), [depth](CXCursor child) { return acts(child, depth + 1); });
}

// Whether `expression` does nothing but name storage that no value selects: a
// variable, the object `this` points to, or a member or an element at a
// constant index of one.
bool names_storage(CXCursor expression, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return false;
    }
    const std::vector<CXCursor> children = children_of(expression);
    switch (clang_getCursorKind(expression)) {
        case CXCursor_DeclRefExpr:
        case CXCursor_CXXThisExpr:
            return true;
        case CXCursor_MemberRefExpr:
            // A member named without an object is `this`'s.
            return children.empty() || (children.size() == 1 && names_storage(children.front(), depth + 1));
        case CXCursor_ParenExpr:
        case CXCursor_UnexposedExpr: {
            const std::optional<CXCursor> inner = bridge::enclosed_operand(expression);
            return inner.has_value() && names_storage(*inner, depth + 1);
        }
        case CXCursor_ArraySubscriptExpr:
            return children.size() == 2 && constant_index_of(children.back()).has_value() &&
                   names_storage(children.front(), depth + 1);
        case CXCursor_UnaryOperator:
            return clang_getCursorUnaryOperatorKind(expression) == CXUnaryOperator_Deref && children.size() == 1 &&
                   this_record(children.front()).has_value();
        default:
            return false;
    }
}

// The statement inside a lambda's body that this implementation does not
// lower where the lambda is called, if there is one; a lambda written inside
// it is checked where it is called.
std::optional<std::string> unmodeled_statement_in(CXCursor cursor, const std::string& prefix, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return "statements nested too deeply to follow";
    }
    switch (clang_getCursorKind(cursor)) {
        case CXCursor_LambdaExpr:
            return std::nullopt;
        case CXCursor_GotoStmt:
        case CXCursor_IndirectGotoStmt:
        case CXCursor_LabelStmt:
            return "a 'goto' or a label";
        case CXCursor_CXXTryStmt:
        case CXCursor_CXXThrowExpr:
            return "a 'throw' or a 'try'";
        case CXCursor_GCCAsmStmt:
        case CXCursor_MSAsmStmt:
            return "inline assembly";
        case CXCursor_VarDecl: {
            // A loop's clauses are read with the loop they stand in (loops.cpp).
            const std::string name = take(clang_getCursorSpelling(cursor));
            if (!prefix.empty() && name.starts_with(prefix) && !name.starts_with(prefix + "invariant_") &&
                !name.starts_with(prefix + "measure_")) {
                return "a ghost declaration, an unsafe block or a path marker";
            }
            break;
        }
        default:
            break;
    }
    for (const CXCursor child : children_of(cursor)) {
        if (std::optional<std::string> found = unmodeled_statement_in(child, prefix, depth + 1)) {
            return found;
        }
    }
    return std::nullopt;
}

bool is_reference(CXCursor variable) {
    const CXTypeKind kind = clang_getCanonicalType(clang_getCursorType(variable)).kind;
    return kind == CXType_LValueReference || kind == CXType_RValueReference;
}

bool same_declaration(CXCursor lhs, CXCursor rhs) {
    return clang_equalCursors(clang_getCanonicalCursor(lhs), clang_getCanonicalCursor(rhs)) != 0;
}

// The closure class a lambda expression creates an object of.
CXCursor closure_class(CXCursor lambda) {
    return clang_getCanonicalCursor(clang_getTypeDeclaration(clang_getCanonicalType(clang_getCursorType(lambda))));
}

// Whether `captures` declares `variable` as a reference, `&r = e`: a name of
// what `e` names, which is declared outside the lambda.
bool refers_outside(const Captures& captures, CXCursor variable) {
    return is_reference(variable) && std::ranges::any_of(captures.initialized, [&](CXCursor initialized) {
               return same_declaration(initialized, variable);
           });
}

// The expression a closure's copy is made from, under the conversions and the
// constructor of its class that copy it; null where none is found.
CXCursor copied_expression(CXCursor copy) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        const CXCursorKind kind = clang_getCursorKind(copy);
        if (kind == CXCursor_CallExpr) {
            // An object of class type is copied by a constructor of its class.
            if (clang_getCursorKind(clang_getCursorReferenced(copy)) != CXCursor_Constructor ||
                clang_Cursor_getNumArguments(copy) < 1) {
                return clang_getNullCursor();
            }
            copy = clang_Cursor_getArgument(copy, 0);
            continue;
        }
        const std::optional<CXCursor> inner = bridge::enclosed_operand(copy);
        if (!inner.has_value()) {
            return kind == CXCursor_UnexposedExpr ? clang_getNullCursor() : copy;
        }
        copy = *inner;
    }
    return clang_getNullCursor();
}

// The class of the object `*this` that `copy`, an expression of a lambda's
// captures, copies, if it copies one.
std::optional<CXCursor> copied_object(CXCursor copy) {
    const CXCursor copied = copied_expression(copy);
    if (clang_getCursorKind(copied) != CXCursor_UnaryOperator ||
        clang_getCursorUnaryOperatorKind(copied) != CXUnaryOperator_Deref) {
        return std::nullopt;
    }
    const std::vector<CXCursor> operand = children_of(copied);
    return operand.size() == 1 ? this_record(operand.front()) : std::nullopt;
}

void collect_instantiated(CXCursor root, std::vector<CXCursor>& found, unsigned depth) {
    if (depth > kMaxLambdaNesting) {
        return;
    }
    struct Scan {
        std::vector<CXCursor>* found;
        std::vector<CXCursor> fresh;
    } scan{&found, {}};
    clang_visitChildren(
        root,
        [](CXCursor cursor, CXCursor, CXClientData data) {
            auto& state = *static_cast<Scan*>(data);
            if (const std::optional<ClosureCall> call = closure_call(cursor)) {
                const CXCursor specialized = clang_getSpecializedCursorTemplate(call->call_operator);
                const CXCursor body = body_of(call->call_operator);
                const bool known = std::ranges::any_of(
                    *state.found, [&](CXCursor seen) { return clang_equalCursors(seen, body) != 0; });
                if (clang_Cursor_isNull(specialized) == 0 && clang_Cursor_isNull(body) == 0 && !known) {
                    state.found->push_back(body);
                    state.fresh.push_back(body);
                }
            }
            return CXChildVisit_Recurse;
        },
        &scan);
    for (const CXCursor body : scan.fresh) {
        collect_instantiated(body, found, depth + 1);
    }
}

struct ReachScan {
    const ClosureCall* call = nullptr;
    const Captures* captures = nullptr;
    ClosureReach reach;
};

// What one expression of a lambda's body adds to what the body may reach, and
// then each inside it.
CXChildVisitResult reach_into(CXCursor cursor, CXCursor parent, CXClientData data) {
    auto& state = *static_cast<ReachScan*>(data);
    const std::vector<CXCursor> children = children_of(cursor);
    switch (clang_getCursorKind(cursor)) {
        case CXCursor_CallExpr:
        case CXCursor_CXXNewExpr:
        case CXCursor_CXXDeleteExpr:
        case CXCursor_CXXThisExpr:
            state.reach.unnamed = true;
            break;
        case CXCursor_UnaryOperator:
            state.reach.unnamed =
                state.reach.unnamed || clang_getCursorUnaryOperatorKind(cursor) == CXUnaryOperator_Deref;
            break;
        case CXCursor_MemberRefExpr: {
            const auto base = std::ranges::find_if(
                children, [](CXCursor child) { return clang_isExpression(clang_getCursorKind(child)) != 0; });
            state.reach.unnamed = state.reach.unnamed || base == children.end() ||
                                  clang_getCanonicalType(clang_getCursorType(*base)).kind == CXType_Pointer;
            break;
        }
        case CXCursor_ArraySubscriptExpr:
            state.reach.unnamed = state.reach.unnamed || children.empty() ||
                                  clang_getCanonicalType(clang_getCursorType(strip_parens(children.front()))).kind !=
                                      CXType_ConstantArray;
            break;
        case CXCursor_VariableRef:
            // What a lambda inside this one binds its own captures to.
            if (const CXCursor bound = capture_initializer(cursor, parent); clang_Cursor_isNull(bound) == 0) {
                reach_into(bound, cursor, data);
                clang_visitChildren(bound, reach_into, data);
            }
            break;
        case CXCursor_DeclRefExpr: {
            const CXCursor declaration = clang_getCursorReferenced(cursor);
            const CXCursorKind declared = clang_getCursorKind(declaration);
            const bool variable =
                declared == CXCursor_ParmDecl ||
                (declared == CXCursor_VarDecl && clang_Cursor_hasVarDeclGlobalStorage(declaration) == 0);
            const auto same = [&](CXCursor other) {
                return same_declaration(other, declaration);
            };
            const bool outside =
                !written_inside(declaration, state.call->lambda) || refers_outside(*state.captures, declaration);
            if (variable && outside &&
                std::ranges::none_of(state.captures->copied,
                                     [&](const CapturedCopy& copied) { return same(copied.name); }) &&
                std::ranges::none_of(state.reach.named, same)) {
                state.reach.named.push_back(declaration);
            }
            break;
        }
        default:
            break;
    }
    return CXChildVisit_Recurse;
}

} // namespace

CXCursor captured_name(CXCursor copy) {
    const CXCursor copied = copied_expression(copy);
    return clang_getCursorKind(copied) == CXCursor_DeclRefExpr ? clang_getCursorReferenced(copied)
                                                               : clang_getNullCursor();
}

CXCursor capture_initializer(CXCursor capture, CXCursor lambda) {
    if (clang_getCursorKind(capture) != CXCursor_VariableRef || clang_getCursorKind(lambda) != CXCursor_LambdaExpr) {
        return clang_getNullCursor();
    }
    const CXCursor variable = clang_getCursorReferenced(capture);
    return clang_getCursorKind(variable) == CXCursor_VarDecl && written_inside(variable, lambda)
               ? clang_Cursor_getVarDeclInitializer(variable)
               : clang_getNullCursor();
}

std::optional<CXCursor> capture_update(CXCursor initializer) {
    const auto step = strip_parens(initializer);
    if (clang_getCursorKind(step) != CXCursor_UnaryOperator || effect_of(step) == Effect::None)
        return std::nullopt;
    const auto operands = children_of(step);
    if (operands.size() != 1 || clang_getCursorKind(strip_parens(operands.front())) != CXCursor_DeclRefExpr)
        return std::nullopt;
    return step;
}

namespace {

// EXPR-029. Only a direct binding of a local lvalue to the identical
// closure type is transparent. There is no conversion, temporary or
// expression to evaluate at the binding site.
std::optional<CXCursor> alias_operand(CXCursor declaration) {
    if (clang_getCursorKind(declaration) != CXCursor_VarDecl || clang_Cursor_hasVarDeclGlobalStorage(declaration) != 0)
        return std::nullopt;
    const auto type = clang_getCanonicalType(clang_getCursorType(declaration));
    if (type.kind != CXType_LValueReference)
        return std::nullopt;
    const auto referred = clang_getCanonicalType(clang_getPointeeType(type));
    if (referred.kind != CXType_Record || clang_isVolatileQualifiedType(referred))
        return std::nullopt;
    const auto operand = strip_parens(clang_Cursor_getVarDeclInitializer(declaration));
    const auto source = clang_getCursorReferenced(operand);
    if (clang_getCursorKind(operand) != CXCursor_DeclRefExpr || clang_getCursorKind(source) != CXCursor_VarDecl ||
        clang_Cursor_hasVarDeclGlobalStorage(source) != 0 || same_declaration(source, declaration))
        return std::nullopt;
    const auto value = clang_getCanonicalType(clang_getCursorType(operand));
    if (clang_isVolatileQualifiedType(value) ||
        !clang_equalTypes(clang_getUnqualifiedType(referred), clang_getUnqualifiedType(value)))
        return std::nullopt;
    return operand;
}

// Clang passes the closure as argument zero for f(args), and exposes
// the same receiver on a member access for f.operator()(args).
std::optional<CXCursor> named_receiver(CXCursor call, CXCursor callee) {
    if (take(clang_getCursorSpelling(callee)) != "operator()")
        return std::nullopt;
    const auto children = children_of(call);
    if (children.empty() || clang_getCursorKind(children.front()) != CXCursor_MemberRefExpr ||
        !same_declaration(clang_getCursorReferenced(children.front()), callee))
        return std::nullopt;
    return accessed_object(children.front());
}

} // namespace

CXCursor closure_owner(CXCursor declaration) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        const auto operand = alias_operand(declaration);
        if (!operand)
            return declaration;
        declaration = clang_getCursorReferenced(*operand);
    }
    return clang_getNullCursor();
}

std::optional<CXCursor> local_copy_operand(CXCursor declaration) {
    if (clang_getCursorKind(declaration) != CXCursor_VarDecl ||
        clang_Cursor_hasVarDeclGlobalStorage(declaration) != 0) {
        return std::nullopt;
    }
    const CXCursor initializer = strip_parens(clang_Cursor_getVarDeclInitializer(declaration));
    const CXCursor constructor = clang_getCursorReferenced(initializer);
    if (clang_getCursorKind(initializer) != CXCursor_CallExpr || clang_Cursor_getNumArguments(initializer) != 1 ||
        clang_getCursorKind(constructor) != CXCursor_Constructor ||
        clang_CXXConstructor_isCopyConstructor(constructor) == 0) {
        return std::nullopt;
    }
    const CXCursor operand = strip_parens(clang_Cursor_getArgument(initializer, 0));
    const CXCursor source = clang_getCursorReferenced(operand);
    const auto type = [](CXCursor variable) {
        return clang_getUnqualifiedType(clang_getCanonicalType(clang_getCursorType(variable)));
    };
    if (clang_getCursorKind(operand) != CXCursor_DeclRefExpr || clang_getCursorKind(source) != CXCursor_VarDecl ||
        clang_Cursor_hasVarDeclGlobalStorage(source) != 0 || type(declaration).kind != CXType_Record ||
        clang_equalTypes(type(declaration), type(closure_owner(source))) == 0) {
        return std::nullopt;
    }
    return operand;
}

std::optional<CXCursor> closure_lambda(CXCursor declaration) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        if (clang_getCursorKind(declaration) != CXCursor_VarDecl) {
            break;
        }
        if (const auto alias = alias_operand(declaration)) {
            declaration = clang_getCursorReferenced(*alias);
            continue;
        }
        const CXType type = clang_getUnqualifiedType(clang_getCanonicalType(clang_getCursorType(declaration)));
        if (type.kind != CXType_Record) {
            break;
        }
        const CXCursor initializer = strip_parens(clang_Cursor_getVarDeclInitializer(declaration));
        if (clang_getCursorKind(initializer) == CXCursor_LambdaExpr &&
            clang_equalTypes(type, clang_getCanonicalType(clang_getCursorType(initializer))) != 0) {
            return initializer;
        }
        const std::optional<CXCursor> operand = local_copy_operand(declaration);
        if (!operand) {
            break;
        }
        declaration = clang_getCursorReferenced(*operand);
    }
    return std::nullopt;
}

CXCursor body_of(CXCursor function) {
    CXCursor body = clang_getNullCursor();
    for (const CXCursor child : children_of(function)) {
        if (clang_getCursorKind(child) == CXCursor_CompoundStmt) {
            body = child;
        }
    }
    return body;
}

std::optional<ClosureCall> closure_call(CXCursor call) {
    if (clang_getCursorKind(call) != CXCursor_CallExpr) {
        return std::nullopt;
    }
    const CXCursor callee = clang_getCursorReferenced(call);
    const int count = clang_Cursor_getNumArguments(call);
    // In operator notation Clang passes the object first even for a
    // static operator() (C++23). The object must still resolve to the
    // captureless lambda below. A named static call has no such operand.
    if (clang_getCursorKind(callee) != CXCursor_CXXMethod || count < 0 ||
        take(clang_getCursorSpelling(callee)) != "operator()") {
        return std::nullopt;
    }
    const auto named = named_receiver(call, callee);
    const int first = named ? 0 : 1;
    if (count < first || (!named && clang_CXXMethod_isStatic(callee) != 0 && !static_operator_form(call, callee))) {
        return std::nullopt;
    }
    const int parameters = clang_Cursor_getNumArguments(callee);
    if (count != parameters + first && (clang_Cursor_isVariadic(callee) == 0 || count < parameters + first)) {
        return std::nullopt;
    }
    ClosureCall found;
    found.call = call;
    found.call_operator = callee;
    const CXCursor object = strip_parens(named ? *named : clang_Cursor_getArgument(call, 0));
    if (clang_getCursorKind(object) == CXCursor_LambdaExpr) {
        found.lambda = object;
    } else if (clang_getCursorKind(object) == CXCursor_DeclRefExpr) {
        const CXCursor declaration = clang_getCursorReferenced(object);
        const std::optional<CXCursor> lambda = closure_lambda(declaration);
        if (!lambda) {
            return std::nullopt;
        }
        found.lambda = *lambda;
        found.closure = closure_owner(declaration);
    } else {
        return std::nullopt;
    }
    if (!same_declaration(closure_class(found.lambda), clang_getCursorSemanticParent(callee))) {
        return std::nullopt;
    }
    for (int index = first; index < count; ++index) {
        found.arguments.push_back(clang_Cursor_getArgument(call, static_cast<unsigned>(index)));
    }
    return found;
}

namespace {

// EXPR-015, EXPR-029. A nested selection is itself the whole value
// of the chosen arm. Its test will run on that route, never before the
// outer test. Do not lift a selection past a sibling operand or a cast.
bool closure_arm(std::optional<CXCursor> arm, unsigned depth, bool& found) {
    if (!arm)
        return true;
    if (depth > kMaxExpressionDepth)
        return false;
    const CXCursor value = strip_parens(*arm);
    if (const auto call = closure_call(value)) {
        found = true;
        return std::ranges::none_of(call->arguments, [](CXCursor argument) { return acts(argument, 0); });
    }
    if (clang_getCursorKind(value) == CXCursor_UnaryOperator &&
        clang_getCursorUnaryOperatorKind(value) == CXUnaryOperator_LNot) {
        const auto operands = children_of(value);
        return operands.size() == 1 && closure_arm(operands.front(), depth + 1, found);
    }
    if (const auto nested = selected_value(*arm)) {
        return closure_arm(nested->condition, depth + 1, found) && closure_arm(nested->when_true, depth + 1, found) &&
               closure_arm(nested->when_false, depth + 1, found);
    }
    return !acts(*arm, depth);
}

} // namespace

bool selects_closure(std::optional<CXCursor> when_true, std::optional<CXCursor> when_false) {
    bool found = false;
    return closure_arm(when_true, 0, found) && closure_arm(when_false, 0, found) && found;
}

// How a lambda captures each variable it captures by copy (C++
// [expr.prim.lambda.capture]). Clang lists the variables a capture names and
// the initializer of each copy it makes; a copy the `=` default makes stands
// at that default, and is told apart from an init-capture's initializer by
// where it stands. A pack captured is one capture as written and, where the
// lambda's function is instantiated, one for each of its elements, each a
// variable of its own ([temp.variadic]), none among them.
std::expected<Captures, std::string> captures_of(CXCursor lambda) {
    const std::string lambda_at = "the lambda at " + line_of(lambda);
    const std::optional<std::vector<CaptureItem>> items = capture_items(lambda);
    if (!items) {
        return std::unexpected("the capture list of " + lambda_at + " could not be read");
    }
    std::vector<CXCursor> named;
    std::vector<CXCursor> copies;
    for (const CXCursor child : children_of(lambda)) {
        if (clang_getCursorKind(child) == CXCursor_VariableRef) {
            named.push_back(clang_getCursorReferenced(child));
        } else if (clang_isExpression(clang_getCursorKind(child)) != 0 &&
                   clang_Cursor_isNull(captured_name(child)) == 0) {
            copies.push_back(child);
        }
    }
    // The copy of `variable` the capture at `offset` makes.
    const auto copy_at = [&](unsigned offset, CXCursor variable) {
        const auto found = std::ranges::find_if(copies, [&](CXCursor copy) {
            return offset_of(clang_getCursorLocation(copy)) == offset &&
                   same_declaration(captured_name(copy), variable);
        });
        return found == copies.end() ? clang_getNullCursor() : *found;
    };
    Captures captures;
    // What an init-capture declares: a copy of a value, or a reference, which
    // is a name of the storage its initializer names for as long as the closure
    // exists (C++ [expr.prim.lambda.capture]).
    const auto initialize = [&](CXCursor variable, const std::string& spelled) -> std::optional<std::string> {
        const CXCursor initializer = clang_Cursor_getVarDeclInitializer(variable);
        if (is_reference(variable) && !names_storage(initializer, 0)) {
            return lambda_at + " binds its init-capture '&" + spelled +
                   "' to something other than a variable, a member or an element at a constant index, which is not "
                   "modeled; bind a reference local to it before the lambda and capture that (SPEC.md "
                   "CONSTRUCT-078)";
        }
        // Member initialization order is unspecified. A single ordinary
        // capture cannot race another capture's observation of the operand.
        const bool update = items->size() == 1 && named.size() == 1 && !is_reference(variable) &&
                            capture_update(initializer).has_value();
        if (acts(initializer, 0) && !update) {
            return lambda_at + " initializes its init-capture '" + spelled +
                   "' with an expression that does more than compute a value, which is not modeled (SPEC.md "
                   "CONSTRUCT-078)";
        }
        captures.initialized.push_back(variable);
        return std::nullopt;
    };
    // What the capture of `variable`, by its own name at `offset`, adds.
    const auto capture = [&](CXCursor variable, const std::string& spelled, bool reference,
                             unsigned offset) -> std::optional<std::string> {
        const CXCursorKind kind = clang_getCursorKind(variable);
        if (kind != CXCursor_VarDecl && kind != CXCursor_ParmDecl) {
            return lambda_at + " captures '" + spelled +
                   "', which is not a variable, and is not modeled (SPEC.md CONSTRUCT-078)";
        }
        if (reference) {
            return std::nullopt;
        }
        const CXCursor copy = copy_at(offset, variable);
        if (clang_Cursor_isNull(copy) != 0) {
            return "how " + lambda_at + " copies '" + spelled + "' could not be read";
        }
        captures.copied.push_back(CapturedCopy{variable, copy});
        return std::nullopt;
    };
    std::optional<unsigned> default_copy;
    std::size_t next = 0;
    for (const CaptureItem& item : *items) {
        const std::vector<std::string>& spelled = item.spelled;
        if (spelled.size() == 1 && (spelled[0] == "=" || spelled[0] == "&" || spelled[0] == "this")) {
            if (spelled[0] == "=") {
                default_copy = item.offset;
            }
            continue;
        }
        // `[*this]` copies the object whole, and the body's `this` is the copy
        // ([expr.prim.lambda.capture]).
        if (spelled.size() == 2 && spelled[0] == "*" && spelled[1] == "this") {
            const std::vector<CXCursor> children = children_of(lambda);
            const auto copy = std::ranges::find_if(children, [&](CXCursor child) {
                return offset_of(clang_getCursorLocation(child)) == item.offset && copied_object(child).has_value();
            });
            if (copy == children.end()) {
                return std::unexpected("how " + lambda_at + " copies '*this' could not be read");
            }
            captures.copied.push_back(CapturedCopy{*copied_object(*copy), *copy});
            continue;
        }
        // `x`, `&x`, `x...`, `&x...`, and `x`, `&x`, `...x` or `&...x` before
        // an initializer.
        std::size_t name = 0;
        const auto skip = [&](const char* token) {
            const bool found = name < spelled.size() && spelled[name] == token;
            name += found ? 1 : 0;
            return found;
        };
        const bool reference = skip("&");
        bool pack = skip("...");
        if (name == spelled.size()) {
            return std::unexpected("the capture list of " + lambda_at + " could not be read");
        }
        const std::string variable = spelled[name++];
        pack = skip("...") || pack;
        const bool initialized = name < spelled.size();
        const std::size_t first = next;
        while (next < named.size() && (pack || next == first) &&
               take(clang_getCursorSpelling(named[next])) == variable) {
            if (std::optional<std::string> refused = initialized
                                                         ? initialize(named[next], variable)
                                                         : capture(named[next], variable, reference, item.offset)) {
                return std::unexpected(std::move(*refused));
            }
            ++next;
        }
        if (!pack && next == first) {
            return std::unexpected("the capture list of " + lambda_at + " could not be read");
        }
    }
    if (next != named.size()) {
        return std::unexpected("the capture list of " + lambda_at + " could not be read");
    }
    for (const CXCursor copy : copies) {
        const CXCursor variable = captured_name(copy);
        if (default_copy == offset_of(clang_getCursorLocation(copy)) &&
            std::ranges::none_of(captures.copied,
                                 [&](const CapturedCopy& seen) { return same_declaration(seen.name, variable); })) {
            captures.copied.push_back(CapturedCopy{variable, copy});
        }
    }
    return captures;
}

bool Captures::may_write_copies(CXCursor call_operator) const {
    return clang_CXXMethod_isConst(call_operator) == 0 &&
           (!copied.empty() || !std::ranges::all_of(initialized, is_reference));
}

// A lambda's body is lowered where it is called as a function's is, a loop
// with its clauses and a `switch` among its statements: each call lowers a loop
// of its own, entered from the state that call runs in, so its invariants are
// owed of every call.
std::optional<std::string> unmodeled_lambda(CXCursor call_operator, const Captures& captures,
                                            const std::string& prefix) {
    const std::string lambda_at = "the lambda at " + line_of(call_operator);
    if (clang_CXXMethod_isStatic(call_operator) != 0 && (!captures.copied.empty() || !captures.initialized.empty())) {
        return lambda_at + " has captures on a static call operator (SPEC.md CONSTRUCT-078)";
    }
    if (clang_Cursor_isVariadic(call_operator) != 0) {
        return lambda_at + " takes a C variadic argument list, which is not modeled (SPEC.md CONSTRUCT-078)";
    }
    const CXCursor body = body_of(call_operator);
    if (clang_Cursor_isNull(body) != 0) {
        return "the body of " + lambda_at + " could not be read";
    }
    if (std::optional<std::string> statement = unmodeled_statement_in(body, prefix, 0)) {
        return lambda_at + " has " + *statement +
               " in its body, which is not modeled where a lambda is called "
               "(SPEC.md CONSTRUCT-078)";
    }
    return std::nullopt;
}

ClosureReach closure_reach(const ClosureCall& call, const Captures& captures) {
    ReachScan scan{&call, &captures, {}};
    clang_visitChildren(body_of(call.call_operator), reach_into, &scan);
    return std::move(scan.reach);
}

bool binds_temporary(CXCursor argument) {
    return is_prvalue(argument) || clang_Cursor_isNull(aggregates::braced_list(argument)) == 0;
}

std::optional<CXCursor> copied_by_another_name(const ClosureCall& call, const Captures& captures) {
    struct Scan {
        const ClosureCall* call = nullptr;
        const Captures* captures = nullptr;
        std::optional<CXCursor> found;
    } scan{&call, &captures, std::nullopt};
    clang_visitChildren(
        body_of(call.call_operator),
        [](CXCursor cursor, CXCursor, CXClientData data) {
            auto& state = *static_cast<Scan*>(data);
            if (clang_getCursorKind(cursor) != CXCursor_DeclRefExpr) {
                return CXChildVisit_Recurse;
            }
            // A reference the lambda's own capture declares was bound where the
            // closure was made, outside the body.
            if (const CXCursor declared = clang_getCursorReferenced(cursor);
                written_inside(declared, state.call->lambda) && !refers_outside(*state.captures, declared)) {
                return CXChildVisit_Recurse;
            }
            const std::optional<ResolvedAccess> access = resolve_access(cursor);
            if (!access || same_declaration(access->declaration, clang_getCursorReferenced(cursor))) {
                return CXChildVisit_Recurse;
            }
            for (const CapturedCopy& copied : state.captures->copied) {
                if (same_declaration(copied.name, access->declaration)) {
                    state.found = copied.name;
                    return CXChildVisit_Break;
                }
            }
            return CXChildVisit_Recurse;
        },
        &scan);
    return scan.found;
}

std::vector<std::pair<unsigned, unsigned>> bound_parameters(CXCursor root) {
    std::vector<std::pair<unsigned, unsigned>> bound;
    clang_visitChildren(
        root,
        [](CXCursor cursor, CXCursor parent, CXClientData data) {
            auto& found = *static_cast<std::vector<std::pair<unsigned, unsigned>>*>(data);
            if (const CXCursor initializer = capture_initializer(cursor, parent);
                clang_Cursor_isNull(initializer) == 0 && is_reference(clang_getCursorReferenced(cursor))) {
                if (const auto access = resolve_access(initializer)) {
                    found.emplace_back(clang_hashCursor(clang_getCursorReferenced(cursor)),
                                       clang_hashCursor(access->declaration));
                }
                return CXChildVisit_Recurse;
            }
            const std::optional<ClosureCall> call = closure_call(cursor);
            for (std::size_t index = 0; call && index < call->arguments.size(); ++index) {
                const CXCursor parameter = clang_Cursor_getArgument(call->call_operator, static_cast<unsigned>(index));
                if (!source::aliases_storage(passing_of(clang_getCursorType(parameter)))) {
                    continue;
                }
                if (const auto access = resolve_access(bridge::handed_object(call->arguments[index]))) {
                    found.emplace_back(clang_hashCursor(parameter), clang_hashCursor(access->declaration));
                }
            }
            return CXChildVisit_Recurse;
        },
        &bound);
    return bound;
}

// A closure local is followed only where its every use is a call or
// construction of another tracked local. One passed, returned or stored
// elsewhere could be called where what it captured by reference no longer
// exists, and its calls would no longer stand
// where its body is lowered (SPEC.md CONSTRUCT-078). In a generic lambda's
// body, a call that names it with an argument of a dependent type is a call
// of it all the same.
std::optional<std::string> closure_escape(CXCursor scope, CXCursor closure) {
    struct Scan {
        CXCursor closure;
        CXCursor record;
        std::vector<CXCursor> calls;
        std::optional<CXCursor> escaped;
    } scan{closure, clang_getNullCursor(), {}, std::nullopt};
    if (const std::optional<CXCursor> lambda = closure_lambda(closure)) {
        scan.record = closure_class(*lambda);
    }
    clang_visitChildren(
        scope,
        [](CXCursor cursor, CXCursor, CXClientData data) {
            auto& state = *static_cast<Scan*>(data);
            const auto names_closure = [&](CXCursor candidate) {
                candidate = strip_parens(candidate);
                return clang_getCursorKind(candidate) == CXCursor_DeclRefExpr &&
                       same_declaration(clang_getCursorReferenced(candidate), state.closure);
            };
            if (const auto operand = local_copy_operand(cursor);
                operand && names_closure(*operand) && closure_lambda(cursor).has_value()) {
                state.calls.push_back(*operand);
            }
            if (const auto alias = alias_operand(cursor); alias && names_closure(*alias) && closure_lambda(cursor))
                state.calls.push_back(*alias);
            if (clang_getCursorKind(cursor) == CXCursor_CallExpr) {
                const CXCursor callee = clang_getCursorReferenced(cursor);
                const std::vector<CXCursor> children = children_of(cursor);
                if (const auto object = named_receiver(cursor, callee);
                    object && names_closure(*object) &&
                    same_declaration(clang_getCursorSemanticParent(callee), state.record)) {
                    state.calls.push_back(strip_parens(*object));
                } else if (!object && clang_getCursorKind(callee) == CXCursor_CXXMethod &&
                           take(clang_getCursorSpelling(callee)) == "operator()" &&
                           clang_Cursor_getNumArguments(cursor) >= 1 &&
                           same_declaration(clang_getCursorSemanticParent(callee), state.record) &&
                           names_closure(clang_Cursor_getArgument(cursor, 0))) {
                    state.calls.push_back(strip_parens(clang_Cursor_getArgument(cursor, 0)));
                } else if (clang_Cursor_isNull(callee) != 0 && !children.empty() && names_closure(children.front())) {
                    state.calls.push_back(strip_parens(children.front()));
                }
            }
            // A cursor reached through an argument is not bit-equal to the
            // one the visit reaches; its source range names it.
            const auto same_expression = [&](CXCursor call) {
                return clang_equalRanges(clang_getCursorExtent(call), clang_getCursorExtent(cursor)) != 0;
            };
            if (clang_getCursorKind(cursor) == CXCursor_DeclRefExpr && names_closure(cursor) &&
                std::ranges::none_of(state.calls, same_expression)) {
                state.escaped = cursor;
                return CXChildVisit_Break;
            }
            return CXChildVisit_Recurse;
        },
        &scan);
    if (!scan.escaped) {
        return std::nullopt;
    }
    return "closure '" + take(clang_getCursorSpelling(closure)) + "' is named at " + line_of(*scan.escaped) +
           " outside a call or local copy: an escaping closure may be called where what it "
           "captured no longer exists, which is not modeled (SPEC.md CONSTRUCT-078)";
}

std::vector<CXCursor> instantiated_lambda_bodies(CXCursor root) {
    std::vector<CXCursor> found;
    collect_instantiated(root, found, 0);
    return found;
}

} // namespace cppl::clangbridge::detail
