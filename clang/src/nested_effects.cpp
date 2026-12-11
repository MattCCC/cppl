#include "access.hpp"
#include "cppl/clang/ast.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "sequences.hpp"
#include "statements.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <optional>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

// Side effects inside a full-expression: an assignment, a compound assignment,
// `++` or `--` whose value the expression reads, and the comma operator (C++
// [expr.ass], [expr.pre.incr], [expr.post.incr], [expr.comma]). Each effect is
// lowered as a write of its own before the statement that holds it, in the
// order C++ evaluates them, and the statement then reads the value the effect
// yields where the effect stands (SPEC.md EXPR-002, EXPR-020, COVERAGE-019).
//
// Performing a write early is an order C++ allows only where nothing else in
// the full-expression reads or writes that storage unsequenced with it. So a
// write is lowered only when every other access to its storage is inside the
// effect, sequenced before the write, or on the other side of a comma, which
// sequences its left operand before its right, or in another element of a
// braced list, which sequences each element before the next (C++
// [dcl.init.list]); an element before a later element's effect is read where
// it stands, before that effect. Everything else, including any
// unsequenced modification, which is undefined behavior, is refused, and so is
// an effect that C++ evaluates only on some paths.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::strip_parens;

namespace {

using EffectEvent = BodyLowering::EffectEvent;

// The storage an access reaches: a local of this body by its declaration, or
// storage the caller owns. The implicit object and every reference parameter
// may share that storage, so all of it is one key.
struct Key {
    bool external = false;
    unsigned storage = 0;
    bool operator==(const Key&) const = default;
};

// The side effects and the commas or braced lists enclosing a read or a
// write, and which operand or element of each it stands in.
struct Position {
    std::vector<std::size_t> effects;
    std::vector<std::pair<std::size_t, std::size_t>> commas;
};

struct Touch {
    Key key;
    Position at;
    CXCursor cursor = clang_getNullCursor();
    CXCursor declaration = clang_getNullCursor(); // the storage's, for a local
    std::optional<std::size_t> write;             // the effect, for a write
    bool statement = false;                       // the write the statement itself makes
    bool before = false;                          // read by a condition the route was split on, before every effect
};

// Whether an operand is evaluated wherever the expression is, only on some
// paths, or in a way this walk does not model.
enum class Evaluation : std::uint8_t { Always, Conditional, Unknown };

// How the value of an operand is used: read as a value, discarded, or
// anything else, such as an object an operator or a reference designates.
enum class Use : std::uint8_t { Value, Discarded, Other };

enum class Effect : std::uint8_t { None, Assignment, Update, Postfix };

Effect effect_of(CXCursor cursor) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_BinaryOperator && clang_getCursorBinaryOperatorKind(cursor) == CXBinaryOperator_Assign) {
        return Effect::Assignment;
    }
    if (kind == CXCursor_CompoundAssignOperator) {
        return Effect::Update;
    }
    if (kind == CXCursor_UnaryOperator) {
        switch (clang_getCursorUnaryOperatorKind(cursor)) {
            case CXUnaryOperator_PreInc:
            case CXUnaryOperator_PreDec:
                return Effect::Update;
            case CXUnaryOperator_PostInc:
            case CXUnaryOperator_PostDec:
                return Effect::Postfix;
            default:
                break;
        }
    }
    return Effect::None;
}

bool is_comma(CXCursor cursor) {
    return clang_getCursorKind(cursor) == CXCursor_BinaryOperator &&
           clang_getCursorBinaryOperatorKind(cursor) == CXBinaryOperator_Comma;
}

// An implicit node Clang adds around one operand without changing what is
// evaluated: a conversion, or the cleanup of a full-expression.
bool is_wrapper(CXCursor cursor, const std::vector<CXCursor>& children) {
    if (clang_getCursorKind(cursor) != CXCursor_UnexposedExpr || children.size() != 1) {
        return false;
    }
    const CXSourceRange outer = clang_getCursorExtent(cursor);
    const CXSourceRange inner = clang_getCursorExtent(children.front());
    return clang_equalLocations(clang_getRangeStart(outer), clang_getRangeStart(inner)) != 0 &&
           clang_equalLocations(clang_getRangeEnd(outer), clang_getRangeEnd(inner)) != 0;
}

CXCursor unwrapped(CXCursor cursor) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        const std::vector<CXCursor> children = children_of(cursor);
        if ((clang_getCursorKind(cursor) == CXCursor_ParenExpr && children.size() == 1) ||
            is_wrapper(cursor, children)) {
            cursor = children.front();
            continue;
        }
        break;
    }
    return cursor;
}

// An assignment or a compound assignment, whose right operand C++17 sequences
// before its left ([expr.ass]); `++` and `--` have one operand.
bool assigns(CXCursor cursor) {
    return effect_of(cursor) == Effect::Assignment || clang_getCursorKind(cursor) == CXCursor_CompoundAssignOperator;
}

// An operand whose value an earlier step already yields: an effect or a comma.
bool yields_already(CXCursor cursor) {
    const CXCursor inner = unwrapped(cursor);
    return effect_of(inner) != Effect::None || is_comma(inner);
}

bool integral(CXType type) {
    const CXType canonical = clang_getCanonicalType(type);
    return (canonical.kind >= CXType_Bool && canonical.kind <= CXType_Int128) || canonical.kind == CXType_Enum;
}

// The element of a braced list as it is evaluated: the value of one that names
// its member, `.m = v` (Clang's designator, then the value), as the lowering
// reads it (value_initialization.cpp `designated_leaves`), and the element
// itself otherwise.
CXCursor element_value(CXCursor element) {
    const std::vector<CXCursor> parts = children_of(element);
    if (clang_getCursorKind(element) == CXCursor_UnexposedExpr && parts.size() == 2 &&
        clang_getCursorKind(parts[0]) == CXCursor_MemberRef) {
        return parts[1];
    }
    return element;
}

bool is_array(CXType type) {
    const CXTypeKind kind = clang_getCanonicalType(type).kind;
    return kind == CXType_ConstantArray || kind == CXType_IncompleteArray || kind == CXType_VariableArray;
}

// Storage no view or container can share: a scalar, a pointer's own value, an
// array of such, or a class with no base whose every member is such.
bool plain_storage(CXType type, unsigned depth = 0) {
    const CXType canonical = clang_getCanonicalType(type);
    if (depth > kMaxExpressionDepth) {
        return false;
    }
    if (integral(canonical) || canonical.kind == CXType_Pointer ||
        (canonical.kind >= CXType_Float && canonical.kind <= CXType_LongDouble)) {
        return true;
    }
    if (canonical.kind == CXType_ConstantArray) {
        return plain_storage(clang_getArrayElementType(canonical), depth + 1);
    }
    if (canonical.kind != CXType_Record) {
        return false;
    }
    // A class is read from the program's own definition: a library class or a
    // template's specialization, whose definition libclang does not list as
    // children, is never taken to be plain.
    const CXCursor record = clang_getTypeDeclaration(canonical);
    if (clang_Type_getNumTemplateArguments(canonical) >= 0 ||
        clang_Location_isInSystemHeader(clang_getCursorLocation(record)) != 0 ||
        clang_isCursorDefinition(record) == 0) {
        return false;
    }
    for (const CXCursor member : children_of(record)) {
        if (clang_getCursorKind(member) == CXCursor_CXXBaseSpecifier) {
            return false;
        }
    }
    struct Fields {
        unsigned depth = 0;
        bool plain = true;
    } fields{depth};
    clang_Type_visitFields(
        canonical,
        [](CXCursor field, CXClientData data) {
            auto* visited = static_cast<Fields*>(data);
            if (!plain_storage(clang_getCursorType(field), visited->depth + 1)) {
                visited->plain = false;
                return CXVisit_Break;
            }
            return CXVisit_Continue;
        },
        &fields);
    return fields.plain;
}

class Walk {
  public:
    Walk(const Locals& locals, const std::vector<ChosenArm>& chosen, const std::unordered_set<unsigned>& escaped,
         const std::unordered_set<unsigned>& unconfined, bool ordered_assignment)
        : locals_(locals),
          chosen_(chosen),
          escaped_(escaped),
          unconfined_(unconfined),
          ordered_assignment_(ordered_assignment) {}

    std::vector<EffectEvent> events;
    std::optional<std::string> refusal;

    void visit(CXCursor cursor, Use use, Evaluation evaluation, bool early, unsigned depth);

    // The write a statement makes itself, after everything in it is evaluated.
    void statement(CXCursor effect);

    void finish();

    // An assignment's operands where the mode sequences its right operand
    // before its left: on the two sides of one sequencing point, right first.
    void ordered_operands(const std::vector<CXCursor>& operands, bool early, unsigned depth);

  private:
    struct Target {
        std::optional<Key> key;
        CXCursor declaration = clang_getNullCursor();
        bool through_pointer = false;
    };

    std::optional<Target> storage_of(CXCursor declaration) const;
    Target target_of(CXCursor place, unsigned depth) const;
    void refuse(std::string why) {
        if (!refusal) {
            refusal = std::move(why);
        }
    }
    bool confined(const Touch& write) const;

    const Locals& locals_;
    const std::vector<ChosenArm>& chosen_;
    const std::unordered_set<unsigned>& escaped_;
    const std::unordered_set<unsigned>& unconfined_;
    bool ordered_assignment_ = false;
    std::vector<Touch> touches_;
    Position here_;
    std::size_t effects_ = 0;
    std::size_t commas_ = 0;
    bool calls_ = false;
    bool pointers_ = false;
    bool opaque_ = false;
    bool unresolved_ = false;
    bool truncated_ = false;
};

std::optional<Walk::Target> Walk::storage_of(CXCursor declaration) const {
    for (const Local& entry : locals_) {
        if (entry.tracks_initialization || clang_equalCursors(entry.declaration, declaration) == 0) {
            continue;
        }
        const Local& storage =
            entry.referent.has_value() && *entry.referent < locals_.size() ? locals_[*entry.referent] : entry;
        const CXCursorKind kind = clang_getCursorKind(storage.declaration);
        if (storage.external || storage.is_deref() || (kind != CXCursor_VarDecl && kind != CXCursor_ParmDecl)) {
            return Target{Key{true, 0}, storage.declaration, false};
        }
        return Target{Key{false, clang_hashCursor(storage.declaration)}, storage.declaration, false};
    }
    // A name no entry holds: a constant, or a local this body does not model.
    // A reference would designate storage the walk cannot name.
    const CXTypeKind kind = clang_getCanonicalType(clang_getCursorType(declaration)).kind;
    if (kind == CXType_LValueReference || kind == CXType_RValueReference) {
        return std::nullopt;
    }
    return Target{Key{false, clang_hashCursor(declaration)}, declaration, false};
}

Walk::Target Walk::target_of(CXCursor place, unsigned depth) const {
    place = unwrapped(place);
    if (depth > kMaxExpressionDepth) {
        return {};
    }
    const CXCursorKind kind = clang_getCursorKind(place);
    std::vector<CXCursor> operands;
    for (const CXCursor child : children_of(place)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            operands.push_back(child);
        }
    }
    if (kind == CXCursor_DeclRefExpr) {
        return storage_of(clang_getCursorReferenced(place)).value_or(Target{});
    }
    if (kind == CXCursor_CXXThisExpr) {
        return Target{Key{true, 0}, clang_getNullCursor(), false};
    }
    if (kind == CXCursor_MemberRefExpr) {
        if (operands.empty() || clang_getCursorKind(unwrapped(operands.front())) == CXCursor_CXXThisExpr) {
            return Target{Key{true, 0}, clang_getNullCursor(), false};
        }
        if (clang_getCanonicalType(clang_getCursorType(operands.front())).kind == CXType_Pointer) {
            return Target{std::nullopt, clang_getNullCursor(), true};
        }
        return target_of(operands.front(), depth + 1);
    }
    if (kind == CXCursor_ArraySubscriptExpr && !operands.empty()) {
        const CXCursor base = unwrapped(operands.front());
        if (is_array(clang_getCursorType(base))) {
            return target_of(base, depth + 1);
        }
        return Target{std::nullopt, clang_getNullCursor(), true};
    }
    if (kind == CXCursor_CallExpr && BodyLowering::is_sequence_subscript(place)) {
        if (const std::optional<SequenceCall> subscript = sequence_call(place);
            subscript && clang_Cursor_isNull(subscript->object) == 0) {
            return target_of(subscript->object, depth + 1);
        }
        return {};
    }
    if (kind == CXCursor_UnaryOperator && clang_getCursorUnaryOperatorKind(place) == CXUnaryOperator_Deref) {
        return Target{std::nullopt, clang_getNullCursor(), true};
    }
    return {};
}

void Walk::statement(CXCursor effect) {
    const std::vector<CXCursor> operands = children_of(effect);
    if (operands.empty()) {
        return;
    }
    const Target target = target_of(operands.front(), 0);
    pointers_ = pointers_ || target.through_pointer;
    const std::size_t id = effects_++;
    const bool ordered = ordered_assignment_ && assigns(effect) && operands.size() == 2;
    if (ordered) {
        here_.commas.emplace_back(commas_++, 1);
    }
    if (target.key) {
        touches_.push_back(Touch{*target.key, here_, effect, target.declaration, id, true, false});
    }
    here_.effects.push_back(id);
    // The object assigned is designated; the value assigned is read.
    if (ordered) {
        ordered_operands(operands, false, 0);
    } else {
        for (std::size_t index = 0; index < operands.size(); ++index) {
            visit(operands[index], index == 0 ? Use::Other : Use::Value, Evaluation::Always, false, 1);
        }
    }
    here_.effects.pop_back();
    if (ordered) {
        here_.commas.pop_back();
    }
}

// The right operand, with its effects, is sequenced before the left (C++17
// [expr.ass]), and the assignment's own write, recorded on the left's side,
// after both. Where the left has an effect, the right's value is read as a step
// of its own before that effect, since the assignment itself is lowered after
// it and would read what it wrote.
void Walk::ordered_operands(const std::vector<CXCursor>& operands, bool early, unsigned depth) {
    here_.commas.back().second = 0;
    visit(operands[1], Use::Value, Evaluation::Always, early, depth + 1);
    const std::size_t right = events.size();
    here_.commas.back().second = 1;
    visit(operands[0], Use::Other, Evaluation::Always, early, depth + 1);
    if (events.size() == right || yields_already(operands[1])) {
        return;
    }
    if (!integral(clang_getCursorType(operands[1]))) {
        refuse("a value assigned to an object whose designation has a side effect, of a type other than an integer, "
               "'bool' or an enumeration, is not modeled; write the effect as a statement of its own");
        return;
    }
    events.insert(events.begin() + static_cast<std::ptrdiff_t>(right),
                  EffectEvent{EffectEvent::Kind::Assigned, operands[1]});
}

void Walk::visit(CXCursor cursor, Use use, Evaluation evaluation, bool early, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        truncated_ = true;
        return;
    }
    const std::vector<CXCursor> children = children_of(cursor);
    // A selection the route chose an arm of is that arm; its condition was
    // evaluated before the statement, so what it reads it read before every
    // effect here. An effect or a comma already lowered is the value it yielded.
    if (const ChosenArm* chosen = chosen_for(chosen_, cursor)) {
        if (chosen->lowered || effect_of(cursor) != Effect::None || is_comma(cursor)) {
            return;
        }
        const std::optional<CXCursor> arm = chosen->arm;
        for (const CXCursor child : children) {
            if (!arm || clang_equalCursors(child, *arm) == 0) {
                visit(child, Use::Other, Evaluation::Conditional, true, depth + 1);
            }
        }
        if (arm) {
            visit(*arm, use, evaluation, early, depth + 1);
        }
        return;
    }
    const CXCursorKind kind = clang_getCursorKind(cursor);
    // `sizeof` and `alignof` do not evaluate their operand.
    if (kind == CXCursor_UnaryExpr) {
        return;
    }
    if (kind == CXCursor_LambdaExpr || kind == CXCursor_StmtExpr || kind == CXCursor_BlockExpr) {
        opaque_ = true;
        return;
    }

    if (const Effect effect = effect_of(cursor); effect != Effect::None) {
        if (evaluation == Evaluation::Conditional) {
            refuse("a side effect in an operand C++ evaluates only on some paths, the right operand of '&&' or "
                   "'||' or an arm of '?:', is not modeled; write it as a statement of its own (SPEC.md EXPR-015)");
            return;
        }
        if (evaluation == Evaluation::Unknown) {
            refuse("a side effect inside an operand whose evaluation this implementation does not model is not "
                   "modeled; write it as a statement of its own");
            return;
        }
        if (effect != Effect::Postfix && use == Use::Other) {
            refuse("the result of an assignment or an increment inside an expression is used as an object, not "
                   "read as a value, which is not modeled; write it as a statement of its own");
            return;
        }
        if (!integral(clang_getCursorType(cursor)) || children.empty()) {
            refuse("a side effect inside an expression that writes a value of a type other than an integer, "
                   "'bool' or an enumeration is not modeled; write it as a statement of its own");
            return;
        }
        const Target target = target_of(children.front(), 0);
        if (!target.key) {
            refuse(target.through_pointer
                       ? "a side effect inside an expression that writes through a pointer is not modeled; write it "
                         "as a statement of its own"
                       : "the storage a side effect inside this expression writes could not be resolved");
            return;
        }
        const std::size_t id = effects_++;
        const bool ordered = ordered_assignment_ && assigns(cursor) && children.size() == 2;
        if (ordered) {
            here_.commas.emplace_back(commas_++, 1);
        }
        touches_.push_back(Touch{*target.key, here_, cursor, target.declaration, id, false, false});
        here_.effects.push_back(id);
        if (ordered) {
            ordered_operands(children, early, depth);
        } else {
            for (std::size_t index = 0; index < children.size(); ++index) {
                visit(children[index], index == 0 ? Use::Other : Use::Value, Evaluation::Always, early, depth + 1);
            }
        }
        here_.effects.pop_back();
        if (ordered) {
            here_.commas.pop_back();
        }
        events.push_back(EffectEvent{EffectEvent::Kind::Write, cursor});
        return;
    }

    if (is_comma(cursor)) {
        if (evaluation != Evaluation::Always) {
            refuse(evaluation == Evaluation::Conditional
                       ? "a comma operator in an operand C++ evaluates only on some paths, the right operand of '&&' "
                         "or '||' or an arm of '?:', is not modeled (SPEC.md EXPR-015, EXPR-020)"
                       : "a comma operator inside an operand whose evaluation this implementation does not model is "
                         "not modeled");
            return;
        }
        if (use == Use::Other) {
            refuse("the result of a comma operator inside an expression is used as an object, not read as a "
                   "value, which is not modeled");
            return;
        }
        if (children.size() != 2) {
            refuse("the operands of this comma operator could not be resolved");
            return;
        }
        if (use == Use::Value && !integral(clang_getCursorType(cursor))) {
            refuse("a comma operator inside an expression whose value is of a type other than an integer, 'bool' "
                   "or an enumeration is not modeled");
            return;
        }
        const std::size_t id = commas_++;
        here_.commas.emplace_back(id, 0);
        visit(children[0], Use::Discarded, Evaluation::Always, early, depth + 1);
        events.push_back(EffectEvent{EffectEvent::Kind::Discard, children[0]});
        here_.commas.back().second = 1;
        visit(children[1], use, Evaluation::Always, early, depth + 1);
        here_.commas.pop_back();
        events.push_back(EffectEvent{EffectEvent::Kind::Value, cursor});
        return;
    }

    // A braced list evaluates each element, with its effects, before the
    // next (C++ [dcl.init.list]). An element before a later element's effect
    // is read where it stands, between the two, as its own step. An element
    // naming its member is its value, evaluated in the same order.
    std::vector<CXCursor> elements;
    if (kind == CXCursor_InitListExpr) {
        std::ranges::transform(children, std::back_inserter(elements), element_value);
    }
    if (kind == CXCursor_InitListExpr && evaluation == Evaluation::Always &&
        (children.size() > 1 || !std::ranges::equal(elements, children, [](CXCursor left, CXCursor right) {
             return clang_equalCursors(left, right) != 0;
         }))) {
        const std::size_t id = commas_++;
        here_.commas.emplace_back(id, 0);
        std::vector<std::size_t> ends;
        std::size_t last = 0;
        for (std::size_t index = 0; index < elements.size(); ++index) {
            here_.commas.back().second = index;
            const std::size_t before = events.size();
            visit(elements[index], Use::Other, Evaluation::Always, early, depth + 1);
            if (events.size() != before) {
                last = index;
            }
            ends.push_back(events.size());
        }
        here_.commas.pop_back();
        for (std::size_t index = last; index-- > 0;) {
            if (yields_already(elements[index])) {
                continue;
            }
            if (!integral(clang_getCursorType(elements[index]))) {
                refuse("an element of a braced list evaluated before a later element's side effect, of a type other "
                       "than an integer, 'bool' or an enumeration, is not modeled");
                return;
            }
            events.insert(events.begin() + static_cast<std::ptrdiff_t>(ends[index]),
                          EffectEvent{EffectEvent::Kind::Element, elements[index]});
        }
        return;
    }

    if (kind == CXCursor_BinaryOperator && children.size() == 2) {
        const CXBinaryOperatorKind op = clang_getCursorBinaryOperatorKind(cursor);
        if (op == CXBinaryOperator_LAnd || op == CXBinaryOperator_LOr) {
            visit(children[0], Use::Other, evaluation, early, depth + 1);
            const Evaluation right = evaluation == Evaluation::Always ? Evaluation::Conditional : evaluation;
            visit(children[1], Use::Other, right, early, depth + 1);
            return;
        }
    }
    if (kind == CXCursor_ConditionalOperator && children.size() == 3) {
        visit(children[0], Use::Other, evaluation, early, depth + 1);
        const Evaluation arms = evaluation == Evaluation::Always ? Evaluation::Conditional : evaluation;
        visit(children[1], Use::Other, arms, early, depth + 1);
        visit(children[2], Use::Other, arms, early, depth + 1);
        return;
    }

    if (kind == CXCursor_DeclRefExpr) {
        const CXCursor declaration = clang_getCursorReferenced(cursor);
        const CXCursorKind declared = clang_getCursorKind(declaration);
        if (declared == CXCursor_VarDecl || declared == CXCursor_ParmDecl) {
            const std::optional<Target> storage = storage_of(declaration);
            if (!storage || !storage->key) {
                unresolved_ = true;
                return;
            }
            // A view or a container may share storage with another one.
            if (!storage->key->external && !plain_storage(clang_getCursorType(storage->declaration))) {
                pointers_ = true;
            }
            touches_.push_back(Touch{*storage->key, here_, cursor, storage->declaration, std::nullopt, false, early});
        }
        return;
    }
    if (kind == CXCursor_CXXThisExpr) {
        touches_.push_back(Touch{Key{true, 0}, here_, cursor, clang_getNullCursor(), std::nullopt, false, early});
        return;
    }
    if (kind == CXCursor_MemberRefExpr) {
        const auto base = std::ranges::find_if(
            children, [](CXCursor child) { return clang_isExpression(clang_getCursorKind(child)) != 0; });
        if (base == children.end()) {
            touches_.push_back(Touch{Key{true, 0}, here_, cursor, clang_getNullCursor(), std::nullopt, false, early});
        } else if (clang_getCanonicalType(clang_getCursorType(*base)).kind == CXType_Pointer &&
                   clang_getCursorKind(unwrapped(*base)) != CXCursor_CXXThisExpr) {
            pointers_ = true;
        }
    }
    if (kind == CXCursor_UnaryOperator && clang_getCursorUnaryOperatorKind(cursor) == CXUnaryOperator_Deref) {
        pointers_ = true;
    }
    if (kind == CXCursor_ArraySubscriptExpr && !children.empty() &&
        !is_array(clang_getCursorType(unwrapped(children.front())))) {
        pointers_ = true;
    }
    if (kind == CXCursor_CallExpr) {
        calls_ = true;
    }
    if (kind == CXCursor_ParenExpr && children.size() == 1) {
        visit(children.front(), use, evaluation, early, depth + 1);
        return;
    }
    if (kind == CXCursor_UnexposedExpr && is_wrapper(cursor, children)) {
        // A conversion of an object to its value reads it; one that keeps a
        // reference or adds `const` designates it.
        const CXType type = clang_getCursorType(cursor);
        const bool read = clang_isConstQualifiedType(type) == 0 && type.kind != CXType_LValueReference &&
                          type.kind != CXType_RValueReference;
        visit(children.front(), read ? Use::Value : Use::Other, evaluation, early, depth + 1);
        return;
    }
    // The operands of an arithmetic, comparison or bitwise operator are
    // values; the object a pointer to member selects from is not.
    Use operands = Use::Other;
    if (kind == CXCursor_BinaryOperator) {
        const CXBinaryOperatorKind op = clang_getCursorBinaryOperatorKind(cursor);
        operands = op == CXBinaryOperator_PtrMemD || op == CXBinaryOperator_PtrMemI ? Use::Other : Use::Value;
    }
    if (kind == CXCursor_UnaryOperator) {
        const CXUnaryOperatorKind op = clang_getCursorUnaryOperatorKind(cursor);
        operands = op == CXUnaryOperator_Plus || op == CXUnaryOperator_Minus || op == CXUnaryOperator_Not ||
                           op == CXUnaryOperator_LNot
                       ? Use::Value
                       : Use::Other;
    }
    bool known = false;
    switch (kind) {
        case CXCursor_CallExpr:
        case CXCursor_BinaryOperator:
        case CXCursor_UnaryOperator:
        case CXCursor_ArraySubscriptExpr:
        case CXCursor_MemberRefExpr:
        case CXCursor_CStyleCastExpr:
        case CXCursor_CXXStaticCastExpr:
        case CXCursor_CXXFunctionalCastExpr:
        case CXCursor_CXXConstCastExpr:
        case CXCursor_InitListExpr:
        case CXCursor_CXXParenListInitExpr:
        case CXCursor_TypeRef:
        case CXCursor_TemplateRef:
        case CXCursor_NamespaceRef:
        case CXCursor_OverloadedDeclRef:
        case CXCursor_MemberRef:
            known = true;
            break;
        default:
            break;
    }
    const Evaluation inner = known ? evaluation : Evaluation::Unknown;
    for (const CXCursor child : children) {
        visit(child, operands, inner, early, depth + 1);
    }
}

bool Walk::confined(const Touch& write) const {
    return !write.key.external && !escaped_.contains(write.key.storage) && !unconfined_.contains(write.key.storage) &&
           clang_Cursor_isNull(write.declaration) == 0 && plain_storage(clang_getCursorType(write.declaration));
}

bool separated(const Position& first, const Position& second) {
    return std::ranges::any_of(first.commas, [&](const auto& comma) {
        return std::ranges::any_of(second.commas, [&](const auto& other) {
            return other.first == comma.first && other.second != comma.second;
        });
    });
}

void Walk::finish() {
    if (events.empty() || refusal) {
        return;
    }
    if (opaque_) {
        refuse("a lambda or a statement expression in an expression with a side effect inside it is not modeled");
    }
    if (unresolved_ || truncated_) {
        refuse("an expression with a side effect inside it reads storage this implementation could not resolve");
    }
    for (const Touch& write : touches_) {
        if (!write.write.has_value() || write.statement) {
            continue;
        }
        const std::size_t effect = *write.write;
        if ((calls_ || pointers_) && !confined(write)) {
            refuse("a side effect inside this expression writes storage that a call, a pointer, a view or a "
                   "reference in the same expression may also reach, in an order C++ does not fix; write it as "
                   "a statement of its own (SPEC.md EXPR-002)");
            return;
        }
        for (const Touch& other : touches_) {
            if (&other == &write || !(other.key == write.key)) {
                continue;
            }
            bool sequenced = false;
            if (!other.before) {
                sequenced = separated(other.at, write.at) ||
                            (!other.write && std::ranges::find(other.at.effects, effect) != other.at.effects.end());
            }
            if (!sequenced) {
                refuse("a side effect inside this expression writes storage the same expression also reads or "
                       "writes, and this implementation does not establish that C++ orders the two (C++ "
                       "[intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)");
                return;
            }
        }
    }
}

bool postfix(CXCursor cursor) {
    return effect_of(cursor) == Effect::Postfix;
}

} // namespace

std::optional<std::vector<BodyLowering::EffectEvent>> BodyLowering::nested_effects(CXCursor statement,
                                                                                   const Locals& locals) {
    Walk walk(locals, chosen_arms, escaped, unconfined, signature.ordered_assignment);
    const CXCursorKind kind = clang_getCursorKind(statement);
    const std::vector<CXCursor> parts = children_of(statement);
    // A condition variable of an `if` or a `switch` is a declaration of one
    // local, as a declaration statement is.
    if (kind == CXCursor_DeclStmt || kind == CXCursor_VarDecl) {
        const std::vector<CXCursor> locals_declared =
            kind == CXCursor_VarDecl ? std::vector<CXCursor>{statement} : parts;
        std::vector<CXCursor> initializers;
        for (const CXCursor part : locals_declared) {
            if (clang_getCursorKind(part) != CXCursor_VarDecl) {
                continue;
            }
            const CXTypeKind declared = clang_getCanonicalType(clang_getCursorType(part)).kind;
            const CXCursor initializer = clang_Cursor_getVarDeclInitializer(part);
            if (declared == CXType_LValueReference || declared == CXType_RValueReference ||
                clang_Cursor_isNull(initializer) != 0) {
                continue;
            }
            initializers.push_back(initializer);
        }
        for (const CXCursor initializer : initializers) {
            walk.visit(initializer, Use::Value, Evaluation::Always, false, 0);
        }
        if (locals_declared.size() != 1 && !walk.events.empty()) {
            return reject("a declaration of more than one local with a side effect inside an initializer is not "
                          "modeled; declare each local on its own");
        }
    } else if (kind == CXCursor_ReturnStmt) {
        const CXTypeKind result = clang_getCanonicalType(clang_getCursorResultType(function)).kind;
        if (parts.size() != 1 || clang_Cursor_isNull(function) != 0 || result == CXType_LValueReference ||
            result == CXType_RValueReference) {
            return std::vector<EffectEvent>{};
        }
        walk.visit(parts.front(), Use::Value, Evaluation::Always, false, 0);
    } else if (effect_of(statement) != Effect::None) {
        walk.statement(statement);
    } else if (kind == CXCursor_CallExpr) {
        walk.visit(statement, Use::Other, Evaluation::Always, false, 0);
    } else if (kind == CXCursor_UnexposedExpr && clang_getCursorKind(strip_parens(statement)) == CXCursor_CallExpr) {
        // A call statement inside the node Clang adds to destroy its
        // temporaries at the statement's end, which evaluates nothing else.
        walk.visit(strip_parens(statement), Use::Other, Evaluation::Always, false, 0);
    } else if (kind == CXCursor_IfStmt) {
        // Only a condition standing alone in the parentheses: an
        // init-statement is a statement of its own, lowered as one.
        const std::optional<SelectionHead> head = selection_head(statement);
        if (!head || head->constant || head->immediate || parts.empty() ||
            !stands_at(start_of(parts.front()), head->file, head->first) ||
            (parts.size() > 1 && before(start_of(parts[1]), head->file, head->close)) ||
            clang_isExpression(clang_getCursorKind(parts.front())) == 0) {
            return std::vector<EffectEvent>{};
        }
        walk.visit(parts.front(), Use::Value, Evaluation::Always, false, 0);
    } else {
        return std::vector<EffectEvent>{};
    }
    walk.finish();
    if (walk.refusal) {
        return reject(*walk.refusal);
    }
    return std::move(walk.events);
}

// A loop's condition is evaluated once each iteration, where the loop's head
// stands or, in a `do` loop, where an iteration ends, and a `switch`'s once
// before any comparison; its effects are lowered before it as a statement's
// are. A loop counts what its condition writes among the places it carries.
std::optional<std::vector<BodyLowering::EffectEvent>> BodyLowering::condition_effects(CXCursor condition,
                                                                                      const Locals& locals) {
    if (clang_Cursor_isNull(condition) != 0 || clang_isExpression(clang_getCursorKind(condition)) == 0) {
        return std::vector<EffectEvent>{};
    }
    Walk walk(locals, chosen_arms, escaped, unconfined, signature.ordered_assignment);
    walk.visit(condition, Use::Value, Evaluation::Always, false, 0);
    walk.finish();
    if (walk.refusal) {
        return reject(*walk.refusal);
    }
    return std::move(walk.events);
}

std::optional<Expr> BodyLowering::lower_loop_condition(CXCursor condition, const Branch& when_true,
                                                       const Branch& when_false, const Locals& locals, unsigned depth) {
    const std::optional<std::vector<EffectEvent>> events = condition_effects(condition, locals);
    if (!events) {
        return std::nullopt;
    }
    if (events->empty()) {
        return lower_condition(condition, when_true, when_false, locals, depth);
    }
    return lower_effects(*events, 0, locals, depth, [&](const Locals& state) {
        return lower_condition(condition, when_true, when_false, state, depth + 1);
    });
}

// The effects `events` lists from `index` on, each lowered as its own step in
// the order listed, then `finish`, which reads what each yielded.
std::optional<Expr> BodyLowering::lower_effects(const std::vector<EffectEvent>& events, std::size_t index,
                                                const Locals& locals, unsigned depth, const Branch& finish) {
    if (depth > kMaxExpressionDepth) {
        return reject("an expression with side effects inside it nests deeper than the bridge allows");
    }
    if (index == events.size()) {
        return finish(locals);
    }
    const EffectEvent& event = events[index];
    const auto yielding = [&](const Locals& state, Expr value) -> std::optional<Expr> {
        chosen_arms.push_back(ChosenArm{event.cursor, std::nullopt, std::move(value), true, false});
        std::optional<Expr> rest = lower_effects(events, index + 1, state, depth + 1, finish);
        const bool read = chosen_arms.back().read;
        chosen_arms.pop_back();
        // An element read before a later element's effect must be what the
        // list is built from: rebuilt where the list stands, it would read
        // what that effect wrote.
        if (rest && event.kind == EffectEvent::Kind::Element && !read) {
            return reject("an element of a braced list read before a later element's side effect is not read where "
                          "the list is built, which is not modeled; write the effect as a statement of its own");
        }
        if (rest && event.kind == EffectEvent::Kind::Assigned && !read) {
            return reject("the value assigned, read before a side effect in the object it is assigned to, is not read "
                          "where the assignment is made, which is not modeled; write the effect as a statement of its "
                          "own");
        }
        return rest;
    };
    if (event.kind == EffectEvent::Kind::Write) {
        // An assignment, a compound assignment and `++x` yield the object they
        // wrote, read here as the value it now holds; `x++` yields the value
        // the object held before.
        const AfterWrite then = [&](const Locals& after, std::size_t written,
                                    const Expr& previous) -> std::optional<Expr> {
            if (postfix(event.cursor)) {
                return yielding(after, previous);
            }
            return yielding(after, carried_value(after, after[written].referent.value_or(written), event.cursor));
        };
        return forming(event.cursor, [&] {
            return effect_of(event.cursor) == Effect::Assignment ? assign_then(event.cursor, locals, then)
                                                                 : update_then(event.cursor, locals, then);
        });
    }
    return forming(event.cursor, [&]() -> std::optional<Expr> {
        // A comma's left operand is evaluated for its effects and its value
        // discarded; the comma yields its right operand's value, evaluated
        // after the left's effects (C++ [expr.comma]).
        CXCursor evaluated = event.cursor;
        if (event.kind == EffectEvent::Kind::Value) {
            const std::vector<CXCursor> operands = children_of(event.cursor);
            if (operands.size() != 2) {
                return reject("the operands of this comma operator could not be resolved");
            }
            evaluated = operands[1];
        }
        Locals state = locals;
        std::vector<std::size_t> invalidated;
        std::optional<Expr> value = evaluate(evaluated, state, invalidated);
        if (!value) {
            return std::nullopt;
        }
        if (!invalidated.empty()) {
            return reject(event.kind == EffectEvent::Kind::Element
                              ? "an element of this braced list calls a function that writes storage, which is not "
                                "modeled inside an expression; write the call as a statement of its own"
                          : event.kind == EffectEvent::Kind::Assigned
                              ? "the value assigned here calls a function that writes storage, which is not modeled "
                                "inside an expression; write the call as a statement of its own"
                              : "an operand of this comma operator calls a function that writes storage, which is not "
                                "modeled inside an expression; write the call as a statement of its own");
        }
        if (event.kind != EffectEvent::Kind::Discard) {
            return yielding(state, std::move(*value));
        }
        // A call discarded here that wrote an object made an update, owed of
        // what it left before the next operand runs.
        std::optional<Expr> rest = owing_objects(state, event.cursor, [&](const Locals& owed) {
            return lower_effects(events, index + 1, owed, depth + 1, finish);
        });
        if (!rest) {
            return std::nullopt;
        }
        const std::uint32_t version = next_version++;
        return bind(version, anonymous_place("the discarded operand of a comma"), std::move(*value), std::move(*rest),
                    event.cursor);
    });
}

} // namespace cppl::clangbridge::detail
