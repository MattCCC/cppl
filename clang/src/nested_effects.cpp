#include "nested_effects.hpp"

#include "access.hpp"
#include "aggregate_values.hpp"
#include "call_objects.hpp"
#include "closures.hpp"
#include "constructors.hpp"
#include "cppl/source/storage.hpp"
#include "effect_events.hpp"
#include "lowering.hpp"
#include "overflow_builtins.hpp"
#include "places.hpp"
#include "product_types.hpp"
#include "sequences.hpp"
#include "statements.hpp"
#include "sum_types.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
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
//
// A call of the program's own functions that writes what it is handed writes
// it where the call returns, after its arguments: what it writes is a write
// here like any other, at the call, with what its arguments read inside it,
// so storage it writes that something else in the expression reads or writes
// unsequenced with it, which a call is indeterminately sequenced with (C++
// [intro.execution]), is refused as well. Such a call standing as the index of
// a subscript is lowered as a step of its own before the statement, after the
// object subscripted, which C++17 sequences before the index ([expr.sub],
// [over.match.oper]); the statement then reads the element at the value it
// returned. A braced list passed for a parameter it initializes is the value
// the list forms, every member bound at its declared type as a local's
// initializer binds them, formed as a step of its own where the list stands
// (braced_values.cpp).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::strip_parens;

namespace {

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
    std::vector<std::size_t> calls; // the calls whose arguments it stands in
};

// A call the expression makes, where it stands.
struct CallSite {
    Position at;
    std::size_t effect = 0; // the effect its writes are, for one that writes
};

struct Touch {
    Key key;
    Position at;
    CXCursor cursor = clang_getNullCursor();
    CXCursor declaration = clang_getNullCursor();   // the storage's, for a local
    std::optional<std::size_t> write;               // the effect, for a write
    bool statement = false;                         // the write the statement itself makes
    bool before = false;                            // read by a condition the route was split on, before every effect
    std::optional<std::size_t> call = std::nullopt; // the call site, for a write a call makes
};

// Whether an operand is evaluated wherever the expression is, only on some
// paths, or in a way this walk does not model.
enum class Evaluation : std::uint8_t { Always, Conditional, Unknown };

// How the value of an operand is used: read as a value, discarded, or
// anything else, such as an object an operator or a reference designates.
enum class Use : std::uint8_t { Value, Discarded, Other };

// An access that writes storage.
bool writes_storage(const Touch& touch) {
    return touch.write.has_value();
}

class Walk {
  public:
    Walk(const Locals& locals, const std::vector<ChosenArm>& chosen, const std::unordered_set<unsigned>& escaped,
         const std::unordered_set<unsigned>& unconfined, bool ordered_assignment, UnsafeEffects* unsafe)
        : locals_(locals),
          chosen_(chosen),
          escaped_(escaped),
          unconfined_(unconfined),
          ordered_assignment_(ordered_assignment),
          unsafe_(unsafe) {}

    std::vector<EffectEvent> events;
    std::optional<std::string> refusal;
    // The call the statement evaluates as a whole, a call statement, an
    // initializer, a returned value or a condition, which its lowering
    // evaluates after everything inside it.
    CXCursor whole = clang_getNullCursor();
    // The constructions that initialize the objects a declaration declares,
    // each lowered as that object's (constructed_objects.cpp), and the
    // declarations marked verified.
    std::vector<CXCursor> declared;
    const std::vector<std::size_t>* verified = nullptr;

    void visit(CXCursor cursor, Use use, Evaluation evaluation, bool early, unsigned depth);

    // The write a statement makes itself, after everything in it is evaluated.
    void statement(CXCursor effect);

    void finish();

    // An assignment's operands where the mode sequences its right operand
    // before its left: on the two sides of one sequencing point, right first.
    void ordered_operands(const std::vector<CXCursor>& operands, bool early, unsigned depth);

    // A call of a lambda this body follows: its arguments, then its body,
    // which touches what it reaches where the call stands.
    void lambda_call(const ClosureCall& call, Evaluation evaluation, bool early, unsigned depth);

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
    // Whether `cursor` makes a temporary by a verified constructor, a step of
    // its own, and whether the value of `element` is one already made.
    bool makes_temporary(CXCursor cursor) const;
    bool made_already(CXCursor element) const;
    bool reaches_other_calls(std::size_t own) const;
    void call(CXCursor cursor, const std::vector<CXCursor>& children, Evaluation evaluation, bool early,
              unsigned depth);
    bool indexed(CXCursor cursor, const std::vector<CXCursor>& children, Evaluation evaluation, bool early,
                 unsigned depth);

    const Locals& locals_;
    const std::vector<ChosenArm>& chosen_;
    const std::unordered_set<unsigned>& escaped_;
    const std::unordered_set<unsigned>& unconfined_;
    bool ordered_assignment_ = false;
    UnsafeEffects* unsafe_ = nullptr;
    std::vector<Touch> touches_;
    std::vector<CallSite> call_sites_;
    // The lambda calls whose bodies may reach storage they do not name.
    std::vector<std::size_t> unbounded_;
    Position here_;
    std::size_t effects_ = 0;
    std::size_t commas_ = 0;
    bool calls_ = false;
    bool pointers_ = false;
    bool opaque_ = false;
    bool unresolved_ = false;
    bool truncated_ = false;
    std::optional<std::string> call_refusal_;
};

std::optional<Walk::Target> Walk::storage_of(CXCursor declaration) const {
    // A reference to an object names the object's storage.
    if (const std::optional<BoundObject> bound = bound_object(declaration)) {
        if (bound->access.dereferenced) {
            return Target{std::nullopt, clang_getNullCursor(), true};
        }
        return bound->access.receiver ? Target{Key{true, 0}, clang_getNullCursor(), false}
                                      : storage_of(bound->access.declaration);
    }
    for (const Local& entry : locals_) {
        if (entry.tracks_initialization || clang_equalCursors(entry.declaration, declaration) == 0) {
            continue;
        }
        const Local& storage =
            entry.referent.has_value() && *entry.referent < locals_.size() ? locals_[*entry.referent] : entry;
        if (entry.referent.has_value() && storage.is_deref()) {
            return Target{std::nullopt, clang_getNullCursor(), true};
        }
        // While a lambda's copy goes by its variable's name, the variable goes
        // by the copy's: the two are one key here, whichever the body reaches.
        const CXCursor named = captured_name(storage.declaration);
        const CXCursor root = clang_Cursor_isNull(named) != 0 ? storage.declaration : named;
        const CXCursorKind kind = clang_getCursorKind(root);
        const bool external =
            storage.external || (storage.captured && std::ranges::any_of(locals_, [&](const Local& other) {
                                     return other.external &&
                                            clang_equalCursors(captured_name(other.declaration), root) != 0;
                                 }));
        if (external || storage.is_deref() || (kind != CXCursor_VarDecl && kind != CXCursor_ParmDecl)) {
            return Target{Key{true, 0}, root, false};
        }
        return Target{Key{false, clang_hashCursor(root)}, root, false};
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
    place = unwrapped(bridge::handed_object(place));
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
    // A payload of a std::optional, a std::variant or a std::expected is part
    // of the value holding it (payload_writes.cpp).
    if (const std::optional<PayloadAccess> payload = payload_access(place)) {
        return target_of(payload->call.object, depth + 1);
    }
    if (const std::optional<ComponentAccess> component = component_access(place)) {
        return target_of(component->object, depth + 1);
    }
    if (kind == CXCursor_MemberRefExpr) {
        const std::optional<CXCursor> object = accessed_object(place);
        if (!object.has_value()) {
            return {};
        }
        if (clang_Cursor_isNull(*object) != 0 || clang_getCursorKind(unwrapped(*object)) == CXCursor_CXXThisExpr) {
            return Target{Key{true, 0}, clang_getNullCursor(), false};
        }
        if (clang_getCanonicalType(clang_getCursorType(*object)).kind == CXType_Pointer) {
            return Target{std::nullopt, clang_getNullCursor(), true};
        }
        return target_of(*object, depth + 1);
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
    if (const std::optional<ClosureCall> call = closure_call(cursor)) {
        lambda_call(*call, evaluation, early, depth);
        return;
    }
    // A checked arithmetic builtin writes `x` of `&x` after its operands (SPEC.md ARITH-017).
    if (const std::optional<OverflowBuiltin> builtin = overflow_builtin(cursor)) {
        const Target target = clang_Cursor_isNull(builtin->object) == 0 ? target_of(builtin->object, 0) : Target{};
        if (std::optional<std::string> why = overflow_refusal(*builtin, evaluation == Evaluation::Always,
                                                              use != Use::Other || clang_equalCursors(cursor, whole))) {
            return refuse(std::move(*why));
        }
        if (!target.key) {
            return refuse("the storage '" + builtin->name + "' writes could not be resolved");
        }
        touches_.push_back(Touch{*target.key, here_, cursor, target.declaration, effects_, false, false});
        here_.effects.push_back(effects_++);
        visit(builtin->left, Use::Value, Evaluation::Always, early, depth + 1);
        visit(builtin->right, Use::Value, Evaluation::Always, early, depth + 1);
        here_.effects.pop_back();
        events.push_back(EffectEvent{EffectEvent::Kind::Overflow, cursor});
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
    // A pair or a tuple is made once each component's value is evaluated.
    const bool product = product_elements(cursor, elements);
    if ((kind == CXCursor_InitListExpr || product) && evaluation == Evaluation::Always && !elements.empty()) {
        const std::size_t id = commas_++;
        here_.commas.emplace_back(id, 0);
        std::vector<std::size_t> ends;
        std::size_t last = 0;
        for (std::size_t index = 0; index < elements.size(); ++index) {
            here_.commas.back().second = product ? 0 : index;
            const std::size_t before = events.size();
            const std::size_t touched = touches_.size();
            visit(elements[index], Use::Other, Evaluation::Always, early, depth + 1);
            // An object a call returns for a member is made once, where it
            // stands, and each place inside the member reads its own of it.
            if (const CXCursor made = unwrapped(aggregates::copied_value(elements[index]));
                chosen_for(chosen_, made) == nullptr && returns_object(made)) {
                events.push_back(EffectEvent{EffectEvent::Kind::Member, made});
            }
            if (!std::all_of(events.begin() + static_cast<std::ptrdiff_t>(before), events.end(), makes_object) ||
                std::any_of(touches_.begin() + static_cast<std::ptrdiff_t>(touched), touches_.end(), writes_storage)) {
                last = index;
            }
            ends.push_back(events.size());
        }
        here_.commas.pop_back();
        for (std::size_t index = product ? 0 : last; index-- > 0;) {
            if (yields_already(elements[index]) || made_already(elements[index])) {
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
        const CXCursorKind named = clang_getCursorKind(declaration);
        if (named == CXCursor_VarDecl || named == CXCursor_ParmDecl) {
            const std::optional<Target> storage = storage_of(declaration);
            if (storage && storage->through_pointer) {
                pointers_ = true;
                return;
            }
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
        const std::optional<CXCursor> object = accessed_object(cursor);
        if (!object.has_value()) {
            unresolved_ = true;
            return;
        }
        if (clang_Cursor_isNull(*object) != 0) {
            touches_.push_back(Touch{Key{true, 0}, here_, cursor, clang_getNullCursor(), std::nullopt, false, early});
        } else if (clang_getCanonicalType(clang_getCursorType(*object)).kind == CXType_Pointer &&
                   clang_getCursorKind(unwrapped(*object)) != CXCursor_CXXThisExpr) {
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
    if (indexed(cursor, children, evaluation, early, depth)) {
        return;
    }
    if (kind == CXCursor_CallExpr) {
        call(cursor, children, evaluation, early, depth);
        return;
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
    const Evaluation inner = evaluates_operands(kind) ? evaluation : Evaluation::Unknown;
    for (const CXCursor child : children) {
        visit(child, operands, inner, early, depth + 1);
    }
}

// The lambda's body runs after its arguments are evaluated and is
// indeterminately sequenced with the rest of the full-expression (C++
// [expr.call], [intro.execution]), so what it names by reference is written
// where the call stands, sequenced after what its arguments read; a lambda
// called where it is written copies what it captures by copy as it is created.
void Walk::lambda_call(const ClosureCall& call, Evaluation evaluation, bool early, unsigned depth) {
    const bool evaluated = evaluation == Evaluation::Always;
    if (!evaluated) {
        refuse("a lambda called in an operand C++ evaluates only on some paths, the right operand of '&&' or '||' or "
               "an arm of '?:', or in one whose evaluation is not modeled, is not modeled; call it in a statement of "
               "its own (SPEC.md EXPR-015, CONSTRUCT-078)");
        return;
    }
    const std::expected<Captures, std::string> captures = captures_of(call.lambda);
    if (!captures) {
        refuse(captures.error());
        return;
    }
    const std::size_t id = effects_++;
    const std::size_t before = events.size();
    here_.effects.push_back(id);
    for (std::size_t index = 0; index < call.arguments.size(); ++index) {
        const CXTypeKind passing =
            clang_getCanonicalType(
                clang_getCursorType(clang_Cursor_getArgument(call.call_operator, static_cast<unsigned>(index))))
                .kind;
        const bool reference = passing == CXType_LValueReference || passing == CXType_RValueReference;
        // A parameter by value is made by a copy, which only reads its operand
        // where C++ defines it memberwise.
        visit(reference ? call.arguments[index] : aggregates::copied_value(call.arguments[index]),
              reference ? Use::Other : Use::Value, Evaluation::Always, early, depth + 1);
    }
    const bool written_here = clang_Cursor_isNull(call.closure) != 0;
    if (written_here && events.size() != before) {
        refuse("an argument of a lambda called where it is written has a side effect, which is not modeled; write "
               "it as a statement of its own (SPEC.md CONSTRUCT-078)");
        return;
    }
    const auto touch = [&](CXCursor variable, std::optional<std::size_t> write) {
        const std::optional<Target> storage = storage_of(variable);
        if (!storage || !storage->key) {
            unresolved_ = true;
            return;
        }
        touches_.push_back(Touch{*storage->key, here_, call.call, storage->declaration, write, false, early});
    };
    for (const CapturedCopy& captured : written_here ? captures->copied : std::vector<CapturedCopy>{}) {
        touch(captured.name, std::nullopt);
    }
    here_.effects.pop_back();
    const ClosureReach reach = closure_reach(call, *captures);
    for (const CXCursor variable : reach.named) {
        touch(variable, id);
    }
    // What a parameter binds by a reference the body may write through is
    // written where the body runs, as what it names is.
    bool unnamed = reach.unnamed;
    for (std::size_t index = 0; index < call.arguments.size(); ++index) {
        const CXCursor parameter = clang_Cursor_getArgument(call.call_operator, static_cast<unsigned>(index));
        if (!source::may_write(passing_of(clang_getCursorType(parameter))) ||
            binds_temporary(call.arguments[index])) {
            continue;
        }
        const Target bound = target_of(call.arguments[index], 0);
        if (bound.key) {
            touches_.push_back(Touch{*bound.key, here_, call.call, bound.declaration, id, false, early});
        } else if (bound.through_pointer) {
            unnamed = true;
        } else {
            unresolved_ = true;
        }
    }
    if (unnamed) {
        unbounded_.push_back(id);
    }
    events.push_back(EffectEvent{EffectEvent::Kind::Closure, call.call});
}

// A call's arguments are evaluated before it, and what it writes of what it
// is handed is written where it returns, after them: each such place is a
// write at the call, and what its arguments read stands inside it. A braced
// list an argument passes for a parameter it initializes is formed where the
// argument stands, after whatever its elements do.
void Walk::call(CXCursor cursor, const std::vector<CXCursor>& children, Evaluation evaluation, bool early,
                unsigned depth) {
    calls_ = true;
    const std::size_t site = call_sites_.size();
    call_sites_.push_back(CallSite{here_, 0});
    // The statement's own call writes after everything inside it is evaluated,
    // where the statement is lowered; and a call C++ may not evaluate on this
    // path is refused where it is lowered, since only a call standing as a
    // step of its own may write.
    const bool statement_call = clang_equalCursors(cursor, whole) != 0;
    const std::optional<CallWrites> writes =
        statement_call || evaluation != Evaluation::Always ? std::nullopt : writes_of(cursor, unsafe_);
    if (writes) {
        const std::size_t id = effects_++;
        call_sites_[site].effect = id;
        if (writes->opaque && !call_refusal_) {
            call_refusal_ = "a call inside this expression may write, through a pointer, a view or unsafe code, "
                            "storage no argument of it names, while the expression evaluates something else "
                            "unsequenced with that call; write the call as a statement of its own (SPEC.md "
                            "EXPR-002)";
        }
        std::vector<CXCursor> written = writes->arguments;
        if (writes->object) {
            written.push_back(*writes->object);
        }
        for (const CXCursor place : written) {
            const Target target = clang_Cursor_isNull(place) != 0 ? Target{} : target_of(place, 0);
            if (!target.key) {
                if (!call_refusal_) {
                    call_refusal_ = "the storage a call inside this expression writes, through a reference it is "
                                    "handed or as its object, could not be resolved; write the call as a statement "
                                    "of its own";
                }
                continue;
            }
            touches_.push_back(Touch{*target.key, here_, place, target.declaration, id, false, false, site});
        }
        here_.effects.push_back(id);
    }
    const std::vector<BracedArgument> lists =
        evaluation == Evaluation::Always ? braced_arguments(cursor) : std::vector<BracedArgument>{};
    here_.calls.push_back(site);
    for (const CXCursor child : children) {
        visit(evaluated_argument(cursor, child), Use::Other, evaluation, early, depth + 1);
        for (const auto& [argument, list, passed] : lists) {
            if (same_node(child, argument) && chosen_for(chosen_, list) == nullptr) {
                events.push_back(EffectEvent{EffectEvent::Kind::Braced, list, passed});
            }
        }
    }
    here_.calls.pop_back();
    if (writes) {
        here_.effects.pop_back();
    }
    // A constructor writes only the object it makes, which nothing else in the
    // expression names but through the value the step yields.
    if (evaluation == Evaluation::Always && makes_temporary(cursor)) {
        events.push_back(EffectEvent{EffectEvent::Kind::Constructed, cursor});
    }
}

bool Walk::makes_temporary(CXCursor cursor) const {
    return verified != nullptr && constructs_verified(cursor, *verified) &&
           std::ranges::none_of(declared,
                                [&](CXCursor construction) { return clang_equalCursors(construction, cursor) != 0; });
}

bool Walk::made_already(CXCursor element) const {
    const CXCursor value = unwrapped(aggregates::copied_value(element));
    const CXCursor made = provided_construction(value).value_or(value);
    return std::ranges::any_of(events, [&](const EffectEvent& event) {
        return makes_object(event) && clang_equalCursors(event.cursor, made) != 0;
    });
}

// `a[i]` evaluates `a` before `i` (C++17 [expr.sub]), and an operator[]
// written as one its operands in that order ([over.match.oper]). A call
// computing the index that writes what it is handed is lowered as a step of
// its own, after the object, and the subscript reads the element at the value
// it returned. The object is formed where the statement is, after that step,
// so one that names storage the call writes is refused.
bool Walk::indexed(CXCursor cursor, const std::vector<CXCursor>& children, Evaluation evaluation, bool early,
                   unsigned depth) {
    if (!ordered_assignment_ || evaluation != Evaluation::Always) {
        return false;
    }
    CXCursor base = clang_getNullCursor();
    CXCursor index = clang_getNullCursor();
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_ArraySubscriptExpr && children.size() == 2 &&
        is_array(clang_getCursorType(unwrapped(children[0])))) {
        base = children[0];
        index = children[1];
    } else if (kind == CXCursor_CallExpr) {
        if (const std::optional<SequenceCall> subscript = sequence_call(cursor);
            subscript && !subscript->constructor && subscript->name == "operator[]" &&
            subscript->arguments.size() == 1 && clang_Cursor_isNull(subscript->object) == 0) {
            base = subscript->object;
            index = subscript->arguments.front();
        }
    }
    if (clang_Cursor_isNull(base) != 0) {
        return false;
    }
    const CXCursor computed = unwrapped(index);
    // A lambda's call is a step of its own already (lambda_call).
    if (clang_getCursorKind(computed) != CXCursor_CallExpr || chosen_for(chosen_, computed) != nullptr ||
        closure_call(computed).has_value() || !writes_of(computed, unsafe_).has_value()) {
        return false;
    }
    const std::size_t id = commas_++;
    here_.commas.emplace_back(id, 0);
    const std::size_t first = touches_.size();
    visit(base, Use::Other, evaluation, early, depth + 1);
    const std::size_t based = touches_.size();
    here_.commas.back().second = 1;
    visit(index, Use::Value, evaluation, early, depth + 1);
    here_.commas.pop_back();
    for (std::size_t read = first; read < based; ++read) {
        for (std::size_t written = based; written < touches_.size(); ++written) {
            if (touches_[written].call.has_value() && touches_[written].key == touches_[read].key) {
                refuse("the object a subscript selects from names storage the call computing its index writes; C++ "
                       "evaluates the object first, and this implementation forms it after that call, so it is not "
                       "modeled; write the call as a statement of its own (C++ [expr.sub])");
                return true;
            }
        }
    }
    events.push_back(EffectEvent{EffectEvent::Kind::Index, computed});
    return true;
}

// Whether a call other than call site `own`, which makes a write, may run
// unsequenced with it: one neither in its arguments nor holding it in its own.
bool Walk::reaches_other_calls(std::size_t own) const {
    for (std::size_t site = 0; site < call_sites_.size(); ++site) {
        if (site == own || std::ranges::contains(call_sites_[site].at.calls, own) ||
            std::ranges::contains(call_sites_[own].at.calls, site)) {
            continue;
        }
        return true;
    }
    return false;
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
    // A braced list formed as a step, or an object made as one, where nothing is
    // written is a value read where it stands, whatever else the expression
    // reads; a call made early must write nothing at all.
    const bool calls_early =
        std::ranges::any_of(events, [](const EffectEvent& event) { return event.kind == EffectEvent::Kind::Member; });
    if (std::ranges::all_of(events, makes_object) && std::ranges::none_of(touches_, writes_storage) &&
        !(calls_early && call_refusal_.has_value())) {
        return;
    }
    if (call_refusal_) {
        refuse(*call_refusal_);
        return;
    }
    if (opaque_) {
        refuse("a lambda or a statement expression in an expression with a side effect inside it is not modeled");
    }
    if (unresolved_ || truncated_) {
        refuse("an expression with a side effect inside it reads storage this implementation could not resolve");
    }
    // A lambda whose body may reach storage it does not name is ordered only
    // against storage nothing but a name of this body can reach.
    for (const std::size_t closure : unbounded_) {
        const bool reached = std::ranges::any_of(touches_, [&](const Touch& other) {
            return !other.statement && other.write != closure &&
                   std::ranges::find(other.at.effects, closure) == other.at.effects.end() && !confined(other);
        });
        if (calls_ || pointers_ || reached) {
            refuse("a lambda whose body calls a function or reaches storage through a pointer or 'this' is called in "
                   "an expression that also calls one or reaches storage such a body may reach, in an order C++ does "
                   "not fix; call it in a statement of its own (SPEC.md EXPR-002, CONSTRUCT-078)");
        }
    }
    for (const Touch& write : touches_) {
        if (!write.write.has_value() || write.statement) {
            continue;
        }
        const std::size_t effect = *write.write;
        const bool reached = write.call.has_value() ? reaches_other_calls(*write.call) : calls_;
        if ((reached || pointers_) && !confined(write)) {
            refuse("a side effect inside this expression writes storage that a call, a pointer, a view or a "
                   "reference in the same expression may also reach, in an order C++ does not fix; write it as "
                   "a statement of its own (SPEC.md EXPR-002)");
            return;
        }
        for (const Touch& other : touches_) {
            // One call's own writes are ordered by its body.
            if (&other == &write || !(other.key == write.key) || (other.call.has_value() && other.call == write.call) ||
                (other.write.has_value() && *other.write == effect)) {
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

} // namespace

std::optional<std::vector<EffectEvent>> BodyLowering::nested_effects(CXCursor statement, const Locals& locals) {
    Walk walk(locals, chosen_arms, escaped, unconfined, signature.ordered_assignment, unsafe_effects);
    walk.verified = signature.verified;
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
            if (const std::optional<CXCursor> construction =
                    provided_construction(given_object(initializer, chosen_arms))) {
                walk.declared.push_back(*construction);
            }
        }
        if (initializers.size() == 1) {
            walk.whole = unwrapped(aggregates::copied_value(given_object(initializers.front(), chosen_arms)));
        }
        for (const CXCursor initializer : initializers) {
            walk.visit(initializer, Use::Value, Evaluation::Always, false, 0);
        }
        if (locals_declared.size() != 1 && !walk.events.empty()) {
            return reject("a declaration of more than one local with a side effect inside an initializer is not "
                          "modeled; declare each local on its own");
        }
    } else if (kind == CXCursor_ReturnStmt) {
        const CXCursor returning = returning_from();
        const CXTypeKind result = clang_getCanonicalType(clang_getCursorResultType(returning)).kind;
        if (parts.size() != 1 || clang_Cursor_isNull(returning) != 0 || result == CXType_LValueReference ||
            result == CXType_RValueReference) {
            return std::vector<EffectEvent>{};
        }
        walk.whole = unwrapped(aggregates::copied_value(given_object(parts.front(), chosen_arms)));
        walk.visit(parts.front(), Use::Value, Evaluation::Always, false, 0);
    } else if (clang_getCursorKind(unwrapped(statement)) == CXCursor_CXXThrowExpr) {
        // The value thrown initializes the exception object ([except.throw]).
        for (const CXCursor operand : children_of(unwrapped(statement))) {
            if (clang_isExpression(clang_getCursorKind(operand)) != 0) {
                walk.visit(operand, Use::Value, Evaluation::Always, false, 0);
            }
        }
    } else if (effect_of(statement) != Effect::None) {
        walk.statement(statement);
    } else if (kind == CXCursor_CallExpr) {
        walk.whole = statement;
        walk.visit(statement, Use::Other, Evaluation::Always, false, 0);
    } else if (kind == CXCursor_UnexposedExpr && clang_getCursorKind(strip_parens(statement)) == CXCursor_CallExpr) {
        // A call statement inside the node Clang adds to destroy its
        // temporaries at the statement's end, which evaluates nothing else.
        walk.whole = strip_parens(statement);
        walk.visit(strip_parens(statement), Use::Other, Evaluation::Always, false, 0);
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
// stands or, in a `do` loop, where an iteration ends, and that of an `if` or a
// `switch` once, before either branch or any comparison; its effects are
// lowered before it as a statement's are. A loop counts what its condition
// writes among the places it carries.
std::optional<std::vector<EffectEvent>> BodyLowering::condition_effects(CXCursor condition, const Locals& locals) {
    return value_effects(condition, condition, locals);
}

// The side effects inside `value`, a full-expression read for its value, whose
// lowering evaluates `whole`, itself or the value it copies, after them.
std::optional<std::vector<EffectEvent>> BodyLowering::value_effects(CXCursor value, CXCursor whole,
                                                                    const Locals& locals) {
    if (clang_Cursor_isNull(value) != 0 || clang_isExpression(clang_getCursorKind(value)) == 0) {
        return std::vector<EffectEvent>{};
    }
    Walk walk(locals, chosen_arms, escaped, unconfined, signature.ordered_assignment, unsafe_effects);
    walk.verified = signature.verified;
    walk.whole = unwrapped(whole);
    walk.visit(value, Use::Value, Evaluation::Always, false, 0);
    walk.finish();
    if (walk.refusal) {
        return reject(*walk.refusal);
    }
    return std::move(walk.events);
}

} // namespace cppl::clangbridge::detail
