#pragma once

// What the bridge reads of a statement's shape before it lowers it: the head
// of an `if` or a `switch`, the parts of a `for`, a switch's labels,
// `[[fallthrough]];`, the arms of a returned value a condition selects, and the
// value of a logical operator a runtime expression uses (C++ [stmt.select],
// [stmt.switch], [stmt.for], [expr.cond], [expr.log.and], [expr.log.or]).
// Nothing here decides what a statement means; the body lowering
// (lowering.hpp) lowers it from what this reads.

#include "cppl/clang/ast.hpp"

#include <clang-c/CXFile.h>
#include <clang-c/Index.h>
#include <optional>
#include <string>
#include <vector>

namespace cppl::clangbridge::detail {

// Where a location is in the file its translation unit reads, so the head of
// a statement and its parts can be compared.
struct FilePosition {
    CXFile file = nullptr;
    unsigned offset = 0;
};

[[nodiscard]] FilePosition start_of(CXCursor cursor);

// Whether `position` stands in `file` before `offset`.
[[nodiscard]] bool before(const FilePosition& position, CXFile file, unsigned offset);

// Whether `position` stands in `file` at `offset`.
[[nodiscard]] bool stands_at(const FilePosition& position, CXFile file, unsigned offset);

// The head of an `if` or a `switch`, read from its tokens (C++ [stmt.select]):
// `if constexpr`, `if consteval`, and in the parentheses after the keyword,
// where they open and close and the `;` that ends an init-statement directly
// inside them. libclang does not expose a switch's init-statement as a child
// at all, and lists an `if`'s where the condition otherwise stands, so the
// head is what says which part is which.
struct SelectionHead {
    bool constant = false;  // `if constexpr`
    bool immediate = false; // `if consteval` or `if !consteval`, which has no parentheses
    CXFile file = nullptr;
    unsigned first = 0; // where the first token inside the parentheses stands
    std::optional<unsigned> separator;
    unsigned close = 0;
    // The parentheses hold one fold expression and nothing else, `if (((v >
    // 0) && ...))`, which Clang instantiates without the fold's own
    // parentheses: the condition then starts inside them (C++
    // [expr.prim.fold]).
    bool fold = false;
};

// Whether the part at `position` is the condition a fold expression that is
// the whole head was instantiated as: it stands inside the head, after the
// fold's opening parenthesis.
[[nodiscard]] bool within_fold(const FilePosition& position, const SelectionHead& head);

// Nothing when the head cannot be read, which the caller refuses rather than
// guessing.
[[nodiscard]] std::optional<SelectionHead> selection_head(CXCursor statement);

// Whether a range-based `for` states an init-statement before its loop
// variable, or has a head that cannot be read (range_for.cpp).
[[nodiscard]] bool range_for_initializes(CXCursor statement);

[[nodiscard]] bool is_switch_label(CXCursor statement);

// Whether a `case` or `default` label of the switch being lowered stands
// somewhere in `root` (C++ [stmt.switch]): a nested switch and a lambda own
// the labels inside them. Such a label is a way into the middle of `root`
// that only lowering `root` from its start would never take.
[[nodiscard]] bool holds_switch_label(CXCursor root, unsigned depth = 0);

// Whether `statement` is `[[fallthrough]];`, an empty statement that says a
// label is reached by falling into it (C++ [dcl.attr.fallthrough]). Any other
// attribute on an empty statement, such as `[[assume(e)]]`, is not this one.
[[nodiscard]] bool is_fallthrough(CXCursor statement);

// The statement `[[likely]]` or `[[unlikely]]` marks, where `statement` is one
// so marked and by nothing else. Either says only that a path through it is
// more or less probable, and the statement it marks is executed as written
// (C++ [dcl.attr.likelihood]), so it is lowered as that statement. Nothing for
// any other statement, or one carrying another attribute.
[[nodiscard]] std::optional<CXCursor> likelihood_marked(CXCursor statement);

// The attribute specifiers a statement begins with, as written, such as
// `[[assume(n > 0)]]`, for a diagnostic naming them. Nothing where it begins
// with none.
[[nodiscard]] std::optional<std::string> statement_attributes(CXCursor statement);

// Whether `statement` is a comma fold over an empty pack, which C++ gives the
// value `void()`: it evaluates nothing (C++ [temp.variadic], SPEC.md G.10).
// Clang instantiates it as a `void` expression with no operands spelled by
// the fold's ellipsis alone.
[[nodiscard]] bool is_empty_comma_fold(CXCursor statement);

// The parts of a `for` header. libclang omits an empty part instead of marking
// it, so each part is placed by where it starts relative to the header's two
// top-level semicolons.
struct ForParts {
    std::optional<CXCursor> initialization;
    std::optional<CXCursor> variable; // a variable the condition declares
    std::optional<CXCursor> condition;
    std::optional<CXCursor> increment;
    CXCursor body = clang_getNullCursor();
};

[[nodiscard]] std::optional<ForParts> for_parts(CXCursor statement);

// The arms of a returned scalar value that a condition selects between, seen
// through the parentheses and conversions that keep its value: `c ? a : b`;
// `a && b`, which is `a ? b : false`; and `a || b`, which is `a ? true : b`
// (C++ [expr.cond], [expr.log.and], [expr.log.or]). An arm with no cursor is
// the constant, which no expression of the program writes.
struct SelectedValue {
    CXCursor condition = clang_getNullCursor();
    std::optional<CXCursor> when_true;
    std::optional<CXCursor> when_false;
    Expr constant;
    CXCursor selection = clang_getNullCursor(); // the `?:`, `&&` or `||` itself
    // The full scalar expression is split before lowering either arm.
    // Its condition runs once, with its own effects (SPEC: EXPR-015).
    bool sequenced = false;
};

[[nodiscard]] std::optional<SelectedValue> selected_value(CXCursor value);

// The expression evaluated before any other part of this statement.
[[nodiscard]] std::optional<CXCursor> throwing_value(CXCursor statement, bool ordered_assignment);

// The arm a route evaluates in place of `selection`: a cursor, or else the
// constant no expression of the program writes. `lowered` marks a value an
// effect lowered before the statement yielded, which nothing in it remains to
// evaluate; `read` is set where the value is substituted for its cursor.
struct ChosenArm {
    CXCursor selection = clang_getNullCursor();
    std::optional<CXCursor> arm;
    Expr constant;
    bool lowered = false;
    mutable bool read = false;
    bool sequenced = false;
};

// The next selected value a statement computes that is a floating value, or whose
// arm reads storage through a subscript or a pointer or selects one, and of which
// the route being lowered, having taken the arms `chosen`, has not chosen an arm:
// the statement's whole value, or one standing anywhere C++ evaluates it whatever
// the selection does -- an operand, a call's argument, a member's initializer --
// in the order C++ evaluates them, and inside an arm the route chose. The
// statement is a declaration of one local, an assignment, a compound assignment,
// a call or a return whose value is not itself a selection, which the return
// lowers arm by arm. The statement is then lowered once on each route the
// selection's condition selects, with the arm that route evaluates in place of
// the selection, so what the arm reads owes its bound or capability on that route
// alone. Within one statement only its outermost call may write, so every
// condition reads the state before it, as C++ reads it. A value of a class the
// statement initializes a local from, assigns or returns is one wherever a
// condition selects it (`selected_object`).
[[nodiscard]] std::optional<SelectedValue> selected_reading(CXCursor statement, const std::vector<ChosenArm>& chosen);

// The same selection inside `operand`, which is evaluated by itself
// (operand_orders.cpp).
[[nodiscard]] std::optional<SelectedValue> selected_operand(CXCursor operand, const std::vector<ChosenArm>& chosen);

// The arms of a value of a class or an array, each tracked member by member,
// that a condition selects between, `c ? a : b`, seen through the copies and
// moves C++ defines memberwise (selected_objects.cpp). Such a value is never one
// term: the statement computing it is lowered once for each arm, which may be
// a braced list, a construction or a call.
[[nodiscard]] std::optional<SelectedValue> selected_object(CXCursor value);

// The expression that gives the object `value` gives on the route having taken
// the arms `chosen`: where `value` is such a selection the arm taken, or the arm
// taken of that one, and `value` itself otherwise.
[[nodiscard]] CXCursor given_object(CXCursor value, const std::vector<ChosenArm>& chosen);

// The arm `chosen` holds for `selection` on this route, if any.
[[nodiscard]] const ChosenArm* chosen_for(const std::vector<ChosenArm>& chosen, CXCursor selection);

// A value a body's code computes, with every logical operator it uses as a
// value, `a && b` and `a || b`, written as the conditional C++ evaluates:
// `a ? b : false` and `a ? true : b` ([expr.log.and], [expr.log.or]). The
// second operand is then an arm the first selects, so an operation in it owes
// its conditions only where it is evaluated, as an arm of `?:` does. A
// `clause`, or a definition the formal core reads, keeps them as the
// connectives a specification states (SPEC.md 7.6, 7.8). A condition a path
// is taken on never reaches here as one value: it is split into the routes it
// selects first.
[[nodiscard]] Expr runtime_value(Expr value, bool clause);

} // namespace cppl::clangbridge::detail
