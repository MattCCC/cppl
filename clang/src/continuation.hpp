#pragma once

#include "closures.hpp"
#include "cppl/clang/ast.hpp"
#include "places.hpp"
#include "sequences.hpp"
#include "statements.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <vector>

namespace cppl::clangbridge::detail {

// What remains to be executed after the statement being lowered: the rest of
// its block, and whatever follows the blocks enclosing it. A branch lowers this
// continuation once per arm, under the versions that arm established, which is
// what makes a local's value path-sensitive without any merge rule.
struct LoopFrame;

struct LoopHeader;

struct SwitchHeader;

struct SwitchFrame;

struct IfHeader;

struct LoopDecision;

struct InlineFrame;

// A range-based `for` being lowered: what the loop machinery advances in place
// of a written condition and increment (SPEC.md LOOP-004, STMT-005).
//
// C++ iterates the range from its beginning to its end, both taken once before
// the first iteration ([stmt.ranged]). Over a range this implementation models
// -- a vector, a string or a span this body names, or an array local -- that is
// one element per position from 0 to the length, in order, so the iteration is
// lowered as a position this body names nowhere: 0 before the loop, below the
// length at every head that runs an iteration, one more at each iteration's end.
struct RangeIteration {
    CXCursor statement = clang_getNullCursor();
    CXCursor variable = clang_getNullCursor(); // the loop variable's declaration
    std::string range;                         // how the range is written, for diagnostics
    std::size_t position = 0;                  // the hidden position's entry in the locals
    Type position_type;
    // A vector, a string or a span, whose elements a region names; otherwise an
    // array, whose element at the position is the place `path` leads to in the
    // object `array` declares, its steps before the last that select at a term
    // selecting at `terms`.
    bool sequence = false;
    ElementRegion region;
    CXCursor array = clang_getNullCursor();
    std::vector<PlaceStep> path;
    std::vector<Expr> terms;
    std::int64_t extent = 0;
    // The loop variable is declared as a local is, from the element the hidden
    // variable walking the array is at: where the element is a record or an
    // array, or storage a pointer designates (range_elements.cpp).
    bool declared = false;
    Type element;       // with the refinements the element type names
    Type variable_type; // the loop variable's, or its referent's, with its refinements
    bool reference = false;
    bool writable = false; // a reference to non-const
    // The sequence roots whose storage generation the iteration stands on: the
    // container the elements belong to, and a span ranged over.
    std::vector<std::size_t> watched;
};

struct Continuation {
    const Continuation* outer = nullptr;
    const std::vector<CXCursor>* statements = nullptr;
    std::size_t index = 0;

    // In place of statements: the end of one iteration of a loop, before or
    // after its increment, or a `for` loop whose initialization is done.
    const LoopFrame* iteration = nullptr;
    bool after_increment = false;
    const LoopHeader* header = nullptr;

    // In place of statements: a `switch` whose condition variable is declared
    // and which now dispatches, or the end of a switch's body, which goes on
    // with what follows the switch, outside it.
    const SwitchHeader* dispatch = nullptr;
    const SwitchFrame* left = nullptr;

    // In place of statements: an `if` whose init-statement and condition
    // variable have run, which now decides between its branches.
    const IfHeader* branch = nullptr;

    // In place of statements: a loop's head whose condition variable is
    // declared, which now decides whether an iteration runs.
    const LoopDecision* decision = nullptr;

    // With `statements`, the body of a switch: the positions a `case` or
    // `default` label leads into, which a jump reaches whatever stands before
    // them.
    const std::vector<std::size_t>* labels = nullptr;

    // In place of statements: the end of a lambda's body lowered where a call
    // of it stands, from which the caller resumes.
    InlineFrame* inlined = nullptr;

    // Where the function ends after a handler of a constructor's or a
    // destructor's function-try-block: the statements of that handler, whose
    // end throws the exception it caught again (function_try.hpp).
    const std::vector<CXCursor>* rethrows = nullptr;
};

// A lambda's body being lowered where a call of it stands (SPEC.md EXPR-029,
// F.13): what follows the call in the caller, which the lambda's return
// resumes with the value it returns, and the caller's own state that the
// body's lowering sets aside while it runs (closure_lowering.cpp).
struct InlineFrame {
    CXCursor call = clang_getNullCursor();
    CXCursor lambda = clang_getNullCursor();
    CXCursor call_operator = clang_getNullCursor();
    Type result;      // what the call operator returns, with its refinements
    Type caller_type; // the result type of what the call stands in
    const std::function<std::optional<Expr>(const Locals&, Expr)>* resume = nullptr;
    // The lambda's copies, which the names of the variables they copy mean
    // while its body runs, and whether they mean them where the lowering
    // stands; and the lambdas whose bodies are being lowered around this one
    // that it is not written in, whose copies its names do not mean.
    std::vector<CapturedCopy> copies;
    bool in_view = false;
    std::vector<InlineFrame*> set_aside;
    // The arms chosen on the other side: the caller's while the body runs,
    // the body's while the caller resumes.
    std::vector<ChosenArm> arms;
    // The entries, the loops and the switches the call stands in: those past
    // them are the body's own, which the caller resumes outside of.
    std::size_t locals_outside = 0;
    std::size_t loops_outside = 0;
    std::size_t switches_outside = 0;
};

// A loop about to be entered.
struct LoopHeader {
    CXCursor statement = clang_getNullCursor();
    CXCursor condition = clang_getNullCursor(); // null for a `for` without one
    CXCursor body = clang_getNullCursor();
    std::optional<CXCursor> increment;
    const Continuation* exit = nullptr; // what follows the loop
    // A `do` loop: the body runs first, and the condition decides at the end
    // of each iteration whether another begins (SPEC.md LOOP-003).
    bool condition_last = false;
    // A range-based `for`, iterated in place of a condition and an increment.
    const RangeIteration* range = nullptr;
    // The variable a `while` or `for` condition declares, declared anew at each
    // iteration's head, before the condition tests it (C++ [stmt.while]).
    CXCursor variable = clang_getNullCursor();
};

// What a loop's head decides once its condition variable is declared: the
// condition, an iteration from that state, and what follows the loop.
struct LoopDecision {
    CXCursor condition = clang_getNullCursor();
    const std::function<std::optional<Expr>(const Locals&)>* iterate = nullptr;
    const std::function<std::optional<Expr>(const Locals&)>* leave = nullptr;
};

// A loop whose body is being lowered.
struct LoopFrame {
    std::uint32_t id = 0;
    CXCursor statement = clang_getNullCursor();
    Locals head;                      // the locals at the head, each carried one at its head version
    std::vector<std::size_t> carried; // positions in `head` that the loop writes
    std::optional<CXCursor> increment;
    const Continuation* exit = nullptr;
    std::size_t frames_outside = 0; // the enclosing loops, for a `break` into what follows
    CXCursor condition = clang_getNullCursor();
    bool condition_last = false;
    const RangeIteration* range = nullptr;
};

// A `switch` about to dispatch on its condition (C++ [stmt.switch]).
struct SwitchHeader {
    CXCursor statement = clang_getNullCursor();
    CXCursor condition = clang_getNullCursor();
    CXCursor body = clang_getNullCursor();
    const Continuation* exit = nullptr; // what follows the switch
};

// An `if` about to decide between its branches (C++ [stmt.if]).
struct IfHeader {
    CXCursor statement = clang_getNullCursor();
    std::vector<CXCursor> parts; // the condition, the branch it selects, and the other branch if written
    const Continuation* exit = nullptr;
    bool constant = false; // `if constexpr`
};

// A switch whose body is being lowered: where a `break` belonging to it goes.
// A `break` belongs to the innermost loop or switch enclosing it, and a switch
// is innermost when no loop was entered after it.
struct SwitchFrame {
    const Continuation* exit = nullptr;
    std::size_t loops_outside = 0;    // the loops enclosing the switch
    std::size_t switches_outside = 0; // the switches enclosing it
};

} // namespace cppl::clangbridge::detail
