// Destruction, exceptions and unwinding, and what runs without being named in
// the source.
//
//   [stmt.dcl]/2, [stmt.jump]/2   locals are destroyed in reverse on every exit
//   [except.ctor]/1-2             and while an exception unwinds
//   [except.handle]/3-4           the first handler whose type matches
//   [except.throw]/4              a throw without an operand rethrows
//   [except.spec]/5               leaving a noexcept function terminates
//   [stmt.return]/3               the result is made before the locals die
//   [basic.life]/7-8, [basic.indet]/2  uses after the end and before a value
//   [class.temporary]/4, [class.dtor]/14, [class.copy.elision]/1
#include "integer.hpp"
#include "rows.hpp"

#include <cstdint>
#include <vector>

namespace semantics::reference {

namespace {

// The events of leave(): path 0 returns early, 1 and 2 throw, 3 falls through.
Events left(std::int64_t path) {
    Events events;
    if (path != 0)
        events << 3;
    if (path > 2)
        events << 4;
    events << 2 << 1;
    return events;
}

} // namespace

void lifetime(Rows& rows) {
    for (std::int64_t path = 0; path < 4; ++path) {
        Events handled = left(path);
        handled << (path == 1 ? 7 : path == 2 ? 8 : 6);
        rows.value("destruction_order", {path}, handled.number());

        Events rethrown = left(path);
        if (path == 1)
            rethrown << 5 << 14;
        else
            rethrown << (path == 2 ? 13 : 12);
        rows.value("rethrown_exception", {path}, rethrown.number());

        rows.state("exception_escapes", {path},
                   path == 1   ? Outcome::raised("substitution")
                   : path == 2 ? Outcome::raised("box")
                               : Outcome::value(left(path).number()));
    }
    // Every loop of three by its first iteration: a = 0 breaks at once, a = n
    // continues iteration n - 1 from inside the inner block and then breaks.
    const std::vector<std::vector<std::int64_t>> scopes{{1, 7},
                                                        {8, 1, 2, 7},
                                                        {5, 8, 6, 1, 9, 2, 3, 7},
                                                        {5, 8, 6, 1, 5, 9, 6, 2, 10, 3, 7},
                                                        {5, 8, 6, 1, 5, 9, 6, 2, 5, 10, 6, 3, 7}};
    for (std::int64_t a = 0; a < 5; ++a) {
        Events events;
        for (const std::int64_t event : scopes.at(static_cast<std::size_t>(a)))
            events << event;
        rows.value("block_scopes", {a}, events.number());
        Events unwound;
        for (std::int64_t depth = 4; depth >= a; --depth)
            unwound << depth;
        unwound << 9 << 11;
        rows.value("unwinding_order", {a}, unwound.number());
    }
    Events quiet;
    quiet << 1;
    rows.value("noexcept_terminates", {0}, quiet.number());
    rows.state("noexcept_terminates", {1}, Outcome::terminated());
    Events late;
    late << 9;
    rows.value("return_before_destruction", {}, Integer(1) * 65536 + late.number());

    for (std::int64_t b = 0; b < 3; ++b) {
        rows.value("dangling_local", {0, b}, 103);
        rows.state("dangling_local", {1, b}, b == 1 ? Outcome::value(1) : Outcome::undefined());
        rows.state("uninitialized_read", {0, b}, Outcome::undefined());
        rows.value("uninitialized_read", {1, b}, b);
    }
}

void ownership(Rows& rows) {
    constexpr std::int64_t copied = 0;
    constexpr std::int64_t moved = 1;
    constexpr std::int64_t destroyed = 2;
    const auto event = [](std::int64_t value, std::int64_t kind) {
        return value * 4 + kind;
    };

    // The temporary dies at the end of the full-expression.
    Events temporary;
    temporary << event(1, destroyed) << 15;
    rows.value("temporary_lifetime", {}, temporary.number() * 16 + 1);

    // A prvalue initializes the member itself; members die in reverse.
    Events members;
    members << 15 << event(2, destroyed) << event(1, destroyed);
    rows.value("member_destruction", {}, members.number());

    // [expr.call]/6: when the parameter is destroyed is left open between the
    // return of the function and the end of the full-expression, which no event
    // of the probe separates.
    Events by_copy;
    by_copy << event(1, copied) << event(1, destroyed) << 1 << 1 << event(1, destroyed);
    rows.value("copied_and_moved", {0}, by_copy.number());
    Events by_move;
    by_move << event(1, moved) << event(1, destroyed) << 1 << 0 << event(0, destroyed);
    rows.value("copied_and_moved", {1}, by_move.number());

    Events elided;
    elided << 15 << event(1, destroyed);
    rows.value("elided_return", {}, elided.number());

    // [vector.overview]: the order in which a vector destroys its elements is
    // not specified; pop_back destroys the last one.
    Events forwards;
    forwards << 15 << event(1, destroyed) << event(2, destroyed);
    Events backwards;
    backwards << 15 << event(2, destroyed) << event(1, destroyed);
    rows.state(Tier::Formal, "element_destruction", {0},
               {Outcome::value(forwards.number()), Outcome::value(backwards.number())});
    Events popped;
    popped << event(2, destroyed) << 15 << event(1, destroyed);
    rows.value("element_destruction", {1}, popped.number());
}

} // namespace semantics::reference
