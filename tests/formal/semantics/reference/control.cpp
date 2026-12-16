// Statements ([stmt]), scopes and references, written as tables of what each
// path of probes/control.cpp does rather than as the same control flow.
#include "integer.hpp"
#include "rows.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace semantics::reference {

namespace {

void note_all(Events& events, const std::vector<std::int64_t>& all) {
    for (const std::int64_t event : all)
        events << event;
}

void selection(Rows& rows) {
    // [stmt.switch]/6: control passes to the matching label and then on.
    const std::vector<std::vector<std::int64_t>> groups{{1, 2, 6}, {2, 6}, {3, 6},   {3, 6},
                                                        {4, 5, 6}, {5, 6}, {4, 5, 6}};
    for (std::size_t value = 0; value < groups.size(); ++value) {
        Events events;
        note_all(events, groups[value]);
        rows.value("switch_groups", {static_cast<std::int64_t>(value)}, events.number());
    }
    // [stmt.select]/2: an if with an initializer.
    for (std::int64_t a = 0; a < 5; ++a)
        for (std::int64_t b = 0; b < 2; ++b) {
            Events events;
            events << (a > 2 ? a : b == 1 ? 1 : 2);
            rows.value("condition_declaration", {a, b}, events.number());
        }
}

void iteration(Rows& rows) {
    // [stmt.break], [stmt.cont]: what is noted is every number below the bound
    // and below the break, other than the continued one. Where both name the
    // same number the continue is reached first, and the loop goes on.
    for (std::int64_t bound = 0; bound < 6; ++bound)
        for (std::int64_t skipped = 0; skipped < 6; ++skipped)
            for (std::int64_t last = 0; last < 6; ++last) {
                const std::int64_t end = last == skipped ? bound : std::min(bound, last);
                Events events;
                for (std::int64_t i = 0; i < end; ++i)
                    if (i != skipped)
                        events << i;
                events << 15;
                rows.value("loop_jumps", {bound, skipped, last}, events.number());
            }
    for (std::int64_t a = 0; a < 4; ++a)
        for (std::int64_t b = 0; b < 4; ++b) {
            Events events;
            for (const std::int64_t outer : {1, 2, 3})
                if (outer != b)
                    for (std::int64_t inner = 0; inner < std::min<std::int64_t>(a, 3); ++inner)
                        events << outer * 4 + inner;
            rows.value("nested_loop_jumps", {a, b}, events.number());
        }
    for (std::int64_t a = 0; a < 3; ++a) {
        Events events;
        for (std::int64_t i = 0; i < 4; ++i) {
            const std::int64_t label = (i + a) % 3;
            if (label == 2)
                events << 7;
            if (label != 0)
                events << i;
        }
        rows.value("switch_inside_loop", {a}, events.number());
    }
    for (const std::int64_t limit : {0, 1, 7, 8}) {
        Events events;
        for (std::int64_t i = 0; i <= std::min<std::int64_t>(limit, 7); ++i)
            events << i;
        rows.value("return_from_loop", {limit}, events.number() * 16 + (limit < 8 ? limit + 1 : 0));
    }
    // [stmt.ranged]
    for (std::int64_t size = 0; size < 5; ++size)
        for (std::int64_t added = 0; added < 4; ++added) {
            Events items;
            for (std::int64_t i = 1; i <= size; ++i)
                if (i + added != 5)
                    items << i + added;
            rows.value("range_over_vector", {size, added}, items.number());
            Events viewed;
            for (std::int64_t i = 0; i < size; ++i)
                viewed << i + added;
            viewed << size;
            rows.value("range_over_span", {size, added}, viewed.number());
        }
}

void names_and_references(Rows& rows) {
    for (std::int64_t a = 0; a < 4; ++a) {
        // [basic.scope.block]: the inner name hides the outer one.
        rows.value("shadowed_names", {a}, (5 + a) * 256 + a + 1);
        for (std::int64_t b = 0; b < 3; ++b) {
            // [dcl.ref]: both references name one of the two objects, so the
            // last write shows through them.
            const std::int64_t left = b != 0 ? 12 : a;
            const std::int64_t right = b != 0 ? a : 12;
            rows.value("reference_aliasing", {a, b}, left * 65536 + right * 256 + 12);
            rows.value("pointer_aliasing", {a, b}, b == 0 ? Integer(a) * 65536 + 5 : Integer(a + 4) * 65536 + 1);
            // [expr.unary.op]/1: indirection through a null pointer.
            rows.state("null_dereference", {a, b}, b == 0 ? Outcome::undefined() : Outcome::value(a));
            // [dcl.struct.bind]: `auto` binds a copy, `auto&` the object.
            rows.value("structured_binding", {a, b}, (a + 1) * 4096 + b * 256 + (a + 2) * 16 + b);
            // [expr.prim.lambda.capture]/12: a capture by reference.
            rows.value("lambda_captures", {a, b}, (a + b) * 65536 + (a + b + 1) * 256 + a + b + 1);
        }
    }
    Integer factorial = 1;
    for (std::int64_t n = 0; n < 9; ++n) {
        if (n > 0)
            factorial = factorial * n;
        rows.value("recursive_lambda", {n}, factorial);
    }
}

} // namespace

void control(Rows& rows) {
    selection(rows);
    iteration(rows);
    names_and_references(rows);
}

} // namespace semantics::reference
