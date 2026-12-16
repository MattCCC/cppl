// What an allocation failure may leave behind. How many allocations an
// operation makes is the library's business, so each row lists every state the
// exception guarantees permit when any one of them is refused; that nothing
// was refused is one of them.
//
//   [vector.modifiers]/2    push_back has no effect if it throws
//   [associative.reqmts.except]/2  nor has a map's emplace of one element
//   [except.ctor]           what was built before the failure is destroyed
//   box.hpp                 assignment makes the copy before it drops the old
#include "integer.hpp"
#include "rows.hpp"

#include <cstdint>
#include <vector>

namespace semantics::reference {

namespace {

Integer content(std::int64_t count) {
    Integer result = count;
    for (std::int64_t i = 1; i <= count; ++i)
        result = result * 16 + i;
    return result;
}

} // namespace

void exhaustion(Rows& rows) {
    for (std::int64_t count = 0; count < 6; ++count) {
        std::vector<Outcome> grown{Outcome::value(content(count) * 2)};
        std::vector<Outcome> inserted;
        for (std::int64_t done = 0; done <= count; ++done) {
            if (done < count)
                grown.push_back(Outcome::value(content(done) * 2 + 1));
            Events events;
            if (done < count)
                events << 15;
            for (std::int64_t key = 0; key < done; ++key)
                events << key + key + 1;
            inserted.push_back(Outcome::value(events.number()));
        }
        rows.state(Tier::Sweep, "vector_growth_refused", {count}, grown);
        rows.state(Tier::Sweep, "map_insertion_refused", {count}, inserted);

        std::vector<Outcome> copied{Outcome::value((content(count) * 65536 * 65536 + content(count)) * 2)};
        if (count > 0)
            copied.push_back(Outcome::value(content(count) * 65536 * 65536 * 2 + 1));
        // The reserve before the copy is not guarded.
        copied.push_back(Outcome::raised("allocation"));
        rows.state(Tier::Sweep, "vector_copy_refused", {count}, copied);
    }
    for (const std::int64_t a : {1, 7})
        for (const std::int64_t b : {1, 9})
            rows.state(Tier::Sweep, "box_assignment_refused", {a, b},
                       {Outcome::value((b * 256 + b) * 2), Outcome::value((a * 256 + b) * 2 + 1),
                        Outcome::raised("allocation")});
    for (const std::int64_t a : {0, 5})
        rows.state(Tier::Sweep, "failure_escapes", {a}, {Outcome::value(a + 2 + 29), Outcome::raised("allocation")});
    for (const std::int64_t a : {1, 3}) {
        const std::int64_t first = 1 + a;
        const std::int64_t second = 2 + a + 1;
        rows.state(Tier::Sweep, "partial_copy_refused", {a},
                   {Outcome::value((((2 * 16 + 2) * 16 + first) * 16 + second) * 2),
                    Outcome::value(((2 * 16 * 16 + first) * 16 + second) * 2 + 1),
                    Outcome::value((1 * 16 * 16 + first) * 2 + 1), Outcome::value(1)});
    }
    Events finished;
    finished << 7 << 3 << 2 << 1;
    Events second_refused;
    second_refused << 2 << 1 << 15;
    Events first_refused;
    first_refused << 1 << 15;
    rows.state(Tier::Sweep, "unwinding_after_refusal", {},
               {Outcome::value(finished.number()), Outcome::value(second_refused.number()),
                Outcome::value(first_refused.number())});
}

} // namespace semantics::reference
