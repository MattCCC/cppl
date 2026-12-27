// The forms of probes/forms.cpp: [alg.merge], [range.reverse], [vector],
// [array], [string.view], [expr.prim.lambda.capture], [stmt.return],
// [variant.get], [except.handle] and [stmt.while].
#include "integer.hpp"
#include "rows.hpp"

#include <cstddef>
#include <cstdint>
#include <vector>

namespace semantics::reference {

void forms(Rows& rows) {
    // [alg.merge]/6: stable, and equivalent elements of the first range first.
    // The precondition is that each range is sorted.
    for (std::int64_t left = 0; left < 4; ++left)
        for (std::int64_t right = 0; right < 4; ++right) {
            const std::vector<std::int64_t> first{left % 2 * 8 + 1, left * 8 + 2};
            const std::vector<std::int64_t> second{right % 2 * 8 + 3, right * 8 + 4};
            Integer folded = 1;
            for (std::int64_t key = 0; key < 4; ++key)
                for (const auto& range : {first, second})
                    for (const std::int64_t item : range)
                        if (item / 8 == key)
                            folded = folded * 64 + item;
            rows.value("merged_ranges", {left, right}, folded);
        }
    for (std::int64_t count = 0; count < 5; ++count) {
        Events events;
        for (std::int64_t item = count; item > 0; --item)
            events << item;
        for (std::int64_t item = 1; item <= count; ++item)
            events << item + 8;
        rows.value("reversed_range", {count}, events.number());
    }
    for (const std::int64_t a : {0, 1, 255})
        for (const std::int64_t b : {-3, 0, 100})
            rows.value("pair_emplacement", {a, b}, Integer(a) * 65536 + b * 256 - b);
    for (std::int64_t a = 0; a < 4; ++a)
        for (std::int64_t b = 0; b < 4; ++b) {
            Events events;
            events << a << b;
            rows.value("array_elements", {a, b}, events.number());
            rows.value("captured_this", {a, b}, (a + b) * 256 + (a + b + 1));
            // [intro.execution]/10,12. In add(1U) * 16U + total the read
            // of total may precede or follow the invocation of the lambda.
            const Integer before = a + b;
            const Integer after = before + 1;
            const Integer prefix = before * 256 + after * 16;
            rows.state(Tier::Formal, "captured_by_name", {a, b},
                       {Outcome::value(prefix + after), Outcome::value(prefix + before)});
            // [map.modifiers]: the first emplacement of a key stands.
            Integer folded = 1;
            for (std::int64_t key = 0; key < 4; ++key)
                if (key == a || key == b)
                    folded = folded * 64 + (key * 8 + (key == a ? 1 : 2));
            rows.value("rows_of_map", {a, b}, folded);
        }
    for (std::int64_t index = 0; index < 32; ++index)
        rows.value("view_of_characters", {index}, index % 16 == 10 ? 2 : index % 16 == 0 ? 1 : 0);
    for (std::int64_t value = 0; value < 6; ++value) {
        rows.value("empty_braces_returned", {value}, value > 2 ? value : 100);
        rows.value("caught_variant_access", {value, 0}, value);
        rows.value("caught_variant_access", {value, 1}, 99);
        rows.value("checked_statically", {value}, value);
        rows.value("address_of", {value}, value * 2 + 1);
    }
    for (std::int64_t length = 0; length < 4; ++length) {
        Events events;
        for (std::int64_t value = length; value > 0; --value)
            events << value;
        rows.value("while_declaration", {length}, events.number());
    }
}

} // namespace semantics::reference
