// Owning and discriminated storage: [unique.ptr], [optional], [expected],
// [variant], [util.smartptr.shared], and Box by the contract box.hpp states:
// copies are deep, a moved-from box is empty, and reading an empty one throws.
#include "integer.hpp"
#include "rows.hpp"
#include "scripts.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace semantics::reference {

namespace {

Outcome box_history(const std::vector<std::int64_t>& operations) {
    constexpr std::int64_t threw = 15;
    using Slot = std::optional<std::int64_t>;
    Slot first = 1;
    Slot second = 2;
    Events events;
    const auto copy = [&](Slot& target, const Slot& source) {
        if (source)
            target = *source;
        else
            events << threw;
    };
    const auto move = [](Slot& target, Slot& source) {
        target = source;
        source.reset();
    };
    const auto read = [&](const Slot& slot) {
        events << (slot ? *slot : threw);
    };
    std::int64_t i = 0;
    for (const std::int64_t operation : operations) {
        switch (operation) {
            case 0:
                copy(first, second);
                break;
            case 1:
                copy(second, first);
                break;
            case 2:
                move(first, second);
                break;
            case 3:
                move(second, first);
                break;
            case 4:
                first = i + 3;
                break;
            case 5:
                read(first);
                break;
            case 6:
                read(second);
                break;
            default:
                events << (!first || !second ? threw : *first == *second ? 14 : 13);
        }
        ++i;
    }
    return Outcome::value(events.number());
}

Outcome optional_history(const std::vector<std::int64_t>& operations) {
    constexpr std::int64_t nothing = -1;
    std::int64_t slot = nothing;
    Events events;
    std::int64_t i = 0;
    for (const std::int64_t operation : operations) {
        // [optional.observe]/1: *slot requires a contained value.
        if ((operation == 2 || operation == 5) && slot == nothing)
            return Outcome::undefined();
        if (operation == 0)
            slot = i + 1;
        else if (operation == 1)
            slot = nothing;
        else if (operation == 2 || (operation == 4 && slot != nothing))
            events << slot;
        else if (operation == 3)
            events << (slot == nothing ? 13 : 14);
        else if (operation == 5)
            slot += 4;
        ++i;
    }
    return Outcome::value(events.number());
}

// A variant is the index it holds and the two numbers a Branch has; a Leaf
// uses the first. A failed std::get is stated by the caller.
struct Shape {
    std::int64_t index = 0;
    std::int64_t left = 0;
    std::int64_t right = 0;
};

Outcome variant_history(const std::vector<std::int64_t>& operations) {
    Shape shape;
    Events events;
    std::int64_t i = 0;
    for (const std::int64_t operation : operations) {
        switch (operation) {
            case 0:
                shape = {0, i + 1, 0};
                break;
            case 1:
                shape = {1, i + 1, 2};
                break;
            case 2:
                events << shape.index + 8;
                break;
            case 3:
                events << 13 + shape.index;
                break;
            case 4:
                // [variant.get]/4
                if (shape.index != 0)
                    return Outcome::raised("variant");
                events << shape.left;
                break;
            case 5:
                events << (shape.index == 0 ? 15 : shape.left);
                break;
            default:
                events << (shape.index == 0 ? shape.left : shape.left * 16 + shape.right) % 16;
        }
        ++i;
    }
    return Outcome::value(events.number());
}

} // namespace

void storage(Rows& rows, Random random, std::int64_t samples) {
    enumerate(rows, "box_script", 8, 3, 4, 14, random, samples * 50, std::nullopt, box_history);
    enumerate(rows, "optional_script", 6, 4, 5, 14, random, samples * 50, std::nullopt, optional_history);
    enumerate(rows, "variant_script", 7, 3, 4, 14, random, samples * 50, std::nullopt, variant_history);

    for (const std::int64_t a : {0, 1, 200})
        rows.value("box_copies_deeply", {a}, a * 4 + 2 + 1);
    for (std::int64_t a = -1; a < 3; ++a)
        for (std::int64_t b = -1; b < 3; ++b)
            // [optional.relops]/1, [optional.comp.with.t]/1
            rows.value("optional_comparison", {a, b}, (a == b ? 1 : 0) + (a == 1 ? 2 : 0));
    for (std::int64_t a = 0; a < 6; ++a) {
        const bool even = a % 2 == 0;
        rows.value("expected_access", {a, 0}, even ? 1 : 0);
        // [expected.object.obs]/6-8, 17
        rows.state("expected_access", {a, 1}, even ? Outcome::value(a / 2) : Outcome::undefined());
        rows.state("expected_access", {a, 2}, even ? Outcome::undefined() : Outcome::value(a));
    }
    rows.state("variant_wrong_alternative", {0}, Outcome::raised("variant"));
    rows.value("variant_wrong_alternative", {1}, 5);
    // [variant.assign]: another alternative ends the lifetime of the first.
    rows.value("variant_reference_validity", {0}, 3);
    rows.state("variant_reference_validity", {1}, Outcome::undefined());
    for (std::int64_t a = 0; a < 4; ++a)
        for (std::int64_t b = 0; b < 4; ++b)
            rows.value("variant_comparison", {a, b}, a == b ? 1 : 0);
    // [unique.ptr.single.asgn]: assigning ends the life of the old object.
    rows.value("unique_ownership", {0}, 7);
    rows.state("unique_ownership", {1}, Outcome::undefined());
    rows.value("unique_ownership", {2}, 15);
    rows.value("shared_identity", {0}, 2);
    rows.value("shared_identity", {1}, 0);
    // [util.smartptr.shared.cmp]: make_shared never gives a null pointer.
    rows.value("shared_null_comparison", {}, 0);
    for (const std::int64_t a : {0, 3}) {
        rows.value("variant_converting_assignment", {a}, a * 16 + 2);
        rows.value("direct_copy", {a}, a);
    }
    for (const std::int64_t a : {1, 2, 9})
        rows.value("nested_copies", {a}, (256 + 2 * 16 + a) * 2 + (a == 1 ? 1 : 0));
}

} // namespace semantics::reference
