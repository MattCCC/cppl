// Owning and discriminated storage: Box, unique_ptr, optional, expected,
// variant and shared identity.
#include "cppl/kernel/box.hpp"
#include "prelude.hpp"

#include <cstdint>
#include <expected>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::kernel::probe {

namespace {

struct Leaf {
    std::uint32_t value = 0;

    friend bool operator==(const Leaf&, const Leaf&) = default;
};

struct Branch {
    std::uint32_t left = 0;
    std::uint32_t right = 0;

    friend bool operator==(const Branch&, const Branch&) = default;
};

using Shape = std::variant<Leaf, Branch>;

struct Failure {
    std::uint32_t code = 0;
};

std::expected<std::uint32_t, Failure> halved(std::uint32_t value) {
    if (value % 2U != 0U)
        return std::unexpected(Failure{value});
    return value / 2U;
}

std::uint32_t measure(const Shape& shape) {
    return std::visit(
        [&](const auto& node) -> std::uint32_t {
            using Node = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<Node, Leaf>)
                return node.value;
            else
                return node.left * 16U + node.right;
        },
        shape);
}

} // namespace

// Two boxes; a moved-from one throws when it is read and can be assigned.
Wide box_script(Wide script, Wide length, Wide) {
    Box<Leaf> first(Leaf{1});
    Box<Leaf> second(Leaf{2});
    Log log;
    Wide rest = script;
    for (std::uint32_t i = 0; i < length; ++i) {
        const auto operation = static_cast<std::uint32_t>(rest % 8);
        rest = rest / 8;
        try {
            switch (operation) {
                case 0U:
                    first = second;
                    break;
                case 1U:
                    second = first;
                    break;
                case 2U:
                    first = std::move(second);
                    break;
                case 3U:
                    second = std::move(first);
                    break;
                case 4U:
                    first = Box<Leaf>(Leaf{i + 3U});
                    break;
                case 5U:
                    note(log, first->value);
                    break;
                case 6U:
                    note(log, (*second).value);
                    break;
                default:
                    note(log, first == second ? 14U : 13U);
            }
        } catch (const InvalidBoxAccess&) {
            note(log, 15);
        }
    }
    return log.events;
}

Wide box_copies_deeply(Wide a, Wide, Wide) {
    const Box<Leaf> original(Leaf{static_cast<std::uint32_t>(a)});
    const Box<Leaf> copied = original;
    const bool apart = original.get_if() != copied.get_if();
    return static_cast<Wide>(copied->value) * 4 + static_cast<Wide>(original == copied) * 2 + static_cast<Wide>(apart);
}

Wide optional_script(Wide script, Wide length, Wide) {
    std::optional<std::uint32_t> slot;
    Log log;
    Wide rest = script;
    for (std::uint32_t i = 0; i < length; ++i) {
        const auto operation = static_cast<std::uint32_t>(rest % 6);
        rest = rest / 6;
        switch (operation) {
            case 0U:
                slot = i + 1U;
                break;
            case 1U:
                slot = std::nullopt;
                break;
            case 2U:
                note(log, *slot);
                break;
            case 3U:
                note(log, slot.has_value() ? 14U : 13U);
                break;
            case 4U: {
                const std::optional<std::uint32_t> copied = slot;
                if (copied)
                    note(log, *copied);
                break;
            }
            default:
                *slot += 4U;
        }
    }
    return log.events;
}

Wide optional_comparison(Wide a, Wide b, Wide) {
    std::optional<std::uint32_t> left;
    std::optional<std::uint32_t> right;
    if (a >= 0)
        left = static_cast<std::uint32_t>(a);
    if (b >= 0)
        right = static_cast<std::uint32_t>(b);
    return static_cast<Wide>(left == right) + static_cast<Wide>(left == 1U) * 2;
}

Wide expected_access(Wide a, Wide b, Wide) {
    const auto outcome = halved(static_cast<std::uint32_t>(a));
    if (b == 0)
        return static_cast<Wide>(outcome.has_value());
    if (b == 1)
        return static_cast<Wide>(*outcome);
    return static_cast<Wide>(outcome.error().code);
}

Wide variant_script(Wide script, Wide length, Wide) {
    Shape shape;
    Log log;
    Wide rest = script;
    for (std::uint32_t i = 0; i < length; ++i) {
        const auto operation = static_cast<std::uint32_t>(rest % 7);
        rest = rest / 7;
        switch (operation) {
            case 0U: {
                const Shape leaf = Leaf{i + 1U};
                shape = leaf;
                break;
            }
            case 1U: {
                const Shape branch = Branch{i + 1U, 2U};
                shape = branch;
                break;
            }
            case 2U:
                note(log, static_cast<std::uint32_t>(shape.index()) + 8U);
                break;
            case 3U:
                note(log, std::holds_alternative<Branch>(shape) ? 14U : 13U);
                break;
            case 4U:
                note(log, std::get<Leaf>(shape).value);
                break;
            case 5U: {
                const auto* branch = std::get_if<Branch>(&shape);
                note(log, branch == nullptr ? 15U : static_cast<std::uint32_t>(branch->left));
                break;
            }
            default:
                note(log, measure(shape) % 16U);
        }
    }
    return log.events;
}

Wide variant_wrong_alternative(Wide a, Wide, Wide) {
    Shape shape = Leaf{3U};
    const Shape branch = Branch{4U, 5U};
    if (a != 0)
        shape = branch;
    return static_cast<Wide>(std::get<Branch>(shape).right);
}

// A pointer into an alternative dies when the variant holds another one.
Wide variant_reference_validity(Wide a, Wide, Wide) {
    Shape shape = Leaf{3U};
    const Shape branch = Branch{4U, 5U};
    const auto* leaf = std::get_if<Leaf>(&shape);
    if (a != 0)
        shape = branch;
    return static_cast<Wide>(leaf->value);
}

Wide variant_comparison(Wide a, Wide b, Wide) {
    Shape left = Leaf{static_cast<std::uint32_t>(a)};
    Shape right = Leaf{static_cast<std::uint32_t>(b)};
    const Shape other_left = Branch{1U, static_cast<std::uint32_t>(a)};
    const Shape other_right = Branch{1U, static_cast<std::uint32_t>(b)};
    if (a > 1)
        left = other_left;
    if (b > 1)
        right = other_right;
    return static_cast<Wide>(left == right);
}

Wide unique_ownership(Wide a, Wide, Wide) {
    std::unique_ptr<Leaf> owner = std::make_unique<Leaf>(Leaf{7U});
    const Leaf* observed = owner.get();
    if (a == 1)
        owner = std::make_unique<Leaf>(Leaf{8U});
    if (a == 2)
        return static_cast<Wide>(owner->value) * 2 + static_cast<Wide>(observed == owner.get());
    return static_cast<Wide>(observed->value);
}

Wide shared_identity(Wide a, Wide, Wide) {
    const std::shared_ptr<const std::uint8_t> first = std::make_shared<const std::uint8_t>();
    const std::shared_ptr<const std::uint8_t> second = std::make_shared<const std::uint8_t>();
    std::shared_ptr<const std::uint8_t> third = first;
    if (a != 0)
        third.reset();
    return static_cast<Wide>(first == second) * 4 + static_cast<Wide>(first == third) * 2;
}

Wide nested_copies(Wide a, Wide, Wide) {
    std::vector<Box<Leaf>> items;
    items.push_back(Box<Leaf>(Leaf{1U}));
    items.push_back(Box<Leaf>(Leaf{2U}));
    const auto copied = items;
    items[0] = Box<Leaf>(Leaf{static_cast<std::uint32_t>(a)});
    return static_cast<Wide>(copied[0]->value * 256U + copied[1]->value * 16U + items[0]->value) * 2 +
           static_cast<Wide>(copied == items);
}

Wide variant_converting_assignment(Wide a, Wide, Wide) {
    Shape shape;
    shape = Branch{static_cast<std::uint32_t>(a), 2U};
    return static_cast<Wide>(measure(shape));
}

Wide direct_copy(Wide a, Wide, Wide) {
    const Box<Leaf> original(Leaf{static_cast<std::uint32_t>(a)});
    const Box<Leaf> copied(original);
    return static_cast<Wide>(copied->value);
}

Wide shared_null_comparison(Wide, Wide, Wide) {
    const std::shared_ptr<const std::uint8_t> held = std::make_shared<const std::uint8_t>();
    return static_cast<Wide>(held == nullptr);
}

} // namespace cppl::kernel::probe
