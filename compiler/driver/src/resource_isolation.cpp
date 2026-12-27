#include "resource_isolation.hpp"

#include <cstddef>
#include <functional>
#include <span>
#include <string>
#include <utility>
#include <vector>

namespace cppl::driver::detail {

std::vector<std::size_t> callees_first(std::span<const std::size_t> members,
                                       std::span<const std::vector<std::size_t>> calls) {
    enum class Mark : unsigned char { Outside, Pending, Open, Placed };
    std::vector<Mark> marks(calls.size(), Mark::Outside);
    for (const std::size_t member : members) {
        if (member < marks.size()) {
            marks[member] = Mark::Pending;
        }
    }
    std::vector<std::size_t> order;
    order.reserve(members.size());
    // Depth first, without recursion: a function is placed once every callee
    // of it in the document is. A callee met while open is on a cycle, which
    // the gate refuses before; it is skipped rather than followed.
    std::vector<std::pair<std::size_t, std::size_t>> stack;
    for (const std::size_t root : members) {
        if (root >= marks.size() || marks[root] != Mark::Pending) {
            continue;
        }
        marks[root] = Mark::Open;
        stack.emplace_back(root, 0);
        while (!stack.empty()) {
            auto& [function, next] = stack.back();
            if (next < calls[function].size()) {
                const std::size_t callee = calls[function][next++];
                if (callee < marks.size() && marks[callee] == Mark::Pending) {
                    marks[callee] = Mark::Open;
                    stack.emplace_back(callee, 0);
                }
                continue;
            }
            marks[function] = Mark::Placed;
            order.push_back(function);
            stack.pop_back();
        }
    }
    return order;
}

DocumentFault function_at_fault(std::span<const std::size_t> order, const DocumentDecision& whole,
                                const std::function<DocumentDecision(std::span<const std::size_t>)>& decide) {
    if (whole.fault.has_value()) {
        return {*whole.fault, whole.reason, whole.rule};
    }
    // The empty prefix is checked, there being nothing to check, and the whole
    // order is not: some prefix is checked and the next one is not.
    std::size_t checked = 0;
    std::size_t refused = order.size();
    std::string reason = whole.reason;
    std::string rule = whole.rule;
    while (refused - checked > 1) {
        const std::size_t middle = checked + (refused - checked) / 2;
        DocumentDecision part = decide(order.first(middle));
        if (part.checked) {
            checked = middle;
        } else if (part.fault.has_value()) {
            return {*part.fault, std::move(part.reason), std::move(part.rule)};
        } else {
            refused = middle;
            reason = std::move(part.reason);
            rule = std::move(part.rule);
        }
    }
    return {order[refused - 1], std::move(reason), std::move(rule)};
}

} // namespace cppl::driver::detail
