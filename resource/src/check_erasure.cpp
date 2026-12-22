// Ghost erasure (SPEC.md MEM-019, MEM-020; formal/rocq/ResourceErasure.v
// `op_ghost_free`). A function's ghost parameters exist only in the
// certificate: a caller instantiates them, and a call passes only the logical
// arguments at run time. So no term the execution evaluates -- an `Assign`'s
// value, a `Branch`'s condition, an `Acquire`'s leaves, an `Offset`'s index,
// a `Call`'s arguments, a `Return`'s results, a `Require`'s proposition (a
// condition the execution needs where control reaches it) -- may mention one;
// what is logical only (a state, a proposition owed, a contract, an
// instantiation) may.

#include "check_support.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/resource/program.hpp"

#include <cstdint>
#include <string>
#include <string_view>

namespace cppl::resource::detail {
namespace {

template <typename Evaluated>
Checked<void> erasable(const Summary& contract, const Evaluated& evaluated, std::string_view what) {
    const auto first = static_cast<std::uint32_t>(contract.logical_parameters.size());
    const auto end = first + static_cast<std::uint32_t>(contract.ghost_parameters.size());
    for (std::uint32_t ghost = first; ghost < end; ++ghost) {
        if (mentions(evaluated, ghost)) {
            return refuse("MEM-020", std::string(what) + " mentions ghost parameter " + std::to_string(ghost) + " of " +
                                         contract.symbol + ", which has no value at run time");
        }
    }
    return {};
}

} // namespace

Checked<void> runtime_term(const Summary& contract, const kernel::Term& term, std::string_view what) {
    return erasable(contract, term, what);
}

Checked<void> runtime_term(const Summary& contract, const kernel::Proposition& condition, std::string_view what) {
    return erasable(contract, condition, what);
}

} // namespace cppl::resource::detail
