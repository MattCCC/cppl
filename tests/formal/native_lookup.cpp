// Real Context::lookup, checking first/middle/last positions and misses after
// every insertion. No dangling native pointer is dereferenced after growth.
#include "cppl/kernel/context.hpp"

#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
using namespace cppl::kernel;
int main() {
    Context context;
    const IntType i8{8, Signedness::Signed};
    const Type I{i8};
    const Term zero = Term::literal(i8, 0);
    std::size_t checks = 0;
    auto verify = [&](std::uint32_t key) {
        const auto& definitions = context.definitions();
        const auto it = std::find_if(definitions.begin(), definitions.end(),
                                     [&](const Definition& d) { return d.id.value == key; });
        const auto* expected = it == definitions.end() ? nullptr : &*it;
        assert(context.lookup(DefId{key}) == expected);
        ++checks;
    };
    verify(0);
    for (std::uint32_t i = 0; i < 256; ++i) {
        const auto id = std::uint32_t{0x9e3779b9u} * i + 17u;
        assert(context.define({DefId{id}, "lookup", {}, I, zero}));
        for (const auto& d : context.definitions())
            verify(d.id.value);
        verify(std::numeric_limits<std::uint32_t>::max());
        verify(id ^ 0x80000000u);
    }
    std::cout << "context lookup: " << checks << " pointer/null comparisons\n";
}
