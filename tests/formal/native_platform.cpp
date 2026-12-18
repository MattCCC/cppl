// Host checks for NativeKernelPlatforms.v. These observations identify
// concrete layouts. The checker proof quantifies over every admissible layout.
#include "cppl/kernel/arithmetic.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
namespace k = cppl::kernel;

constexpr std::size_t distance_limit = std::numeric_limits<std::ptrdiff_t>::max();
constexpr std::size_t size_limit = std::numeric_limits<std::size_t>::max();

#if defined(__x86_64__) && defined(_GLIBCXX_RELEASE) && _GLIBCXX_RELEASE == 16 && _GLIBCXX_USE_CXX11_ABI &&            \
    !defined(_GLIBCXX_DEBUG)
constexpr bool gnu16 = true;
#else
constexpr bool gnu16 = false;
#endif

#if defined(__x86_64__) && defined(_LIBCPP_VERSION) && _LIBCPP_VERSION / 10000 == 23 && _LIBCPP_ABI_VERSION == 1
constexpr bool llvm23 = true;
#else
constexpr bool llvm23 = false;
#endif

void require(bool condition, const char* message) {
    if (!condition) {
        std::cerr << "native platform: " << message << '\n';
        std::abort();
    }
}

template <class T> void element(std::size_t width, std::size_t alignment) {
    std::vector<T> container;
    const auto limit = container.max_size();
    require(distance_limit / sizeof(T) <= limit && limit <= distance_limit && limit <= size_limit / sizeof(T),
            "vector capacity outside the platform contract");
    if (gnu16 || llvm23) {
        require(sizeof(T) == width && alignof(T) == alignment, "element layout changed");
        const auto bound = gnu16 ? distance_limit : size_limit;
        require(limit == std::min(distance_limit, bound / sizeof(T)), "vector max_size changed");
    }
}

void excessive_reserve() {
    std::vector<k::Term> terms;
    try {
        terms.reserve(terms.max_size() + 1);
    } catch (const std::length_error&) {
        require(terms.empty() && terms.capacity() == 0, "failed reserve changed the vector");
        return;
    }
    require(false, "reserve beyond max_size succeeded");
}
} // namespace

int main() {
    const std::string text;
    require(text.capacity() <= text.max_size() && text.max_size() < size_limit, "string limits");
    if (gnu16 || llvm23) {
        require(text.capacity() == (gnu16 ? 15 : 22), "empty string capacity changed");
        require(text.max_size() == (gnu16 ? distance_limit - 1 : size_limit - 17), "string max_size changed");
    }
    element<std::string>(gnu16 ? 32 : 24, 8);
    element<std::pair<std::uint32_t, k::Wide>>(32, 16);
    element<std::pair<std::uint32_t, std::int64_t>>(16, 8);
    element<std::pair<k::Wide, k::Wide>>(32, 16);
    element<std::pair<std::vector<k::Term>, k::Wide>>(48, 16);
    element<std::vector<k::Term>>(24, 8);
    element<k::IntType>(4, 2);
    element<k::Type>(gnu16 ? 80 : 64, 16);
    element<k::Term>(144, 16);
    element<k::Proposition>(384, 16);
    element<k::ProofTerm>(560, 16);
    element<k::ArithmeticCertificate>(56, 8);
    element<k::ArithmeticFact>(400, 16);
    element<k::ArithmeticVariable>(192, 16);
    element<k::LinearConstraint>(48, 16);
    element<std::array<k::LinearConstraint, 2>>(96, 16);
    element<k::Definition>(gnu16 ? 288 : 272, 16);
    element<k::CoreLimits>(32, 8);
    element<k::Monomial>(48, 16);
    element<k::Polynomial>(48, 16);
    element<k::Context>(40, 8);
    element<k::Acceptance>(416, 16);
    element<k::Rejection>(gnu16 ? 40 : 32, 8);
    excessive_reserve();
    std::cout << "Native platform checks passed ("
              << (gnu16    ? "x86-64 libstdc++ 16"
                  : llvm23 ? "x86-64 libc++ 23"
                           : "generic limits")
              << ")\n";
}
