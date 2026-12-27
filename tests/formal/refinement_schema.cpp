// Prints the wire schema of the compiler's snapshot writers, derived by the
// compiler from the recorded C++ types. refinement.sh compares it with the
// Rocq model's schema; the model cannot describe a record the writers left.
// Include-cleaner cannot see names used only by the generated refinement_rows.inc.
#include "cppl/clang/ast.hpp"              // IWYU pragma: keep
#include "cppl/diagnostics/diagnostic.hpp" // IWYU pragma: keep
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/contracts.hpp"  // IWYU pragma: keep
#include "cppl/obligations/obligation.hpp" // IWYU pragma: keep
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp" // IWYU pragma: keep
#include "cppl/source/refinement_index.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp" // IWYU pragma: keep
#include "refinement_snapshot.hpp"

#include <algorithm>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::driver::detail::refinement_snapshot {
namespace {

template <class T> struct Tag;

template <class T, class... Others>
concept OneOf = (std::same_as<T, Others> || ...);

// The sorts Writer::write gives each type (RefinementWire.shape).
template <class T> struct Sort {
    static std::string text() {
        if constexpr (std::same_as<T, bool>) {
            return "SBool";
        } else if constexpr (OneOf<T, kernel::Wide, source::RefinementIndex> || std::signed_integral<T>) {
            return "SInt";
        } else if constexpr (std::is_enum_v<T> || std::unsigned_integral<T> ||
                             OneOf<T, vir::FunctionId, vir::ProofId, vir::LawId>) {
            return "SNat";
        } else if constexpr (OneOf<T, std::string, std::string_view, source::Digest, vir::SymbolId>) {
            return "SBytes";
        } else {
            return "(SRecord \"" + std::string(Tag<T>::value) + "\")";
        }
    }
};
template <class T> std::string sort() {
    return Sort<std::remove_cvref_t<T>>::text();
}
template <class T> struct Sort<std::optional<T>> {
    static std::string text() {
        return "(SOption " + sort<T>() + ")";
    }
};
template <class T> struct Sort<std::vector<T>> {
    static std::string text() {
        return "(SList " + sort<T>() + ")";
    }
};
template <class T> struct Sort<std::set<T>> {
    static std::string text() {
        return "(SList " + sort<T>() + ")";
    }
};
template <class K, class V> struct Sort<std::map<K, V>> {
    static std::string text() {
        return "(SList " + sort<std::pair<const K, V>>() + ")";
    }
};
template <> struct Sort<std::pair<const std::string, std::string>> {
    static std::string text() {
        return R"((SRecord "StringPair"))";
    }
};
template <class V> struct Sort<std::pair<std::uint32_t, V>> {
    static std::string text() {
        static_assert(OneOf<V, kernel::Wide, std::int64_t>);
        return R"((SRecord "Coefficient"))";
    }
};
// One record of any alternative: the order of the tags decides nothing.
template <class... T> struct Sort<std::variant<T...>> {
    static std::string text() {
        std::vector<std::string> tags{std::string(Tag<T>::value)...};
        std::ranges::sort(tags);
        std::string result = "(SChoice";
        for (const std::string& tag : tags) {
            result += " " + tag;
        }
        return result + ")";
    }
};

template <class... Values> struct Row {
    static std::vector<std::string> sorts() {
        return {sort<Values>()...};
    }
};
// `typed` states the types of the recorded values; it is never called.
template <class Values, class T>
void print(std::string_view tag, const std::vector<std::string_view>& names, Values (*typed)(const T&)) {
    static_cast<void>(typed);
    const std::vector<std::string> sorts = Values::sorts();
    std::cout << tag;
    for (std::size_t i = 0; i < sorts.size(); ++i) {
        std::cout << '\t' << names.at(i) << ' ' << sorts[i];
    }
    std::cout << '\n';
}

#include "refinement_rows.inc"

// Exercise the actual writer with malformed resolved records that would
// otherwise be indistinguishable from a valid observation on the wire.
bool edge_projection() {
    using Edge = clangbridge::ExceptionalEdge;
    auto written = [](Edge::Kind kind, std::size_t sites, std::size_t children) {
        Edge x;
        x.kind = kind;
        x.sites.resize(sites);
        x.operands.resize(children);
        std::ostringstream stream;
        Writer(stream).write(x);
        return stream.good();
    };
    return written(Edge::Kind::OperandOrder, 0, 2) && written(Edge::Kind::Exception, 2, 2) &&
           !written(Edge::Kind::Exception, 0, 2) && !written(Edge::Kind::OperandOrder, 1, 2) &&
           !written(Edge::Kind::Exception, 1, 1) && !written(Edge::Kind::OperandOrder, 0, 3);
}

} // namespace
} // namespace cppl::driver::detail::refinement_snapshot

int main() {
    namespace snapshot = cppl::driver::detail::refinement_snapshot;
    if (!snapshot::edge_projection()) {
        std::cerr << "invalid projection of exceptional or operand-order continuations\n";
        return 1;
    }
    std::cout << "version\t" << snapshot::kWireVersion << '\n';
    snapshot::rows();
    return std::cout ? 0 : 1;
}
