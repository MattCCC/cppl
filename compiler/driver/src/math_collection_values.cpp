// SPEC: COLLECTION-004, SCHEMA-085, COLLTERM-001, COLLTERM-002, COLLTERM-003, COLLTERM-005 (RFC 0068)
// A collection construction that is a value. Where nothing observes it, as
// an argument of a function or a Law, a stored element, the arm of a choice
// or the body of a definition or a function literal, a construction or a
// collection literal is written as the collection term it denotes, and the
// reader computes every later observation of that term. The encoder only
// builds the term through the one builder of the three forms; the reader
// checks the term again and trusts nothing written here.
#include "cppl/artifact/collection_terms.hpp"
#include "cppl/artifact/evidence.hpp"
#include "math_elaboration.hpp"
#include "math_encode.hpp"
#include "math_schema.hpp"

#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::driver::math {
namespace {
using N = artifact::SchemaNode;
using detail::check;

// A typed Law certificate holds at most this many nodes
// (evidence_schema_io.cpp), so a larger term is refused where it is built
// and never grows with the depth of its operands.
constexpr std::size_t kTermNodes = 1024;

// Whether `n` has at most `budget` nodes; `budget` keeps what remains.
bool fits(const N& n, std::size_t& budget) {
    if (budget == 0)
        return false;
    --budget;
    for (const auto& part : n.parts)
        if (!fits(part, budget))
            return false;
    return true;
}

// Equality with a value of these types decides (SCHEMA-031).
bool scalar(const N& type) {
    return !type.slot && type.parts.empty() &&
           (type.tag == "natural" || type.tag == "integer" || type.tag == "boolean");
}

N built(std::expected<N, std::string> term, const Node& n) {
    if (!term)
        detail::reject(n,
                       "this collection construction is a value here and denotes no collection term: " + term.error());
    return std::move(*term);
}

// COLLECTION-004. The value function of an empty map is read at no key, but
// its body still has the value type. A map holds scalar values
// (SCHEMA-031), and each scalar type has a value: zero, or `false`.
std::optional<N> unread_value(const N& type) {
    if (!scalar(type))
        return std::nullopt;
    if (type.tag == "natural")
        return N{"nat_lit"};
    if (type.tag == "integer")
        return N{"int_lit"};
    return N{"decide", 0, {N{"bottom"}}};
}

// COLLECTION-004. A typed literal as a term: each element of a sequence is
// a segment of one element, a set is the disjunction of the equalities
// with its elements, each below the negations of those before it
// (SCHEMA-076), and an empty map has no key.
N literal_term(const N& value, artifact::TermScope scope, const Node& n) {
    const auto& collection = value.parts.at(0);
    const auto& element = collection.parts.at(0);
    if (value.tag == "@Seq") {
        std::vector<N> segments;
        segments.reserve(value.parts.size() - 1);
        for (std::size_t i = 1; i < value.parts.size(); ++i) {
            auto body = built(artifact::restated(value.parts[i], scope, 1), n);
            segments.push_back(built(artifact::sequence_segment(N{"nat_lit", 1}, std::move(body), scope), n));
        }
        return built(artifact::sequence_term(element, std::move(segments)), n);
    }
    if (value.tag == "@Set") {
        check(value.parts.size() == 1 || scalar(element), n,
              "a set literal that is a value here holds elements of @N, @Z or bool: equality at another type "
              "does not decide its membership (COLLTERM-002)");
        N predicate{"bottom"};
        for (std::size_t i = value.parts.size(); i-- > 1;) {
            N equal{"eq", 0, {N{"ref", scope.binders}, built(artifact::restated(value.parts[i], scope, i - 1), n)}};
            predicate =
                i + 1 == value.parts.size() ? std::move(equal) : N{"or", 0, {std::move(equal), std::move(predicate)}};
        }
        return artifact::set_term(element, std::move(predicate));
    }
    check(value.tag == "@Map" && value.parts.size() == 1 && collection.parts.size() == 2, n,
          "a map literal is empty; add entries with put(m, k, v) (COLLECTION-002)");
    auto held = unread_value(collection.parts[1]);
    if (!held)
        detail::reject(n, "a map holds values of @N, @Z or bool (SCHEMA-031)");
    return artifact::map_term(element, collection.parts[1], N{"bottom"}, std::move(*held));
}

// RFC 0068. The term a construction denotes: its operands first, innermost
// construction first, then the construction by name. Every level is held
// to the size of a certificate, so the work never grows with the depth.
N term_of(const Encode& encoder, const N& value, artifact::TermScope scope, const Node& n) {
    N term;
    if (value.tag == "@Seq" || value.tag == "@Set" || value.tag == "@Map")
        term = literal_term(value, scope, n);
    else {
        std::vector<artifact::TermOperand> operands;
        operands.reserve(value.parts.size());
        for (const auto& part : value.parts) {
            auto type = encoder.type_of(part);
            operands.push_back({construction(part) ? term_of(encoder, part, scope, n) : part, std::move(type)});
        }
        term = built(artifact::construction_term(value.tag, operands, scope), n);
    }
    auto budget = kTermNodes;
    check(fits(term, budget), n,
          "a collection construction that is a value here denotes a collection term of more than 1024 nodes, the "
          "size of a typed Law certificate (COLLTERM-001)");
    return term;
}
} // namespace

N Encode::collection_value(const N& value, const Node& n) const {
    typed_literal(value, n);
    // COLLECTION-001. A read of a constructed collection is resolved by the
    // comparison, membership or predicate that holds it; a value has none.
    check(!reads_construction(value), n,
          "a collection construction that is a value here reads no constructed collection: state the comparison "
          "that holds that read, or name the read by a parameter (COLLECTION-001)");
    return term_of(*this, value, {slots.size(), guards.size()}, n);
}

N Encode::segment_read(const N& value, const N& at, std::size_t guard, const Node& n) const {
    const artifact::TermScope scope{slots.size() + 1, guard};
    return built(artifact::read_single_segment(term_of(*this, value, scope, n), at, scope), n);
}

N Encode::expr(const Node& n, const N& expected) {
    auto value = empty_of(operand(n), expected);
    return construction(value) ? collection_value(value, n) : value;
}
} // namespace cppl::driver::math
