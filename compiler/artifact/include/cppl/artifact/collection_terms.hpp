#pragma once

#include "cppl/artifact/evidence.hpp"

#include <cstddef>
#include <expected>
#include <string>
#include <string_view>
#include <vector>

// RFC 0068, COLLTERM-001 to COLLTERM-003. The collection terms of a typed
// Law certificate as a writer builds them. A term is one of three forms:
//
//   (sequence_of 0 T S1 .. Sk)
//       Si = (segment 0 n (lambda 0 (params 0 (natural 0)) (within 0 (lt 0 (ref c) n) B)))
//   (set_of 0 T (lambda 0 (params 0 T) P))
//   (map_of 0 K V (lambda 0 (params 0 K) D) (lambda 0 (params 0 K) (within 0 D B)))
//
// `c` is the number of binders in scope where the term stands. The guard of
// `within` guards its body as the antecedent of an implication does
// (SCHEMA-076). Nothing built here is trusted: the reader checks every term
// again and computes each observation of one.
namespace cppl::artifact {
// A sequence term holds at most this many segments.
inline constexpr std::size_t kMaxCollectionSegments = 64;

// Where a term is written: the binders in scope, so the parameter of its
// read function, predicate or domain is `(ref binders)`, and the lexical
// guards in scope, so the guard of a segment is `(guard_witness guards)`
// inside its body and the conjuncts of a map domain follow from there.
struct TermScope {
    std::size_t binders{};
    std::size_t guards{};
};

// An operand of a construction, encoded where the term is written, and its
// type: `(seq 0 T)`, `(sized 0 T n)`, `(set 0 T)`, `(map 0 K V)`, a value
// type, or `(fn 0 T U)` for a function parameter `(ref f)`.
struct TermOperand {
    SchemaNode value;
    SchemaNode type;
};

// `value`, written at `scope`, as it reads under the binder of a term
// standing there and under `guards` guards that term opens: its own binders
// take the next slot and its own guard witnesses move that many places.
[[nodiscard]] std::expected<SchemaNode, std::string> restated(const SchemaNode& value, TermScope scope,
                                                              std::size_t guards);

// A segment of `length` elements whose element at the index `(ref
// scope.binders)` is `body`, written under that binder and the guard
// `index < length`.
[[nodiscard]] std::expected<SchemaNode, std::string> sequence_segment(const SchemaNode& length, SchemaNode body,
                                                                      TermScope scope);
// The sequence of the elements of `segments`, in order.
[[nodiscard]] std::expected<SchemaNode, std::string> sequence_term(SchemaNode element,
                                                                   std::vector<SchemaNode> segments);
// COLLTERM-005. Instantiate the sole segment of a term built in this
// scope, under its guard at scope.guards. The reader checks the result.
[[nodiscard]] std::expected<SchemaNode, std::string> read_single_segment(const SchemaNode& term,
                                                                         const SchemaNode& index, TermScope scope);
// The set of the values of type `element` at which `predicate` holds.
[[nodiscard]] SchemaNode set_term(const SchemaNode& element, SchemaNode predicate);
// The map that holds `body` at each key at which `domain` holds. `body` is
// written under the conjuncts of `domain` as its guards.
[[nodiscard]] SchemaNode map_term(const SchemaNode& key, const SchemaNode& value, const SchemaNode& domain,
                                  SchemaNode body);

// The term a construction of SCHEMA-085 denotes, by its name and operands
// in source order, or why it denotes none. A sequence operand that is a
// term contributes its own segments, so nested constructions compose:
//
//   concat(s, t)           the segments of s, then those of t
//   update(s, i, v)        each segment of s, with v where the index is i
//   reverse(s)             the segments of s in reverse, each read backwards
//   transform(s, f)        each segment of s under the function parameter f
//   set_union(A, B), set_intersection(A, B), set_difference(A, B)
//   insert(A, v), erase(A, v)      over a scalar element type
//   filter(A, p)           p a function parameter that returns a Boolean
//   keys(m)
//   put(m, k, v), erase(m, k)      over a scalar key type
//
// `slice`, a `filter` whose predicate returns a proposition and an equality
// over a rigid type denote no term and are refused by name.
[[nodiscard]] std::expected<SchemaNode, std::string> construction_term(std::string_view name,
                                                                       const std::vector<TermOperand>& operands,
                                                                       TermScope scope);
} // namespace cppl::artifact
