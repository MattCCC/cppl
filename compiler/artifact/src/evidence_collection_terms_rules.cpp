// SPEC: COLLTERM-004 to COLLTERM-012 (RFC 0068).
// The computation rules of collection terms. Each is applied to a node
// after its parts, from the one hook at the end of TypedDefinitions::expand.
// A rule that writes a new node charges it to the expansion budget and has
// it expanded, so the work of every rule is bounded by that budget. No rule
// names an operation: a concatenation, an update and a transformation are
// terms, and only the three forms compute.
#include "evidence_collection_terms.hpp"

#include "cppl/artifact/evidence.hpp"
#include "evidence_definitions.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_schema_reader.hpp"
#include "evidence_schema_types.hpp"

#include <cstddef>
#include <optional>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {
namespace {
using N = SchemaNode;

N binary(const char* tag, const N& a, const N& b) {
    return {tag, 0, {a, b}};
}

N size_of(const N& sequence) {
    return {"size", 0, {sequence}};
}

// COLLTERM-012. The witness the typing judgment asks of a sequence read:
// its index below the size of the collection it reads.
bool canonical(const N& read) {
    const auto& witness = read.parts[2];
    return shape(witness, "lt", 2) && witness.parts[0] == read.parts[1] && shape(witness.parts[1], "size", 1) &&
           witness.parts[1].parts[0] == read.parts[0];
}

// A read, witnessed as the typing judgment asks, of a term of two or more
// segments: the only read that does not compute where it stands.
bool longer_read(const N& n) {
    return shape(n, "at", 3) && is_sequence_term(n.parts[0]) && n.parts[0].parts.size() > 2 && canonical(n);
}

N replaced(const N& n, const N& from, const N& to) {
    if (n == from)
        return to;
    N out{n.tag, n.slot, {}};
    out.parts.reserve(n.parts.size());
    for (const auto& part : n.parts)
        out.parts.push_back(replaced(part, from, to));
    return out;
}

struct Span {
    std::size_t first, last;
};

// COLLTERM-006. The parts of `n` that are evaluated wherever `n` is: the
// operands of a comparison, of a scalar operation, of a call, of a size
// and of a pair, and the collection and the index of a read. The arms of a
// choice, a decision, a match, the body of a function and every part of a
// collection term are not: unknown forms are left alone.
Span evaluated(const N& n) {
    const auto size = n.parts.size();
    if (n.tag == "call" || n.tag == "result_call")
        return {0, size};
    if (n.tag == "invoke")
        return {1, size};
    if (n.slot)
        return {0, 0};
    if (size == 3 && (n.tag == "at" || n.tag == "transport"))
        return {0, 2};
    if (size == 3 && (n.tag == "up" || n.tag == "down"))
        return {0, 1};
    if (size == 2 && (n.tag == "eq" || n.tag == "heq" || n.tag == "lt" || n.tag == "le" || n.tag == "contains" ||
                      n.tag == "add" || n.tag == "sub" || n.tag == "mul" || n.tag == "pair" ||
                      !model_domain(n.tag).empty()))
        return {0, 2};
    if (size == 1 && (n.tag == "holds" || n.tag == "size" || n.tag == "toInt" || n.tag == "fst" || n.tag == "snd" ||
                      n.tag == "value"))
        return {0, 1};
    return {0, 0};
}

// The parts of `n` no binder separates from `n`: the evaluated ones, both
// arms and the guard of a choice, and the sides of a connective.
Span unbound(const N& n) {
    if (shape(n, "choice", 3) || shape(n, "decide", 1))
        return {0, n.parts.size()};
    if (!n.slot && n.parts.size() == 2 && (n.tag == "and" || n.tag == "or" || n.tag == "imp" || n.tag == "iff"))
        return {0, 2};
    return evaluated(n);
}

// The first longer read at an evaluation-total position of `n`.
const N* liftable(const N& n) {
    if (longer_read(n))
        return &n;
    const auto [first, last] = evaluated(n);
    for (std::size_t i = first; i < last; ++i)
        if (const auto* found = liftable(n.parts[i]))
            return found;
    return nullptr;
}

// The first longer read at `index` that no binder separates from `n`.
const N* view(const N& n, const N& index) {
    if (longer_read(n) && n.parts[1] == index)
        return &n;
    const auto [first, last] = unbound(n);
    for (std::size_t i = first; i < last; ++i)
        if (const auto* found = view(n.parts[i], index))
            return found;
    return nullptr;
}

bool atomic(const N& n) {
    return shape(n, "eq", 2) || shape(n, "heq", 2) || shape(n, "lt", 2) || shape(n, "le", 2) ||
           shape(n, "contains", 2) || shape(n, "holds", 1);
}

bool application(const N& n) {
    return n.tag == "call" || n.tag == "invoke" || n.tag == "result_call";
}

class Rules {
    const Telescope& context_;
    TermHost& host_;
    // The slot a binder opened where the node stands takes: that of the
    // read function of a term standing there.
    std::size_t slot_;

    // What a rule wrote replaces the node, is charged and is read again.
    void rewrite(N& n, N result) {
        host_.charge(result);
        n = std::move(result);
        host_.expand(n, context_);
    }

    // COLLTERM-007. A segment that reads all of a longer term X in order,
    // and mentions its index nowhere else, is the segments of X under the
    // same context: C[X[j]] over the total of X is C[B1(j)], .., C[Bk(j)].
    // Model: segment_split, seq_of_replace.
    std::optional<std::vector<N>> split(const TermSegment& segment) const {
        const N index{"ref", slot_};
        const auto* read = view(*segment.body, index);
        if (!read)
            return std::nullopt;
        const auto& whole = read->parts[0];
        if (mentions_slot(whole, slot_) || mentions_slot(replaced(*segment.body, *read, N{"top"}), slot_))
            return std::nullopt;
        if (remove_unused_binder(sequence_total(whole), slot_) != *segment.length)
            return std::nullopt;
        std::vector<N> out;
        for (const auto& part : term_segments(whole)) {
            const auto piece = rebase(*part.body, slot_ + 1, slot_ + 1, &index);
            out.push_back(make_segment(remove_unused_binder(*part.length, slot_),
                                       replaced(*segment.body, *read, piece), slot_));
        }
        return out;
    }

    // COLLTERM-007. One segment that reads all of `y : seq T` in order is
    // `y`. Model: view_single.
    std::optional<N> viewed(const N& element, const TermSegment& segment) const {
        const auto& body = *segment.body;
        if (!shape(body, "at", 3) || body.parts[1] != N{"ref", slot_} || mentions_slot(body.parts[0], slot_))
            return std::nullopt;
        auto whole = remove_unused_binder(body.parts[0], slot_);
        if (*segment.length != size_of(whole) || infer_type(whole, context_) != N{"seq", 0, {element}})
            return std::nullopt;
        return whole;
    }

    // COLLTERM-001, COLLTERM-007. A sequence term is checked as it is
    // written, with its parts expanded, and only then put in normal form:
    // no segment is dropped or split before its typing judgment held.
    void sequence(N& n) {
        (void)collection_term_type(n, context_);
        const auto segments = term_segments(n);
        std::vector<N> kept;
        bool changed = false;
        for (std::size_t i = 0; i < segments.size(); ++i) {
            if (*segments[i].length == N{"nat_lit"}) {
                changed = true;
                continue;
            }
            if (auto pieces = split(segments[i])) {
                changed = true;
                for (auto& piece : *pieces)
                    kept.push_back(std::move(piece));
                continue;
            }
            kept.push_back(n.parts[1 + i]);
        }
        if (changed) {
            N result{"sequence_of", 0, {n.parts[0]}};
            for (auto& segment : kept)
                result.parts.push_back(std::move(segment));
            return rewrite(n, std::move(result));
        }
        if (segments.size() == 1)
            if (auto whole = viewed(n.parts[0], segments[0]))
                n = std::move(*whole);
    }

    // COLLTERM-002, COLLTERM-003. A set or map term is checked as it is
    // written. Its predicate decides as the guard of a choice does, which
    // for membership of a rigid key needs the reflected key equality
    // (SCHEMA-028); the probe is a copy, the term keeps what was written.
    void finite(N& n) {
        (void)collection_term_type(n, context_);
        auto inner = context_;
        inner.push_back(n.parts[0]);
        auto probe = n.tag == "set_of" ? *set_term_parts(n).predicate : *map_term_parts(n).domain;
        host_.guard(probe, inner);
    }

    // COLLTERM-005, COLLTERM-012. A read of a term of one segment is the
    // body of that segment at the index. A read of any other term keeps
    // the term and takes back the witness the typing judgment asks for:
    // expanding the witness computed the size it mentions. Model:
    // read_single, seq_of_length, read_irrelevant.
    void read(N& n) {
        const auto& whole = n.parts[0];
        const auto& index = n.parts[1];
        const auto segments = term_segments(whole);
        if (n.parts[2] != binary("lt", index, sequence_total(whole)) && !canonical(n))
            return;
        require(infer_type(index, context_).tag == "natural", "expected natural sequence index");
        if (segments.size() != 1) {
            n.parts[2] = binary("lt", index, size_of(whole));
            return;
        }
        rewrite(n, rebase(*segments[0].body, slot_, slot_, &index));
    }

    // COLLTERM-011. A read of a map term under its domain at the key is
    // the value function at the key. Model: map_of_read.
    void lookup(N& n) {
        const auto& key = n.parts[1];
        const auto map = map_term_parts(n.parts[0]);
        auto domain = rebase(*map.domain, slot_, slot_, &key);
        host_.charge(domain);
        host_.expand(domain, context_);
        if (n.parts[2] != domain)
            return;
        require(infer_type(key, context_) == *map.key, "map key type mismatch");
        rewrite(n, rebase(*map.body, slot_, slot_, &key));
    }

    // COLLTERM-008, COLLTERM-010. Membership in a set term is its
    // predicate at the key and membership in a map term its domain there.
    // Model: set_of_member, map_of_member.
    void member(N& n) {
        const auto& whole = n.parts[0];
        const auto& key = n.parts[1];
        const bool set = whole.tag == "set_of";
        const auto* type = set ? set_term_parts(whole).element : map_term_parts(whole).key;
        const auto* predicate = set ? set_term_parts(whole).predicate : map_term_parts(whole).domain;
        require(infer_type(key, context_) == *type, "membership type mismatch");
        rewrite(n, rebase(*predicate, slot_, slot_, &key));
    }

    // COLLTERM-009. Equality with a collection term, where the two sides
    // differ, is extensional: equal sizes and equal reads below both, equal
    // membership, or equal membership and equal values at each common key.
    // Model: sequence_equal, set_of_equal, map_equal.
    void equality(N& n) {
        if (n.parts[0] == n.parts[1])
            return;
        const auto type = infer_type(n.parts[0], context_);
        require(type == infer_type(n.parts[1], context_), "equality operands have different types");
        const N key{"ref", slot_};
        const auto a = rebase(n.parts[0], slot_, slot_ + 1);
        const auto b = rebase(n.parts[1], slot_, slot_ + 1);
        if (type.tag == "seq") {
            const auto below_a = binary("lt", key, size_of(a));
            const auto below_b = binary("lt", key, size_of(b));
            const auto values = binary("eq", N{"at", 0, {a, key, below_a}}, N{"at", 0, {b, key, below_b}});
            const N reads{"all", 0, {N{"natural"}, binary("imp", binary("and", below_a, below_b), values)}};
            return rewrite(n, binary("and", binary("eq", size_of(n.parts[0]), size_of(n.parts[1])), reads));
        }
        const auto in_a = binary("contains", a, key);
        const auto in_b = binary("contains", b, key);
        auto body = binary("iff", in_a, in_b);
        if (type.tag == "map") {
            const auto values = binary("eq", N{"at", 0, {a, key, in_a}}, N{"at", 0, {b, key, in_b}});
            body = binary("and", body, binary("imp", binary("and", in_a, in_b), values));
        }
        rewrite(n, N{"all", 0, {type.parts[0], std::move(body)}});
    }

    // COLLTERM-006. An atomic proposition Q that evaluates a read X[i] of a
    // longer term is, under the witness of that read, the two cases of the
    // index: (i < n1 ==> Q[B1(i)]) && ((!(i < n1) && i - n1 < size(rest))
    // ==> Q[rest[i - n1]]). Every node equal to the read is replaced: under
    // either antecedent the read is that value wherever it stands. The
    // rest is read again, so a term of k segments takes k - 1 steps.
    // Model: read_cases.
    void lift(N& n) {
        const auto* found = liftable(n);
        if (!found || (application(n) && infer_type(n, context_).tag != "prop"))
            return;
        const auto& read = *found;
        const auto& whole = read.parts[0];
        const auto& index = read.parts[1];
        const auto segments = term_segments(whole);
        const auto& length = *segments[0].length;
        N rest{"sequence_of", 0, {whole.parts[0]}};
        rest.parts.insert(rest.parts.end(), whole.parts.begin() + 2, whole.parts.end());
        const auto shifted = binary("natSub", index, length);
        const auto head = rebase(*segments[0].body, slot_, slot_, &index);
        const auto tail = segments.size() == 2
                              ? rebase(*segments[1].body, slot_, slot_, &shifted)
                              : N{"at", 0, {rest, shifted, binary("lt", shifted, size_of(rest))}};
        const auto first = binary("lt", index, length);
        const auto second =
            binary("and", binary("imp", first, N{"bottom"}), binary("lt", shifted, sequence_total(rest)));
        rewrite(n, binary("and", binary("imp", first, replaced(n, read, head)),
                          binary("imp", second, replaced(n, read, tail))));
    }

  public:
    Rules(const Telescope& context, TermHost& host) : context_(context), host_(host), slot_(context.size()) {}

    void apply(N& n) {
        if (n.tag == "sequence_of")
            return sequence(n);
        if (n.tag == "set_of" || n.tag == "map_of")
            return finite(n);
        // COLLTERM-004. Model: seq_of_length.
        if (shape(n, "size", 1) && is_sequence_term(n.parts[0])) {
            n = sequence_total(n.parts[0]);
            return;
        }
        if (shape(n, "at", 3) && is_sequence_term(n.parts[0]))
            return read(n);
        if (shape(n, "at", 3) && n.parts[0].tag == "map_of")
            return lookup(n);
        if (shape(n, "contains", 2) && (n.parts[0].tag == "set_of" || n.parts[0].tag == "map_of"))
            return member(n);
        if (shape(n, "eq", 2) && (is_collection_term(n.parts[0]) || is_collection_term(n.parts[1])))
            return equality(n);
        if (atomic(n) || application(n))
            lift(n);
    }
};
} // namespace

void collection_terms(SchemaNode& n, const Telescope& context, TermHost& host) {
    Rules{context, host}.apply(n);
}
} // namespace cppl::artifact::detail
