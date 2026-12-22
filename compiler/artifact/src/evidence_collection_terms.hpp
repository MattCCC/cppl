#pragma once

#include "cppl/artifact/evidence.hpp"
#include "evidence_definitions.hpp"

#include <cstddef>
#include <vector>

// RFC 0068, COLLTERM-001 to COLLTERM-012. The collection terms of a typed
// Law certificate: one introduction form per collection kind and the rules
// that compute their observations. There is no rule for a single operation.
// Model: formal/rocq/CollectionTerms.v.
namespace cppl::artifact::detail {
// A segment of a sequence term in its wire shape: the length, the guard of
// `within` and the body of the read function.
struct TermSegment {
    const SchemaNode* length;
    const SchemaNode* guard;
    const SchemaNode* body;
};

// A set term in its wire shape: the element type and the predicate.
struct SetTerm {
    const SchemaNode* element;
    const SchemaNode* predicate;
};

// A map term in its wire shape: the key and value types, the domain, the
// guard of `within` and the body of the value function.
struct MapTerm {
    const SchemaNode* key;
    const SchemaNode* value;
    const SchemaNode* domain;
    const SchemaNode* guard;
    const SchemaNode* body;
};

// The three introduction forms, by tag alone. The functions below refuse a
// node of one of these tags that is not in its wire shape.
bool is_collection_term(const SchemaNode& n);
bool is_sequence_term(const SchemaNode& n);
std::vector<TermSegment> term_segments(const SchemaNode& term);
SetTerm set_term_parts(const SchemaNode& term);
MapTerm map_term_parts(const SchemaNode& term);

// Whether a slot of the telescope occurs in `n`, as a value, a function, a
// dictionary, a type or a level.
bool mentions_slot(const SchemaNode& n, std::size_t slot);

// SCHEMA-014, COLLTERM-002. The syntactic finiteness of a predicate of the
// binder at `slot`: membership in a collection or equality with a term that
// does not mention the binder, falsity, a conjunction with one bounded side
// and a disjunction of two. Model: `bounded`, `bounded_check_sound`.
bool bounded_predicate(const SchemaNode& p, std::size_t slot);

// COLLTERM-001 to COLLTERM-003. The type of a collection term in `context`,
// or the refusal of a term outside its typing judgment.
SchemaNode collection_term_type(const SchemaNode& term, const Telescope& context);

// COLLTERM-004. The size of a sequence term: the right-nested sum of its
// lengths, `0` for no segment and the length itself for one.
SchemaNode sequence_total(const SchemaNode& term);

// A segment of `length` whose read function has `body` at the binder `slot`,
// with the guard COLLTERM-001 requires.
SchemaNode make_segment(const SchemaNode& length, SchemaNode body, std::size_t slot);

// What the computation rules ask of the definitions in force: to expand
// what a rule wrote, to charge it to the expansion budget and to check a
// predicate as the guard of a choice (SCHEMA-028).
class TermHost {
  public:
    virtual void expand(SchemaNode& n, const Telescope& context) = 0;
    virtual void charge(const SchemaNode& n) = 0;
    virtual void guard(SchemaNode& n, const Telescope& context) = 0;

    TermHost() = default;
    TermHost(const TermHost&) = delete;
    TermHost& operator=(const TermHost&) = delete;

  protected:
    ~TermHost() = default;
};

// COLLTERM-004 to COLLTERM-012. Applied to a node after its parts: checks
// and normalizes a collection term, computes an observation of one and
// lifts a read of a longer sequence term at its atomic proposition.
void collection_terms(SchemaNode& n, const Telescope& context, TermHost& host);
} // namespace cppl::artifact::detail
