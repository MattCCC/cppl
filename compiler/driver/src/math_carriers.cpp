// SPEC: SCHEMA-077, SCHEMA-086
// Sequents of a written proof about quotient values in which a proposition
// stands that no source states. The reader computed that proposition, and it
// reads a quotient value as a carrier value there, which no statement over the
// quotient may do. The whole sequent is then stated as the reader reads it:
// over the carriers, with the relation in place of each equality at the
// quotient. The reader compares a lemma with the claim that uses it in this
// form (SCHEMA-072), so such a claim serves the proof as any other does.
#include "cppl/artifact/evidence.hpp"
#include "math_elaboration.hpp"
#include "math_encode.hpp"
#include "math_typed.hpp"

#include <algorithm>
#include <cstddef>
#include <set>
#include <span>
#include <utility>
#include <vector>

namespace cppl::driver::math {
namespace {
using N = artifact::SchemaNode;

// Whether a proposition of the reader observes a binder of a quotient type.
bool observes_quotient(const N& n, const N& context) {
    return ((n.tag == "ref" || n.tag == "call") && n.slot < context.parts.size() &&
            context.parts[n.slot].tag == "quot") ||
           std::ranges::any_of(n.parts, [&](const N& part) { return observes_quotient(part, context); });
}

// The nodes that name an entry of the definitions of a statement.
bool names_definition(const N& n) {
    return n.tag == "use" || n.tag == "quot";
}
} // namespace

void state_over_carriers(const Sequent& sequent, Encode& encoder, N& context, N& given, N& goal) {
    const auto& premises = sequent.premises;
    std::set<std::size_t> computed;
    bool observed = false;
    for (std::size_t i = 0; i < premises.size(); ++i)
        if (premises[i].established != nullptr) {
            computed.insert(i);
            observed |= observes_quotient(given.parts[i], context);
        }
    if (sequent.established != nullptr) {
        computed.insert(premises.size());
        observed |= observes_quotient(goal, context);
    }
    if (!observed)
        return;
    auto& helpers = *encoder.helpers;
    N statement{"law", 0, {context, given, goal, N{"direct"}}};
    if (!helpers.declarations.parts.empty())
        statement.parts.push_back(helpers.declarations);
    const auto reading =
        artifact::expanded_schema(artifact::encode_schema(statement), helpers.unit.claims, {}, {}, std::move(computed));
    if (!reading)
        detail::reject(*sequent.law, reading.error());
    context = reading->statement.parts[0];
    const auto& facts = reading->statement.parts[1];
    for (std::size_t i = 0; i < premises.size(); ++i) {
        given.parts[i] = stated_beside(facts, premises, facts.parts[i]);
        if (!premises[i].name.empty())
            given.parts[i] = N{"named", 0, {std::move(given.parts[i])}};
    }
    goal = stated_beside(facts, premises, reading->statement.parts[2]);
    helpers.carriers = true;
}

void add_definitions(N& statement, EncodeHelpers& helpers, std::span<N> terms) {
    auto& definitions = helpers.declarations.parts;
    if (helpers.carriers) {
        const auto each = [&](const auto& visit) {
            visit(visit, statement);
            for (auto& term : terms)
                visit(visit, term);
        };
        std::vector<bool> used(definitions.size());
        each([&](const auto& self, const N& n) -> void {
            if (names_definition(n) && !used.at(n.slot)) {
                used[n.slot] = true;
                self(self, definitions[n.slot]);
            }
            for (const auto& part : n.parts)
                self(self, part);
        });
        std::vector<std::size_t> places(definitions.size());
        std::vector<N> kept;
        for (std::size_t i = 0; i < definitions.size(); ++i)
            if (used[i]) {
                places[i] = kept.size();
                kept.push_back(std::move(definitions[i]));
            }
        definitions = std::move(kept);
        const auto renumber = [&](const auto& self, N& n) -> void {
            if (names_definition(n))
                n.slot = places.at(n.slot);
            for (auto& part : n.parts)
                self(self, part);
        };
        each(renumber);
        for (auto& definition : definitions)
            renumber(renumber, definition);
    }
    if (!definitions.empty())
        statement.parts.push_back(std::move(helpers.declarations));
}
} // namespace cppl::driver::math
