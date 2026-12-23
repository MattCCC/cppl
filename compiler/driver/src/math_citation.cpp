// SPEC: SCHEMA-098, SCHEMA-074
// Evidence in the body of a mathematical Law that names an earlier Law of the
// unit which is no typed claim: a concrete Law, a scalar Law or a Law that is
// proven through its concrete form. The statement of that Law is a typed claim
// of its own from then on, proven as any other, by its body or by the
// automation. Nothing of how the Law is checked elsewhere is used, and that
// check is not replaced.
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "math_elaboration.hpp"
#include "math_proof_body.hpp"
#include "math_schema.hpp"
#include "math_typed.hpp"

#include <cstddef>
#include <string>
#include <vector>

namespace cppl::driver::math {
bool TypedLaws::cite(const frontend::TokenStream& stream, const Node& citing, const std::string& name,
                     std::vector<obligations::Obligation>& obligations) {
    if (positions.contains(name))
        return true;
    // SCHEMA-018. An earlier Law is one stated before the Law whose body names
    // it, so a chain of citations ends.
    const Untyped* found = nullptr;
    std::size_t count = 0;
    for (auto [entry, last] = untyped.equal_range(name); entry != last; ++entry)
        if (entry->second.span.offset < horizon) {
            found = &entry->second;
            ++count;
        }
    if (!found)
        return false;
    const auto refused = [&](const std::string& reason) {
        return Error(citing.line, "'" + name + "' is an earlier Law, but " + reason + " (SCHEMA-098)");
    };
    const auto unread = [&](const std::string& reason) {
        return refused("its statement does not read as a mathematical Law: " + reason);
    };
    if (count != 1)
        throw refused("the unit states more than one Law of that name");
    if (!found->refusal.empty())
        throw refused(found->refusal);
    const Node* law = found->read;
    if (!law) {
        const auto text = std::string(stream.spelling(found->span));
        if (text.contains('#'))
            throw unread("a preprocessor directive stands in it");
        try {
            const auto parsed = parse_concrete(found->proof ? text + ";" : text);
            detail::check(parsed.parts.size() == 1 && parsed[0].form == Form::Schema && parsed[0].text == name, parsed,
                          "it is not one Law");
            stated.push_back(concrete_statement(parsed[0], found->proof != nullptr));
        } catch (const Error& error) {
            throw unread(error.what());
        }
        law = &stated.back();
    }
    if (!structural(*law))
        throw unread("it writes a term or a type that no typed claim states");

    const auto proven = claims.size();
    const auto owed = obligations.size();
    const auto budget = available;
    const auto before = horizon;
    const auto known = positions;
    const auto readable = written;
    auto span = found->span;
    if (found->proof)
        span.length = found->proof->body.end() - span.offset;
    std::string failure;
    // An attempt that proves nothing leaves no claim and no name behind.
    const auto failed = [&](const char* reason) {
        if (failure.empty())
            failure = reason;
        claims.erase(claims.begin() + static_cast<std::ptrdiff_t>(proven), claims.end());
        obligations.erase(obligations.begin() + static_cast<std::ptrdiff_t>(owed), obligations.end());
        available = budget;
        horizon = before;
        positions = known;
        written = readable;
    };
    bool unproven = false;
    // The body of the Law proves its statement where it reads as the body of a
    // mathematical Law. Otherwise the automation is asked, as for a Law
    // without a body.
    for (const bool body : {true, false}) {
        if (body && !found->proof)
            continue;
        auto location = found->location;
        const source::SourceRange range{location, span};
        horizon = found->span.offset;
        try {
            const auto sequent = declared_sequent(*law);
            const auto position =
                body ? prove(stream, *law, sequent, found->proof->statements, location, range, obligations)
                     : automatic(stream, *law, sequent, location, range, obligations);
            // The claim stands only where the kernel accepts its proof.
            proof::Body{*this, stream, *law, location, obligations}.settle(owed);
            horizon = before;
            publish(*law, position);
            return true;
        } catch (const ProofFailure& error) {
            unproven = true;
            failed(error.what());
        } catch (const Error& error) {
            failed(error.what());
        }
    }
    if (unproven)
        throw ProofFailure(refused("its statement, read as a mathematical Law, is not proven: " + failure).what());
    throw unread(failure);
}
} // namespace cppl::driver::math
