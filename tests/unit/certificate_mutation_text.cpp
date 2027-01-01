// The mutants of what binds a certificate -- its binding, the origin of each
// summary, each implementation identity -- and of its text: every prefix,
// every separator doubled or exchanged, and every number and string length
// respelled, grown or made too large for its field (RFC 0031 section 12;
// SPEC.md MEM-021).

#include "certificate_mutation_test_support.hpp"
#include "cppl/artifact/certificate.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/testing/test.hpp"

#include <algorithm>
#include <cctype>
#include <cstddef>
#include <cstdlib>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

namespace certificate_mutation {
namespace {

namespace resource = cppl::resource;

using Certificate = resource::Certificate;

struct Sweep {
    std::size_t first;
    std::size_t stride;
};

// CTest assigns each byte and token position to exactly one process.
// The standalone executable covers the whole certificate.
Sweep sweep() {
    // NOLINTNEXTLINE(concurrency-mt-unsafe): the test runs on a single thread.
    const char* part = std::getenv("CPPL_CERTIFICATE_PART");
    if (part != nullptr) {
        for (std::size_t index = 0; index < CPPL_CERTIFICATE_PARTS; ++index) {
            if (std::to_string(index) == part) {
                return {index, CPPL_CERTIFICATE_PARTS};
            }
        }
        cppl::testing::fail(__FILE__, __LINE__, "invalid certificate mutation part");
    }
    return {0, 1};
}

bool called(const Certificate& certificate, const std::string& symbol, const std::string& implementation) {
    for (const auto& function : certificate.functions) {
        for (const auto& callee : function.program.callees) {
            if (callee.symbol == symbol && callee.implementation == implementation) {
                return true;
            }
        }
    }
    return false;
}

bool asserted_model(const resource::Summary& summary) {
    return summary.origin == resource::SummaryOrigin::Asserted && summary.implementation.starts_with("cppl-model:");
}

template <typename Change> void changed(const Case& base, Tally& tally, const std::string& what, const Change& change) {
    Certificate mutant = base.certificate;
    change(mutant);
    put(base, tally, what, mutant);
}

// One token of the canonical text a mutant respells: a number, or the length
// that starts a string.
struct Token {
    std::size_t begin = 0;
    std::size_t end = 0;
    bool length = false;
};

std::vector<Token> tokens(std::string_view text) {
    std::vector<Token> found;
    std::size_t at = 0;
    while (at < text.size()) {
        const bool starts = std::isdigit(static_cast<unsigned char>(text[at])) != 0 &&
                            (at == 0 || text[at - 1] == ' ' || text[at - 1] == '(' || text[at - 1] == '\n');
        if (!starts) {
            ++at;
            continue;
        }
        std::size_t end = at;
        while (end < text.size() && std::isdigit(static_cast<unsigned char>(text[end])) != 0) {
            ++end;
        }
        if (end < text.size() && text[end] == ':') {
            found.push_back(Token{at, end, true});
            at = end + 1 + std::stoull(std::string(text.substr(at, end - at)));
        } else {
            found.push_back(Token{at, end, false});
            at = end;
        }
    }
    return found;
}

bool same_programs(const Certificate& left, const Certificate& right) {
    if (left.functions.size() != right.functions.size() || !(left.imports == right.imports)) {
        return false;
    }
    for (std::size_t index = 0; index < left.functions.size(); ++index) {
        if (!(left.functions[index].program == right.functions[index].program)) {
            return false;
        }
    }
    return true;
}

template <typename T> bool within(const std::vector<T>& items, const std::vector<T>& of) {
    return std::ranges::all_of(items, [&](const T& item) { return std::ranges::find(of, item) != of.end(); });
}

// Whether `read` is `base` with some node's persistent facts a subset of its
// own, which is a valid certificate still: a node may forget a fact (MEM-018).
bool forgets_facts(Certificate read, const Certificate& base) {
    if (read.functions.size() != base.functions.size()) {
        return false;
    }
    for (std::size_t function = 0; function < read.functions.size(); ++function) {
        auto& nodes = read.functions[function].nodes;
        const auto& theirs = base.functions[function].nodes;
        if (nodes.size() != theirs.size()) {
            return false;
        }
        for (std::size_t node = 0; node < nodes.size(); ++node) {
            auto& mine = nodes[node].input.resources;
            const auto& original = theirs[node].input.resources;
            if (!within(mine.provenance, original.provenance) || !within(mine.extents, original.extents) ||
                !within(mine.null, original.null)) {
                return false;
            }
            mine.provenance = original.provenance;
            mine.extents = original.extents;
            mine.null = original.null;
        }
    }
    return cppl::artifact::write_certificate(read) == cppl::artifact::write_certificate(base);
}

// Whether `read` is `base` but for the input of a node no feasible edge
// reaches: no execution starts there, as the structural mutants skip it too.
bool unreached_input(Certificate read, const Certificate& base) {
    if (read.functions.size() != base.functions.size()) {
        return false;
    }
    for (std::size_t function = 0; function < read.functions.size(); ++function) {
        auto& nodes = read.functions[function].nodes;
        const auto& theirs = base.functions[function];
        const std::vector<bool> live = reached(theirs);
        if (nodes.size() != theirs.nodes.size()) {
            return false;
        }
        for (std::size_t node = 0; node < nodes.size(); ++node) {
            if (!live[node]) {
                nodes[node].input = theirs.nodes[node].input;
            }
        }
    }
    return cppl::artifact::write_certificate(read) == cppl::artifact::write_certificate(base);
}

// Whether `read` is `base` but for steps of edges that derive, from the state
// their node leaves, what the original steps derive: the same edge proofs to
// the checker, as the structural mutants skip them too.
bool steps_alike(Certificate read, const Case& base) {
    if (read.functions.size() != base.certificate.functions.size()) {
        return false;
    }
    // Only a text differing from the original in steps alone is compared.
    Certificate restored = read;
    for (std::size_t function = 0; function < read.functions.size(); ++function) {
        auto& edges = restored.functions[function].edges;
        const auto& theirs = base.certificate.functions[function].edges;
        if (edges.size() != theirs.size()) {
            return false;
        }
        for (std::size_t position = 0; position < edges.size(); ++position) {
            edges[position].steps = theirs[position].steps;
        }
    }
    const std::string original_text = cppl::artifact::write_certificate(base.certificate);
    if (cppl::artifact::write_certificate(restored) != original_text) {
        return false;
    }
    for (std::size_t function = 0; function < read.functions.size(); ++function) {
        auto& mine = read.functions[function];
        const auto& theirs = base.certificate.functions[function];
        for (std::size_t position = 0; position < mine.edges.size(); ++position) {
            auto& proof = mine.edges[position];
            const auto& original = theirs.edges[position];
            if (original.node >= theirs.nodes.size()) {
                return false;
            }
            const auto left = resource::derive_node(base.certificate, *base.definitions, function, original.node,
                                                    theirs.nodes[original.node]);
            if (!left || original.edge >= left->edges.size()) {
                return false;
            }
            const resource::NodeState& from = left->edges[original.edge];
            const auto derived = resource::derive_edge(theirs.program, from, proof.steps);
            const auto expected = resource::derive_edge(theirs.program, from, original.steps);
            if (!derived || !expected || derived->owed != expected->owed || derived->state != expected->state) {
                return false;
            }
            proof.steps = original.steps;
        }
    }
    return cppl::artifact::write_certificate(read) == original_text;
}

// Whether `read` is `base` with some citation of evidence moved to another
// proven entry stating the same proposition: the same discharge, as the
// structural mutants skip it too.
bool cites_alike(Certificate read, const Case& base) {
    const auto& entries = base.obligations;
    const auto alike = [&](std::vector<resource::Discharge>& mine, const std::vector<resource::Discharge>& theirs) {
        if (mine.size() != theirs.size()) {
            return false;
        }
        for (std::size_t at = 0; at < mine.size(); ++at) {
            const auto* cited = std::get_if<resource::FromEvidence>(&mine[at]);
            const auto* original = std::get_if<resource::FromEvidence>(&theirs[at]);
            if (cited == nullptr || original == nullptr || cited->obligation >= entries.size() ||
                original->obligation >= entries.size()) {
                continue;
            }
            const auto& entry = entries[cited->obligation];
            if (entry.status == resource::EvidenceEntry::Status::Proven &&
                entry.goal == entries[original->obligation].goal) {
                mine[at] = theirs[at];
            }
        }
        return true;
    };
    if (read.functions.size() != base.certificate.functions.size()) {
        return false;
    }
    for (std::size_t function = 0; function < read.functions.size(); ++function) {
        auto& mine = read.functions[function];
        const auto& theirs = base.certificate.functions[function];
        if (mine.nodes.size() != theirs.nodes.size() || mine.edges.size() != theirs.edges.size()) {
            return false;
        }
        for (std::size_t node = 0; node < mine.nodes.size(); ++node) {
            if (!alike(mine.nodes[node].discharges, theirs.nodes[node].discharges)) {
                return false;
            }
        }
        for (std::size_t edge = 0; edge < mine.edges.size(); ++edge) {
            if (!alike(mine.edges[edge].discharges, theirs.edges[edge].discharges)) {
                return false;
            }
        }
    }
    return cppl::artifact::write_certificate(read) == cppl::artifact::write_certificate(base.certificate);
}

// Where a text mutant changes the text: the offset and the text around it.
std::string near(std::string_view text, std::size_t at) {
    const std::size_t from = at < 24 ? 0 : at - 24;
    std::string shown;
    for (const char character : text.substr(from, 48)) {
        shown += character == '\n' ? '|' : character;
    }
    return "at " + std::to_string(at) + " in '" + shown + "'";
}

// A text mutant is refused by the reader, or read as a certificate of other
// programs -- which the consumer's comparison with the program it lowered
// refuses (resource_gate.cpp) -- or rejected by the checker.
void respelled(const Case& base, Tally& tally, const std::string& what, const std::string& text) {
    const auto read = cppl::artifact::read_certificate(text);
    if (!read) {
        ++tally.mutants;
        return;
    }
    if (!same_programs(*read, base.certificate)) {
        tally.skip("a text read as a certificate of other programs");
        return;
    }
    if (forgets_facts(*read, base.certificate)) {
        tally.skip("a text read as the certificate with a node forgetting a fact");
        return;
    }
    if (unreached_input(*read, base.certificate)) {
        tally.skip("a text read as the certificate with another input of a node no feasible edge reaches");
        return;
    }
    if (steps_alike(*read, base)) {
        tally.skip("a text read as the certificate with steps deriving what the original steps derive");
        return;
    }
    if (cites_alike(*read, base)) {
        tally.skip("a text read as the certificate citing other evidence of the proposition owed");
        return;
    }
    put(base, tally, "text " + what, *read);
}

} // namespace

void mutate_identities(const Case& base, Tally& tally) {
    changed(base, tally, "binding's calculus", [](Certificate& mutant) { mutant.binding.calculus += "x"; });
    changed(base, tally, "binding's kernel", [](Certificate& mutant) { mutant.binding.kernel += "x"; });
    changed(base, tally, "binding's core", [](Certificate& mutant) { mutant.binding.core += "x"; });
    changed(base, tally, "binding's evidence of another document",
            [](Certificate& mutant) { mutant.binding.evidence = std::string(64, 'b'); });
    changed(base, tally, "binding's evidence in uppercase",
            [](Certificate& mutant) { mutant.binding.evidence = std::string(64, 'A'); });
    changed(base, tally, "binding's evidence cut short",
            [](Certificate& mutant) { mutant.binding.evidence.pop_back(); });
    bool modeled = false;
    for (const auto& summary : base.certificate.imports) {
        modeled = modeled || asserted_model(summary);
    }
    if (base.catalog_from_binding && modeled) {
        // The checker reads the library-models component alone; the others,
        // as the target, are the consumer's to compare.
        const std::string& configuration = base.certificate.binding.configuration;
        const std::string name = "library-models=";
        const std::size_t at = configuration.find(name);
        if (at == std::string::npos) {
            cppl::testing::fail(__FILE__, __LINE__, base.name + ": an asserted model with no library-models component");
            return;
        }
        const std::size_t end = std::min(configuration.find(';', at), configuration.size());
        const std::string component = configuration.substr(at, end - at);
        changed(base, tally, "binding's library models misspelled",
                [&](Certificate& mutant) { mutant.binding.configuration.insert(at + name.size(), "x"); });
        changed(base, tally, "binding's library models named twice",
                [&](Certificate& mutant) { mutant.binding.configuration += ";" + component; });
        changed(base, tally, "binding's library models removed", [&](Certificate& mutant) {
            mutant.binding.configuration.erase(at, end - at + (end < configuration.size() ? 1 : 0));
        });
        tally.skip("a configuration component no model rests on, which the consumer compares");
    } else {
        tally.skip("a configuration no asserted model rests on, which the consumer compares");
    }
    for (std::size_t index = 0; index < base.certificate.functions.size(); ++index) {
        const auto& contract = base.certificate.functions[index].program.contract;
        const std::string which = "function " + std::to_string(index) + "'s ";
        for (const auto origin : {resource::SummaryOrigin::Imported, resource::SummaryOrigin::Asserted}) {
            changed(base, tally, which + "contract not checked here",
                    [&](Certificate& mutant) { mutant.functions[index].program.contract.origin = origin; });
        }
        if (called(base.certificate, contract.symbol, contract.implementation)) {
            changed(base, tally, which + "implementation identity",
                    [&](Certificate& mutant) { mutant.functions[index].program.contract.implementation += "x"; });
            changed(base, tally, which + "semantic identity",
                    [&](Certificate& mutant) { mutant.functions[index].program.contract.symbol += "x"; });
        } else {
            tally.skip("an identity no call in the document binds, which the consumer compares");
        }
        for (std::size_t callee = 0; callee < base.certificate.functions[index].program.callees.size(); ++callee) {
            changed(base, tally, which + "callee's implementation identity", [&](Certificate& mutant) {
                mutant.functions[index].program.callees[callee].implementation += "x";
            });
            changed(base, tally, which + "callee's semantic identity",
                    [&](Certificate& mutant) { mutant.functions[index].program.callees[callee].symbol += "x"; });
        }
    }
    for (std::size_t index = 0; index < base.certificate.imports.size(); ++index) {
        const auto& summary = base.certificate.imports[index];
        const std::string which = "import " + std::to_string(index) + "'s ";
        changed(base, tally, which + "origin checked",
                [&](Certificate& mutant) { mutant.imports[index].origin = resource::SummaryOrigin::Checked; });
        if (called(base.certificate, summary.symbol, summary.implementation) || asserted_model(summary)) {
            changed(base, tally, which + "implementation identity",
                    [&](Certificate& mutant) { mutant.imports[index].implementation += "x"; });
        } else {
            tally.skip("an identity no call in the document binds, which the consumer compares");
        }
    }
}

void mutate_text(const Case& base, Tally& tally) {
    const std::string text = cppl::artifact::write_certificate(base.certificate);
    const auto read = cppl::artifact::read_certificate(text);
    if (!read || cppl::artifact::write_certificate(*read) != text) {
        cppl::testing::fail(__FILE__, __LINE__, base.name + "'s certificate is not read back");
    }
    const auto [first, stride] = sweep();
    for (std::size_t length = first; length < text.size(); length += stride) {
        respelled(base, tally, "cut at " + std::to_string(length), text.substr(0, length));
    }
    // A separator inside a string is the string's content, and changing it
    // is a change of identity (mutate_identities).
    std::vector<bool> content(text.size(), false);
    const std::vector<Token> fields = tokens(text);
    for (const Token& token : fields) {
        if (token.length) {
            const auto length = std::stoull(text.substr(token.begin, token.end - token.begin));
            for (std::size_t at = token.end + 1; at < token.end + 1 + length && at < text.size(); ++at) {
                content[at] = true;
            }
        }
    }
    for (std::size_t at = first; at < text.size(); at += stride) {
        if ((text[at] != ' ' && text[at] != '\n') || content[at]) {
            continue;
        }
        std::string doubled = text;
        doubled.insert(at, 1, ' ');
        respelled(base, tally, "separator doubled " + near(text, at), doubled);
        std::string exchanged = text;
        exchanged[at] = text[at] == ' ' ? '\n' : ' ';
        respelled(base, tally, "separator exchanged " + near(text, at), exchanged);
    }
    for (std::size_t index = first; index < fields.size(); index += stride) {
        const Token& token = fields[index];
        const std::string spelled = text.substr(token.begin, token.end - token.begin);
        const auto value = std::stoull(spelled);
        const std::string where = std::string(token.length ? "length " : "number ") + near(text, token.begin) + " ";
        const auto respell = [&](const std::string& what, const std::string& replacement) {
            std::string mutant = text;
            mutant.replace(token.begin, token.end - token.begin, replacement);
            respelled(base, tally, where + what, mutant);
        };
        respell("with a leading zero", "0" + spelled);
        respell("+ 1", std::to_string(value + 1));
        if (value > 0) {
            respell("- 1", std::to_string(value - 1));
        }
        respell("2^32", "4294967296");
        respell("2^64", "18446744073709551616");
        respell("2^64 - 1", "18446744073709551615");
        respell("negative", "-" + spelled);
    }
}

} // namespace certificate_mutation
