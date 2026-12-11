#include "cppl/artifact/proof_cache.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/source/digest.hpp"

#include <cstdint>
#include <expected>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact {

namespace {

// What an entry's one obligation says it is. Fixed, like every field an entry
// does not take from its question or its answer, so an entry has one writing.
constexpr std::string_view kSearchOrigin = "proof search";

// The document an entry is: `goal`, with `proof` when it records an answer,
// over `dependencies`, under the kernel and core this is linked with.
EvidenceDocument entry_document(std::string id, const kernel::Proposition& goal,
                                std::vector<kernel::Definition> dependencies, const SearchAnswer* answer) {
    EvidenceDocument document;
    document.kernel = std::string(kernel::kKernelVersion);
    document.core = std::string(kernel::kFormalCoreVersion);
    document.definitions = std::move(dependencies);
    EvidenceObligation recorded;
    recorded.id = std::move(id);
    recorded.origin = std::string(kSearchOrigin);
    recorded.goal = goal;
    if (answer != nullptr) {
        recorded.strategy = answer->strategy;
        recorded.proof = answer->proof;
    }
    document.obligations.push_back(std::move(recorded));
    return document;
}

// The entry's text, unread: what `write_search_entry` checks a reader accepts,
// and what `read_search_entry` compares the text it was given with.
std::optional<std::string> entry_text(const SearchIdentity& identity, const kernel::Context& context,
                                      const kernel::Proposition& goal, const SearchAnswer& answer) {
    const std::optional<source::Digest> key = search_key(identity, context, goal);
    std::optional<std::vector<kernel::Definition>> dependencies = search_dependencies(context, goal, &answer.proof);
    if (!key.has_value() || !dependencies.has_value()) {
        return std::nullopt;
    }
    return write_evidence(entry_document(key->to_hex(), goal, std::move(*dependencies), &answer));
}

} // namespace

std::optional<std::vector<kernel::Definition>> search_dependencies(const kernel::Context& context,
                                                                   const kernel::Proposition& goal,
                                                                   const kernel::ProofTerm* proof) {
    // Each definition is visited once, and only a definition the context has
    // is visited, so the walk ends after at most as many steps as the context
    // has definitions, whatever calls what.
    std::set<std::uint32_t> needed;
    const std::set<std::uint32_t> called = called_definitions(goal, proof);
    std::vector<std::uint32_t> pending(called.begin(), called.end());
    while (!pending.empty()) {
        const std::uint32_t id = pending.back();
        pending.pop_back();
        if (!needed.insert(id).second) {
            continue;
        }
        const kernel::Definition* definition = context.lookup(kernel::DefId{id});
        if (definition == nullptr) {
            return std::nullopt;
        }
        for (const std::uint32_t callee : called_definitions(*definition)) {
            if (!needed.contains(callee)) {
                pending.push_back(callee);
            }
        }
    }
    // In the order the context admitted them, which is an order each of them
    // can be admitted in again: a definition calls only those before it.
    std::vector<kernel::Definition> dependencies;
    dependencies.reserve(needed.size());
    for (const kernel::Definition& definition : context.definitions()) {
        if (needed.contains(definition.id.value)) {
            dependencies.push_back(definition);
        }
    }
    return dependencies;
}

std::optional<source::Digest> search_key(const SearchIdentity& identity, const kernel::Context& context,
                                         const kernel::Proposition& goal) {
    std::optional<std::vector<kernel::Definition>> dependencies = search_dependencies(context, goal, nullptr);
    if (!dependencies.has_value()) {
        return std::nullopt;
    }
    // Every field is length-prefixed or of fixed width, so no two questions
    // are hashed as the same bytes.
    source::Hasher hasher;
    hasher.update_field(kSearchCacheFormat);
    hasher.update_u64(kSearchCacheVersion);
    hasher.update_field(identity.compiler);
    hasher.update_field(identity.semantics);
    hasher.update(identity.verifier.bytes.data(), identity.verifier.bytes.size());
    hasher.update_field(kernel::kKernelVersion);
    hasher.update_field(kernel::kFormalCoreVersion);
    hasher.update_field(write_evidence(entry_document({}, goal, std::move(*dependencies), nullptr)));
    return hasher.finish();
}

std::optional<std::string> write_search_entry(const SearchIdentity& identity, const kernel::Context& context,
                                              const kernel::Proposition& goal, const SearchAnswer& answer) {
    std::optional<std::string> text = entry_text(identity, context, goal, answer);
    // An entry no reader accepts, past a bound of the format, is not written:
    // it could only ever be refused.
    if (!text.has_value() || !read_evidence(*text).has_value()) {
        return std::nullopt;
    }
    return text;
}

std::expected<SearchAnswer, std::string> read_search_entry(std::string_view text, const SearchIdentity& identity,
                                                           const kernel::Context& context,
                                                           const kernel::Proposition& goal) {
    std::expected<EvidenceDocument, std::string> document = read_evidence(text);
    if (!document.has_value()) {
        return std::unexpected("the entry is not proof evidence this compiler reads: " + document.error());
    }
    if (document->obligations.size() != 1) {
        return std::unexpected(std::string("the entry does not record exactly one proof"));
    }
    EvidenceObligation& recorded = document->obligations.front();
    if (!recorded.proof.has_value()) {
        return std::unexpected(std::string("the entry does not record exactly one proof"));
    }
    SearchAnswer answer{std::move(*recorded.proof), std::move(recorded.strategy)};
    // Written again from what is asked now, the entry is the same text only if
    // it was written for this goal, under these definitions, by a compiler of
    // this identity, and its proof calls nothing the context does not have.
    const std::optional<std::string> expected = entry_text(identity, context, goal, answer);
    if (!expected.has_value()) {
        return std::unexpected(std::string("the entry's proof depends on a definition this compile does not have"));
    }
    if (*expected != text) {
        return std::unexpected(std::string("the entry was not written for this search: its goal, a definition it "
                                           "depends on, or the compiler, kernel or core that wrote it differs"));
    }
    return answer;
}

} // namespace cppl::artifact
