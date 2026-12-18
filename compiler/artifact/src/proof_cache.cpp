#include "cppl/artifact/proof_cache.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/portable.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/source/digest.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact {

namespace {

// What an entry's one obligation says it is. Fixed, like every field an entry
// does not take from its question or its answer, so an entry has one writing.
constexpr std::string_view kSearchOrigin = "proof search";

} // namespace

std::optional<std::vector<kernel::Definition>> search_dependencies(const kernel::Context& context,
                                                                   const kernel::Proposition& goal,
                                                                   const kernel::ProofTerm* proof) {
    return portable_dependencies(context, goal, proof);
}

std::optional<source::Digest> search_key(const SearchIdentity& identity, const kernel::Context& context,
                                         const kernel::Proposition& goal) {
    const auto question = search_question(context, goal);
    if (!question.has_value()) {
        return std::nullopt;
    }
    // The definitions by their own numbers. The kernel orders terms by the
    // definitions they call, and the search meets them in that order, so of two
    // units that admit the same definitions in another order each may find
    // another proof. Only the order reaches the search, never the numbers.
    std::map<std::uint32_t, std::uint64_t> admitted;
    for (std::size_t index = 0; index < question->definitions.size(); ++index) {
        admitted.emplace(question->definitions[index], index);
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
    hasher.update_field(question->text);
    hasher.update_u64(admitted.size());
    for (const auto& [number, index] : admitted) {
        hasher.update_u64(index);
    }
    return hasher.finish();
}

std::optional<SearchEntry> make_search_entry(const SearchIdentity& identity, const kernel::Context& context,
                                             const kernel::Proposition& goal, const kernel::ProofTerm& proof,
                                             std::string_view strategy) {
    return make_search_entry(identity, context, goal, proof, strategy, kMaxEvidenceBytes);
}

std::optional<SearchEntry> make_search_entry(const SearchIdentity& identity, const kernel::Context& context,
                                             const kernel::Proposition& goal, const kernel::ProofTerm& proof,
                                             std::string_view strategy, std::size_t limit) {
    const std::optional<source::Digest> key = search_key(identity, context, goal);
    if (!key.has_value()) {
        return std::nullopt;
    }
    auto text = write_portable_answer(context, goal, key->to_hex(), kSearchOrigin, strategy, proof, limit);
    if (!text) {
        return std::nullopt;
    }
    return SearchEntry{*key, std::move(*text)};
}

std::optional<std::string> write_search_entry(const SearchIdentity& identity, const kernel::Context& context,
                                              const kernel::Proposition& goal, const SearchAnswer& answer) {
    auto entry = make_search_entry(identity, context, goal, answer.proof, answer.strategy);
    if (!entry) {
        return std::nullopt;
    }
    return std::move(entry->text);
}

std::expected<SearchAnswer, std::string> read_search_entry(std::string_view text, const SearchIdentity& identity,
                                                           const kernel::Context& context,
                                                           const kernel::Proposition& goal) {
    // Read, the entry is this goal's under these definitions, byte for byte.
    std::expected<PortableEvidence, std::string> evidence = read_portable(text, context, goal);
    if (!evidence.has_value()) {
        return std::unexpected("the entry is refused: " + evidence.error());
    }
    // read_portable already rewrote and compared the entire document.
    // Match every field fixed by make_search_entry against this search.
    // Only the strategy and proof are supplied by the answer.
    const auto key = search_key(identity, context, goal);
    if (!key || evidence->id != key->to_hex() || evidence->origin != kSearchOrigin || !evidence->subject.empty() ||
        !evidence->premises.empty()) {
        return std::unexpected(std::string("the entry was not written for this search: its goal, a definition it "
                                           "depends on, or the compiler, kernel or core that wrote it differs"));
    }
    return SearchAnswer{std::move(evidence->proof), std::move(evidence->strategy)};
}

} // namespace cppl::artifact
