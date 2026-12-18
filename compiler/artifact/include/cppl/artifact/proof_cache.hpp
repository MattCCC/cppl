#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/source/digest.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::artifact {

// Entries of the proof-search cache (TRUST.md 32.4, ARCHITECTURE.md 71).
//
// A search is asked for evidence of one goal. What it answers depends on that
// goal, on the definitions the goal calls, on the search itself and on the
// kernel that decides which candidate holds, and on nothing else: the source,
// the VIR and the obligation the goal came from are generated again by every
// compile, and only the question they ask reaches the search. An entry is keyed
// by all of what the answer depends on (`search_key`), so a change to any of it
// is a different key, and the entry of the earlier question is never consulted
// for the new one.
//
// An entry is a proof evidence document of exactly one obligation: the goal,
// the proof the kernel accepted for it and the strategy that found it, with
// every definition the goal and the proof depend on. `cppl-recheck` checks one
// like any other evidence.
//
// A cache is untrusted input, whoever can write to it. Reading an entry
// establishes only that its text is, byte for byte, the entry this compiler
// writes for the goal asked, under the definitions the goal has now, with the
// answer it holds. Whether that proof proves the goal is decided by the kernel
// each time the entry is used, never by the cache.
//
// Version 2 numbers a definition by where the goal first reaches it rather than
// by its place in the unit that asked (portable.hpp), so an entry answers the
// same question asked by another unit, or by one that defines more than it did.
// The key still tells apart the orders a unit can admit those definitions in:
// the search compares definitions by that order, so it is part of what the
// answer depends on, and an entry is always what the search itself would find.
inline constexpr std::string_view kSearchCacheFormat = "cppl-proof-cache";
inline constexpr std::uint32_t kSearchCacheVersion = 2;

// What, besides its question, a search's answer depends on: the compiler that
// searched, by its version, its declared verification semantics and the
// digest of its semantic sources, which covers the search (TRUST.md
// TCB-XTU-008). The kernel and formal-core versions are those this is linked
// with.
struct SearchIdentity {
    std::string compiler;
    std::string semantics;
    source::Digest verifier;
};

// What a search found: evidence the kernel accepted, and how it was found.
struct SearchAnswer {
    kernel::ProofTerm proof;
    std::string strategy;
};

// Keep the directory name and the canonical document bound to one key.
struct SearchEntry {
    source::Digest key;
    std::string text;
};

[[nodiscard]] std::optional<SearchEntry> make_search_entry(const SearchIdentity& identity,
                                                           const kernel::Context& context,
                                                           const kernel::Proposition& goal,
                                                           const kernel::ProofTerm& proof, std::string_view strategy);

// Stop serialization as soon as the entry cannot fit the store. A partial
// document never reaches the reader or the cache.
[[nodiscard]] std::optional<SearchEntry> make_search_entry(const SearchIdentity& identity,
                                                           const kernel::Context& context,
                                                           const kernel::Proposition& goal,
                                                           const kernel::ProofTerm& proof, std::string_view strategy,
                                                           std::size_t limit);

// The definitions of `context` that `goal`, and `proof` when given, depend on:
// each one either calls, and each one those call in turn, each after those it
// calls. Nothing when one of them is not in the context: a dependency that
// cannot be named is never reuse's to assume (TRUST.md TCB-CACHE-004).
[[nodiscard]] std::optional<std::vector<kernel::Definition>> search_dependencies(const kernel::Context& context,
                                                                                 const kernel::Proposition& goal,
                                                                                 const kernel::ProofTerm* proof);

// The key of a search for `goal` under `context`: SHA-256 over this format and
// version, `identity`, the kernel and formal-core versions, and the canonical
// text of the goal and of every definition it depends on, names included.
// Nothing when a dependency is missing.
[[nodiscard]] std::optional<source::Digest> search_key(const SearchIdentity& identity, const kernel::Context& context,
                                                       const kernel::Proposition& goal);

// The text of the entry recording `answer` for `goal` under `context`. Nothing
// when a dependency is missing, or when the entry would be larger than a reader
// accepts.
[[nodiscard]] std::optional<std::string> write_search_entry(const SearchIdentity& identity,
                                                            const kernel::Context& context,
                                                            const kernel::Proposition& goal,
                                                            const SearchAnswer& answer);

// The answer `text` records for `goal` under `context`, or why it is not one.
// Refuses every text that is not exactly what `write_search_entry` writes for
// this identity, goal and context with the answer the text holds: a corrupt,
// truncated or foreign entry, one of another goal, of definitions since
// changed, of another compiler, kernel or core, or one whose proof depends on a
// definition the context does not have. The proof is not checked here.
[[nodiscard]] std::expected<SearchAnswer, std::string> read_search_entry(std::string_view text,
                                                                         const SearchIdentity& identity,
                                                                         const kernel::Context& context,
                                                                         const kernel::Proposition& goal);

} // namespace cppl::artifact
