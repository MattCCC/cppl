#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::artifact {

// Proof evidence: everything the kernel needs to check again, in another
// process and without the compiler, every obligation one compilation proved
// (SPEC.md FFI-003, TRUST.md "Independent rechecking").
//
// A document holds the definitions the kernel admitted, in the order it
// admitted them, and for each obligation the proposition it states, the trusted
// premises the kernel checked it relative to and the proof term it accepted,
// arithmetic certificates included. What names an obligation - its identity,
// origin, subject and source location - and the strategy that found its proof
// are carried for a reader's report and never decide anything.
//
// The text is a canonical S-expression. A form is `(tag item...)`; an item is a
// form, a decimal integer with no leading zero and no `-0`, a bare symbol, or a
// string written `<length>:<bytes>` with its length in bytes. Items are parted
// by one space, and each definition and obligation starts a line of its own.
// A given document has exactly one spelling, so two compilations that prove the
// same obligations the same way write the same bytes.
//
// To a reader it is untrusted input. Reading establishes only that the bytes
// are a well-formed document of this format version within the bounds below;
// what the document claims is established by `recheck`, which puts every proof
// to the kernel and nothing else.
inline constexpr std::string_view kEvidenceMagic = "cppl-evidence";
inline constexpr std::uint32_t kEvidenceVersion = 1;
inline constexpr std::uint32_t kTypedEvidenceVersion = 2;

// Bounds on what a reader accepts. A reader never scans, nests or allocates
// past them, whatever the input claims.
inline constexpr std::size_t kMaxEvidenceBytes = std::size_t{64} << 20U;
inline constexpr std::size_t kMaxEvidenceForms = std::size_t{1} << 22U;
// The reader, the writer and the kernel each recurse once per form a document
// nests, so the depth bounds their stack: at this depth the kernel's check
// stays within a default 8 MiB stack even in a sanitized build, whose frames
// are several times larger. The deepest document the compiler writes for any
// fixture nests 133 forms; a document nesting deeper than this is refused,
// even one the kernel would accept.
// The depth bound also covers the implied nesting of a goal and the
// premises under which it is checked, stored separately on the wire.
inline constexpr std::size_t kMaxEvidenceDepth = 256;
inline constexpr std::size_t kMaxEvidenceText = std::size_t{1} << 16U;
inline constexpr std::size_t kMaxEvidenceDefinitions = std::size_t{1} << 16U;
inline constexpr std::size_t kMaxEvidenceObligations = std::size_t{1} << 16U;

// A trusted law an obligation was proven relative to: its name, for the
// report, and the proposition the kernel supposed.
struct EvidencePremise {
    std::string name;
    kernel::Proposition proposition;
};

struct EvidenceLocation {
    std::string file;
    std::uint32_t line = 0;
    std::uint32_t column = 0;
};

struct EvidenceObligation {
    std::string id;      // the obligation's identity as the compiler wrote it
    std::string origin;  // what kind of obligation it is, in words
    std::string subject; // what it is about, in words
    EvidenceLocation location;
    std::string strategy; // how its proof was found
    kernel::Proposition goal;
    // The proposition checked is `p1 -> (p2 -> ... goal)`, the first premise
    // outermost. A reader builds it from these; it is never written out.
    std::vector<EvidencePremise> premises;
    // Absent for an explicit trusted assumption, which is assumed and has no
    // proof (SPEC.md 27). It is reported as such and never as proven.
    std::optional<kernel::ProofTerm> proof;
    // SCHEMA-067. A canonical typed reduction, never a proof by itself.
    std::string schema{};
};

struct SchemaNode {
    std::string tag;
    std::size_t slot{};
    std::vector<SchemaNode> parts{};
    bool operator==(const SchemaNode&) const = default;
};

struct SchemaClaim {
    SchemaNode statement;
    std::string identity;
    kernel::Proposition goal;
};

// Reconstruct the sufficient obligation at issuance and again on replay.
[[nodiscard]] std::string encode_schema(const SchemaNode& statement);
// SCHEMA-100. The nodes of a certificate, for a writer that records or issues
// again a claim of another. What it writes is read anew.
[[nodiscard]] std::expected<SchemaNode, std::string> decode_schema(std::string_view certificate);
// An earlier claim as a certificate names it: by its place among the claims of
// the unit and by its identity.
struct NamedClaim {
    std::size_t place{};
    std::string identity;
};
[[nodiscard]] std::vector<NamedClaim> named_claims(const SchemaNode& certificate);
// Names the claims of a certificate as `names` does, by the places that they
// have in it. False where one has no name there, or where claims that stand one
// after the other do not.
[[nodiscard]] bool rename_claims(SchemaNode& certificate, const std::map<std::size_t, NamedClaim>& names);
[[nodiscard]] std::string schema_id(std::string_view certificate, const std::string& digest);
[[nodiscard]] bool scalar_theorem(std::string_view certificate);
[[nodiscard]] std::expected<SchemaClaim, std::string> reduce_schema(std::string_view certificate,
                                                                    const std::vector<SchemaClaim>& prefix);
// A producer may request the pre-reduction obligation to guide its search.
// The output is never accepted as a premise or as a replay input.
[[nodiscard]] std::expected<SchemaClaim, std::string> reduce_schema(std::string_view certificate,
                                                                    const std::vector<SchemaClaim>& prefix,
                                                                    SchemaNode* required);
// SCHEMA-077. What the claim named by a statement's `forall_elim` edge
// concludes at the edge's arguments, for a writer that binds that conclusion
// without stating it. The statement's own goal is not read. The result is
// never a premise or a replay input: a statement that carries it as its goal
// is reduced and checked like any other.
[[nodiscard]] std::expected<SchemaNode, std::string> applied_schema(std::string_view certificate,
                                                                    const std::vector<SchemaClaim>& prefix);
// SCHEMA-077. A statement, and terms of its scope with their types, as the
// reader reads them: definitions unfolded and witnesses resolved, before any
// edge is interpreted. A writer compares and instantiates propositions in
// this form.
struct SchemaReading {
    SchemaNode statement;
    std::vector<SchemaNode> terms;
    std::vector<SchemaNode> types;
    // SCHEMA-078. Types written in that scope, checked as a binder's is.
    std::vector<SchemaNode> sorts;
    // SCHEMA-086. The places of the premises that an earlier reading gave,
    // and the number of premises for such a goal: they state carrier values
    // where a source proposition states values of a quotient. Only a writer
    // names them; every proposition of a certificate is read as a source one.
    std::set<std::size_t> computed;
};
[[nodiscard]] std::expected<SchemaReading, std::string> expanded_schema(std::string_view certificate,
                                                                        const std::vector<SchemaClaim>& prefix,
                                                                        std::vector<SchemaNode> terms,
                                                                        std::vector<SchemaNode> sorts = {},
                                                                        std::set<std::size_t> computed = {});
// A typed proposition stated where `from` binders were in force, restated
// where `to` are. With an argument, the binder at `from` is that term.
[[nodiscard]] std::expected<SchemaNode, std::string> rebase_schema(const SchemaNode& proposition, std::size_t from,
                                                                   std::size_t to,
                                                                   const SchemaNode* argument = nullptr);
[[nodiscard]] bool uniform_schema_proof(const kernel::Proposition& goal, const kernel::ProofTerm& proof);

struct EvidenceDocument {
    std::string kernel; // kernel::kKernelVersion of the kernel that accepted it
    std::string core;   // kernel::kFormalCoreVersion
    std::vector<kernel::Definition> definitions;
    std::vector<EvidenceObligation> obligations;
};

[[nodiscard]] std::string write_evidence(const EvidenceDocument& document);

// Checks the typed correspondence, before either native or extracted
// proof checking. Every core proof must still pass the chosen checker.
[[nodiscard]] std::expected<void, std::string> validate_reductions(const EvidenceDocument& document);

// The document `text` holds, or why it is not one. Refuses anything this format
// version would not have written byte for byte.
[[nodiscard]] std::expected<EvidenceDocument, std::string> read_evidence(std::string_view text);

// The proposition the kernel is asked to accept for `obligation`.
[[nodiscard]] kernel::Proposition checked_proposition(const EvidenceObligation& obligation);

// The definitions a goal and its proof, or a definition, call directly, by id,
// each once in the order first called.
// Found by the walk that writes them, which covers every former, so a former
// the kernel gains is covered as soon as it can be written.
[[nodiscard]] std::vector<std::uint32_t> called_definitions(const kernel::Proposition& goal,
                                                            const kernel::ProofTerm* proof);
[[nodiscard]] std::vector<std::uint32_t> called_definitions(const kernel::Definition& definition);

enum class RecheckStatus : std::uint8_t {
    Proven,         // the kernel accepted its proof, which rests on no premise
    ProvenRelative, // the kernel accepted its proof relative to the trusted premises it lists, each named
    Trusted,        // a named, well-formed explicit assumption with no proof
    Rejected,       // the kernel refused it, or a premise it lists has no name
};

struct RecheckedObligation {
    RecheckStatus status = RecheckStatus::Rejected;
    std::string detail; // why it was rejected
};

struct Recheck {
    // Set when nothing in the document can be checked: it was written for
    // another kernel or core, or the kernel refused one of its definitions.
    std::optional<std::string> refused;
    // One per obligation, in the document's order. Empty when refused.
    std::vector<RecheckedObligation> obligations;
    // The definitions the kernel admitted, in the document's order: those a
    // resource certificate bound to this evidence may call (certificate.hpp).
    // Incomplete when refused.
    kernel::Context context;

    [[nodiscard]] bool passed() const;
};

// Rebuilds the definitions through kernel::Context::define and puts every
// obligation's proof to kernel::check. Trusts nothing in the document.
[[nodiscard]] Recheck recheck(const EvidenceDocument& document);

} // namespace cppl::artifact
