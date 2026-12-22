#pragma once

#include "certificate_names.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "evidence_reader.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::artifact::detail {

// A recursive-descent reader of a resource certificate's canonical text
// (certificate.hpp). Its tokens, its bounds and its kernel formers are the
// evidence reader's, whose first failure it keeps in the same way. A list of
// numbers holds at most resource::kMaxVariables of them; every other list is a
// list of forms, which the evidence reader's form bound already counts.
//
// The certificate's structure is read in certificate_read.cpp, its states and
// summaries in certificate_read_state.cpp, and its operations and proofs in
// certificate_read_program.cpp. A production named `*_rest` reads the fields
// and the end of a form the caller opened.
class CertificateReader final : public Reader {
  public:
    using Reader::Reader;

    std::optional<resource::Certificate> resource_certificate();

  private:
    // A list of variables, generations or versions: `(tag number...)`.
    template <typename Variable> bool variables(std::string_view tag, std::vector<Variable>& read) {
        if (!open(tag)) {
            return false;
        }
        while (!at_close()) {
            if (read.size() == resource::kMaxVariables) {
                return fail("a list holds more numbers than a certificate may");
            }
            const std::optional<std::uint32_t> value = bounded<std::uint32_t>();
            if (!value) {
                return false;
            }
            read.push_back(Variable{*value});
        }
        return close();
    }

    // An enumerator by its one spelling (certificate_names.hpp).
    template <typename Enum, std::size_t Size>
    std::optional<Enum> enumerator(const std::array<std::string_view, Size>& names, std::string_view what) {
        const std::optional<std::string_view> name = symbol();
        if (!name) {
            return std::nullopt;
        }
        const std::optional<Enum> found = named<Enum>(names, *name);
        if (!found) {
            fail(std::string(what) + " was expected");
        }
        return found;
    }

    // Fields (certificate_read.cpp).
    std::optional<std::uint32_t> count();
    std::optional<bool> flag();
    bool types(std::string_view tag, std::vector<kernel::Type>& read);
    bool terms(std::string_view tag, std::vector<kernel::Term>& read);
    bool propositions(std::string_view tag, std::vector<kernel::Proposition>& read);
    std::optional<resource::Binding> binding();
    std::optional<resource::FunctionCertificate> function();
    std::optional<resource::Callee> callee();

    // States and summaries (certificate_read_state.cpp).
    std::optional<resource::Footprint> place();
    std::optional<resource::Chunk> chunk();
    std::optional<resource::ReleaseToken> token();
    std::optional<resource::Provenance> provenance();
    std::optional<resource::RegionExtent> extent();
    bool linear(std::vector<resource::Chunk>& chunks, std::vector<resource::ReleaseToken>& tokens,
                std::vector<resource::RegionExtent>& extents);
    std::optional<resource::Guarded> guarded();
    std::optional<resource::Ownership> ownership();
    std::optional<resource::Stored> stored();
    std::optional<resource::ResourceState> state();
    std::optional<resource::Outcome> outcome_rest();
    std::optional<resource::Summary> summary();

    // Operations and proofs (certificate_read_program.cpp).
    std::optional<resource::Operation> operation();
    [[gnu::noinline]] std::optional<resource::Operation> memory_operation(std::string_view tag);
    [[gnu::noinline]] std::optional<resource::Operation> pointer_operation(std::string_view tag);
    [[gnu::noinline]] std::optional<resource::Operation> control_operation(std::string_view tag);
    [[gnu::noinline]] std::optional<resource::Operation> stored_operation(std::string_view tag);
    std::optional<resource::Node> node();
    bool discharges(std::vector<resource::Discharge>& read);
    std::optional<resource::NodeProof> node_proof();
    std::optional<resource::Instantiation> instantiation_rest();
    std::optional<resource::GhostStep> step();
    std::optional<resource::GhostStep> stored_step(std::string_view tag, std::uint32_t stored);
    std::optional<resource::EdgeProof> edge_proof();
};

} // namespace cppl::artifact::detail
