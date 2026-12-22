#include "certificate_reader.hpp"
#include "cppl/artifact/certificate.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"

#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact {

namespace detail {

std::optional<resource::Certificate> CertificateReader::resource_certificate() {
    if (!input_.starts_with("(") || !input_.substr(1).starts_with(kCertificateMagic)) {
        fail("not a C++L resource certificate");
        return std::nullopt;
    }
    if (!open(kCertificateMagic)) {
        return std::nullopt;
    }
    const std::optional<std::uint32_t> version = bounded<std::uint32_t>();
    if (!version) {
        return std::nullopt;
    }
    if (*version != kCertificateVersion) {
        fail("certificate format version " + std::to_string(*version) + " is not version " +
             std::to_string(kCertificateVersion) + ", the one this reader reads");
        return std::nullopt;
    }

    resource::Certificate read;
    std::optional<resource::Binding> bound = binding();
    if (!bound || !open("imports") || !rest(read.imports, [this] { return summary(); }) || !open("functions") ||
        !rest(read.functions, [this] { return function(); }) || !close()) {
        return std::nullopt;
    }
    read.binding = std::move(*bound);
    skip_space();
    if (position_ != input_.size()) {
        fail("bytes follow the end of the certificate");
        return std::nullopt;
    }
    return read;
}

std::optional<std::uint32_t> CertificateReader::count() {
    return bounded<std::uint32_t>();
}

std::optional<bool> CertificateReader::flag() {
    const std::optional<std::string_view> name = symbol();
    if (!name) {
        return std::nullopt;
    }
    if (*name != "yes" && *name != "no") {
        fail("'yes' or 'no' was expected");
        return std::nullopt;
    }
    return *name == "yes";
}

bool CertificateReader::types(std::string_view tag, std::vector<kernel::Type>& read) {
    return open(tag) && rest(read, [this] { return type(); });
}

bool CertificateReader::terms(std::string_view tag, std::vector<kernel::Term>& read) {
    return open(tag) && rest(read, [this] { return term(); });
}

bool CertificateReader::propositions(std::string_view tag, std::vector<kernel::Proposition>& read) {
    return open(tag) && rest(read, [this] { return proposition(); });
}

std::optional<resource::Binding> CertificateReader::binding() {
    if (!open("binding")) {
        return std::nullopt;
    }
    std::optional<std::string> calculus = text();
    std::optional<std::string> kernel = calculus ? text() : std::nullopt;
    std::optional<std::string> core = kernel ? text() : std::nullopt;
    std::optional<std::string> configuration = core ? text() : std::nullopt;
    std::optional<std::string> evidence = configuration ? text() : std::nullopt;
    if (!evidence) {
        return std::nullopt;
    }
    return ended(resource::Binding{std::move(*calculus), std::move(*kernel), std::move(*core),
                                   std::move(*configuration), std::move(*evidence)});
}

std::optional<resource::Callee> CertificateReader::callee() {
    if (!open("callee")) {
        return std::nullopt;
    }
    std::optional<std::string> symbol = text();
    std::optional<std::string> implementation = symbol ? text() : std::nullopt;
    if (!implementation) {
        return std::nullopt;
    }
    return ended(resource::Callee{std::move(*symbol), std::move(*implementation)});
}

std::optional<resource::FunctionCertificate> CertificateReader::function() {
    if (!open("function")) {
        return std::nullopt;
    }
    resource::FunctionCertificate read;
    resource::Function& program = read.program;
    std::optional<resource::Summary> contract = summary();
    if (!contract || !types("logical", program.logical)) {
        return std::nullopt;
    }
    program.contract = std::move(*contract);
    const std::optional<std::uint32_t> pointers = count();
    const std::optional<std::uint32_t> regions = pointers ? count() : std::nullopt;
    const std::optional<std::uint32_t> versions = regions ? count() : std::nullopt;
    if (!versions || !open("callees") || !rest(program.callees, [this] { return callee(); })) {
        return std::nullopt;
    }
    // The contents a variable names, where any is (MEM-062): an empty list
    // is not the canonical spelling, and the round trip refuses it.
    std::optional<std::string_view> next = open_any();
    if (next == "contents") {
        const auto named = [this]() -> std::optional<resource::Contents> {
            if (!open("named")) {
                return std::nullopt;
            }
            const std::optional<std::uint32_t> version = count();
            const std::optional<std::uint32_t> value = version ? count() : std::nullopt;
            if (!value) {
                return std::nullopt;
            }
            return ended(resource::Contents{resource::Version{*version}, resource::LogicalVar{*value}});
        };
        if (!rest(program.contents, named)) {
            return std::nullopt;
        }
        next = open_any();
    }
    if (next != "nodes") {
        if (next) {
            fail("form 'nodes' was expected, not '" + std::string(*next) + "'");
        }
        return std::nullopt;
    }
    if (!rest(program.nodes, [this] { return node(); }) || !open("proofs") ||
        !rest(read.nodes, [this] { return node_proof(); }) || !open("edges") ||
        !rest(read.edges, [this] { return edge_proof(); })) {
        return std::nullopt;
    }
    program.pointers = *pointers;
    program.regions = *regions;
    program.versions = *versions;
    return ended(std::move(read));
}

} // namespace detail

std::expected<resource::Certificate, std::string> read_certificate(std::string_view text) {
    if (text.size() > kMaxCertificateBytes) {
        return std::unexpected("the certificate is larger than " + std::to_string(kMaxCertificateBytes) + " bytes");
    }
    detail::CertificateReader reader(text);
    std::optional<resource::Certificate> certificate = reader.resource_certificate();
    if (!certificate) {
        return std::unexpected(reader.error().value_or("the certificate could not be read"));
    }
    // One spelling per certificate, as for evidence: anything the writer would
    // not have written byte for byte is refused.
    if (write_certificate(*certificate) != text) {
        return std::unexpected(std::string("the certificate is not in the canonical form this format writes"));
    }
    return std::move(*certificate);
}

} // namespace cppl::artifact
