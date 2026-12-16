// cppl-recheck: checks the proof evidence one compilation wrote
// (`cppl --cppl-emit-evidence=`) again, with the kernel alone.
//
// It links the kernel and the evidence format, and nothing of the compiler's
// front end, elaboration, obligations or automation. The file is untrusted:
// the reader refuses anything malformed, of another format version, or beyond
// its bounds, and every proof it reads is put to kernel::check, whose answer is
// the only one reported (TRUST.md "Independent rechecking").
//
// With `--resource <certificate>` it also puts a resource certificate of the
// memory safety profile, bound to that evidence, to the independent resource
// checker, which links the kernel and nothing else (TRUST.md 15.1, RFC 0031
// MSP-048). The checker decides the certificate against the evidence as the
// kernel found it, and against the reviewed library models for the
// configuration the certificate names (resource/models).

#include "cppl/artifact/certificate.hpp"
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/version.hpp"

#include <cstddef>
#include <cstdio>
#include <expected>
#include <fstream>
#include <ios>
#include <iostream>
#include <string>
#include <string_view>

namespace {

constexpr int kRejected = 1;
constexpr int kUsage = 2;

constexpr std::string_view kHelp =
    R"(usage: cppl-recheck <evidence file> [--resource <certificate file>]

Checks again, with the kernel alone, every proof a compilation wrote with
'cppl --cppl-emit-evidence=<file>'.

Options:
  --resource <file>    Also check a resource certificate bound to that evidence,
                       with the independent resource checker.
  -h, --help           Print this help.
  -v, --version        Print the version, with the kernel's.

Exits 0 only when every proof is accepted and no certificate is rejected, 1 when
one is rejected, and 2 when the command line or the file cannot be read.
)";

// A string from the document, safe to print: a byte outside printable ASCII
// is shown as `\xHH`, so the document cannot write control sequences to a
// terminal.
std::string shown(std::string_view text) {
    constexpr std::string_view kHex = "0123456789abcdef";
    std::string out;
    out.reserve(text.size());
    for (const char character : text) {
        const auto byte = static_cast<unsigned char>(character);
        if (byte >= 0x20U && byte < 0x7fU && byte != '\\') {
            out += character;
        } else {
            out += "\\x";
            out += kHex[byte >> 4U];
            out += kHex[byte & 0xfU];
        }
    }
    return out;
}

// At most one byte more than a file may hold, so a larger file is refused
// without being read whole.
std::expected<std::string, std::string> read_bounded(const char* path, std::size_t limit) {
    std::ifstream stream(path, std::ios::binary);
    if (!stream) {
        return std::unexpected(std::string("cannot open the file"));
    }
    std::string text;
    constexpr std::size_t kChunk = std::size_t{1} << 16U;
    std::string buffer(kChunk, '\0');
    while (text.size() <= limit) {
        stream.read(buffer.data(), static_cast<std::streamsize>(kChunk));
        const std::streamsize got = stream.gcount();
        if (got <= 0) {
            break;
        }
        text.append(buffer, 0, static_cast<std::size_t>(got));
    }
    if (stream.bad()) {
        return std::unexpected(std::string("cannot read the file"));
    }
    return text;
}

std::string_view assurance_name(cppl::resource::Assurance assurance) {
    switch (assurance) {
        case cppl::resource::Assurance::Checked:
            return "CHECKED";
        case cppl::resource::Assurance::Conditional:
            return "CONDITIONAL";
        case cppl::resource::Assurance::Rejected:
            break;
    }
    return "REJECTED";
}

std::string_view assumption_name(cppl::resource::Assumption::Kind kind) {
    switch (kind) {
        case cppl::resource::Assumption::Kind::ImportedSummary:
            return "imported summary";
        case cppl::resource::Assumption::Kind::AssertedSummary:
            return "asserted summary";
        case cppl::resource::Assumption::Kind::TrustedBoundary:
            return "trusted boundary";
        case cppl::resource::Assumption::Kind::RelativeEvidence:
            break;
    }
    return "trusted premise";
}

// Puts the certificate at `path` to the resource checker against the evidence
// `text` holds, as the kernel found it, and the reviewed library models its
// binding names. Reports the verdict and every assumption it rests on; true
// unless it is rejected.
bool check_resources(const char* path, std::string_view text, const cppl::artifact::EvidenceDocument& document,
                     const cppl::artifact::Recheck& rechecked) {
    const std::expected<std::string, std::string> bytes = read_bounded(path, cppl::artifact::kMaxCertificateBytes);
    if (!bytes) {
        std::cerr << "cppl-recheck: rejected: '" << shown(path) << "': " << bytes.error() << "\n";
        return false;
    }
    const auto certificate = cppl::artifact::read_certificate(*bytes);
    if (!certificate) {
        std::cerr << "cppl-recheck: rejected: '" << shown(path)
                  << "' is not a resource certificate this rechecker reads: " << shown(certificate.error()) << "\n";
        return false;
    }
    const cppl::resource::Verdict verdict = cppl::artifact::check_certificate(*certificate, text, document, rechecked);
    for (const cppl::resource::Assumption& assumption : verdict.assumptions) {
        std::cout << "ASSUMES " << assumption_name(assumption.kind) << " '" << shown(assumption.name)
                  << "' in function '" << shown(assumption.function) << "'\n";
    }
    std::string line = "cppl-recheck: resource certificate '" + shown(path) + "' " +
                       std::string(assurance_name(verdict.assurance)) + " of " +
                       std::to_string(certificate->functions.size()) + " functions, by " +
                       std::string(cppl::resource::kResourceCalculusVersion);
    if (verdict.assurance == cppl::resource::Assurance::Rejected) {
        line += ": " + shown(verdict.refusal);
    }
    std::cout << line << "\n";
    return verdict.assurance != cppl::resource::Assurance::Rejected;
}

} // namespace

int main(int argc, char** argv) {
    for (int index = 1; index < argc; ++index) {
        const std::string_view argument = argv[index];
        if (argument == "-h" || argument == "--help") {
            std::cout << kHelp;
            return 0;
        }
        if (argument == "-v" || argument == "--version") {
            std::cout << "cppl-recheck " CPPL_VERSION " (" << cppl::kernel::kKernelVersion << ", "
                      << cppl::resource::kResourceCalculusVersion << ")\n";
            return 0;
        }
    }
    const bool resource = argc == 4 && std::string_view(argv[2]) == "--resource";
    if ((argc != 2 && !resource) || std::string_view(argv[1]).empty() || std::string_view(argv[1]).starts_with("-") ||
        (resource && (std::string_view(argv[3]).empty() || std::string_view(argv[3]).starts_with("-")))) {
        std::cerr << kHelp;
        return kUsage;
    }
    const char* path = argv[1];

    const std::expected<std::string, std::string> text = read_bounded(path, cppl::artifact::kMaxEvidenceBytes);
    if (!text) {
        std::cerr << "cppl-recheck: error: '" << shown(path) << "': " << text.error() << "\n";
        return kUsage;
    }
    const auto document = cppl::artifact::read_evidence(*text);
    if (!document) {
        std::cerr << "cppl-recheck: rejected: '" << shown(path)
                  << "' is not proof evidence this rechecker reads: " << shown(document.error()) << "\n";
        return kRejected;
    }

    const cppl::artifact::Recheck result = cppl::artifact::recheck(*document);
    if (result.refused) {
        std::cerr << "cppl-recheck: rejected: " << shown(*result.refused) << "\n";
        return kRejected;
    }

    // A proof resting on trusted premises is proven relative to them, never
    // plainly: it is reported, and counted, apart from one resting on nothing,
    // as the compiler's trust report does.
    std::size_t proven = 0;
    std::size_t relative = 0;
    std::size_t trusted = 0;
    std::size_t rejected = 0;
    for (std::size_t index = 0; index < result.obligations.size(); ++index) {
        const cppl::artifact::EvidenceObligation& obligation = document->obligations[index];
        const cppl::artifact::RecheckedObligation& checked = result.obligations[index];
        std::string line;
        switch (checked.status) {
            case cppl::artifact::RecheckStatus::Proven:
                ++proven;
                line = "PROVEN";
                break;
            case cppl::artifact::RecheckStatus::ProvenRelative:
                ++relative;
                line = "RELATIVE";
                break;
            case cppl::artifact::RecheckStatus::Trusted:
                ++trusted;
                line = "TRUSTED";
                break;
            case cppl::artifact::RecheckStatus::Rejected:
                ++rejected;
                line = "REJECTED";
                break;
        }
        line += " obligation " + shown(obligation.id) + ": " + shown(obligation.origin) + " '" +
                shown(obligation.subject) + "' at " + shown(obligation.location.file) + ":" +
                std::to_string(obligation.location.line) + ":" + std::to_string(obligation.location.column);
        if (checked.status == cppl::artifact::RecheckStatus::ProvenRelative) {
            line += ", proven relative to trusted";
            for (std::size_t premise = 0; premise < obligation.premises.size(); ++premise) {
                line += (premise == 0 ? " '" : ", '") + shown(obligation.premises[premise].name) + "'";
            }
        }
        if (checked.status == cppl::artifact::RecheckStatus::Rejected) {
            line += ": " + shown(checked.detail);
        }
        std::cout << line << "\n";
    }
    std::cout << "cppl-recheck: " << proven << " proven assumption-free, " << relative
              << " proven relative to trusted premises, " << trusted << " trusted, " << rejected << " rejected of "
              << result.obligations.size() << " obligations, by " << cppl::kernel::kKernelVersion << " ("
              << cppl::kernel::kFormalCoreVersion << ")\n";
    const bool resources_passed = !resource || check_resources(argv[3], *text, *document, result);
    return result.passed() && resources_passed ? 0 : kRejected;
}
