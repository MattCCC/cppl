#pragma once

#include "cppl/artifact/evidence.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::artifact {

// The text of a resource certificate of the memory safety profile (SPEC.md
// MEM-021, RFC 0031 MSP-048): what a producer writes beside a compilation's
// proof evidence, and what `cppl-recheck --resource` reads and puts to the
// independent resource checker (resource/include/cppl/resource/check.hpp).
//
// It is spelled as the evidence is (evidence.hpp): a canonical S-expression
// whose kernel types, terms and propositions are written by the same writer
// and read by the same reader, so they have one spelling in either. Each
// import, function, node, node proof and edge proof starts a line of its own.
// A given certificate has exactly one spelling, and a reader refuses any other.
//
//   certificate  (cppl-resource-certificate 1 binding (imports summary...)
//                 (functions function...))
//   binding      (binding <calculus> <kernel> <core> <configuration> <evidence>)
//   function     (function summary (logical type...) pointers regions versions
//                 (callees (callee <symbol> <implementation>)...)
//                 (nodes node...) (proofs node-proof...) (edges edge-proof...))
//
// To a reader it is untrusted input. Reading establishes only that the bytes
// are a well-formed certificate of this format version within the evidence
// format's bounds; what it claims is established by resource::check alone.
// The calculus it was written for is in its binding, which the checker
// compares with its own (MEM-021); this version numbers the spelling.
inline constexpr std::string_view kCertificateMagic = "cppl-resource-certificate";
inline constexpr std::uint32_t kCertificateVersion = 1;
inline constexpr std::size_t kMaxCertificateBytes = kMaxEvidenceBytes;

[[nodiscard]] std::string write_certificate(const resource::Certificate& certificate);

// The certificate `text` holds, or why it is not one. Refuses anything this
// format version would not have written byte for byte.
[[nodiscard]] std::expected<resource::Certificate, std::string> read_certificate(std::string_view text);

// The lowercase hex SHA-256 of an evidence document's bytes: the identity a
// certificate's binding names (MEM-021).
[[nodiscard]] std::string evidence_digest(std::string_view text);

// What the resource checker is told of the evidence `text` holds, once read as
// `document` and rechecked as `rechecked`: each obligation's goal and what the
// kernel made of it, by position. Proven stays proven; proven relative to
// trusted premises stays relative and names them; a trusted assumption or a
// rejected proof is unproven, so no certificate is discharged by it. Evidence
// the recheck refused names no kernel context, and every certificate bound to
// it is refused. The result points into `rechecked`, which must outlive it.
[[nodiscard]] resource::Evidence certificate_evidence(std::string_view text, const EvidenceDocument& document,
                                                      const Recheck& rechecked);

// The reviewed library models a certificate may rest on (TRUST.md
// TCB-RES-004): for each asserted import whose implementation identity names a
// model of the catalog (`cppl-model:`), the summary resource/models states for
// it under the configuration the certificate's binding names. An identity that
// names no model, or a model of another configuration, gives no entry, and the
// checker refuses an asserted model import with none.
[[nodiscard]] std::vector<resource::Summary> library_catalog(const resource::Certificate& certificate);

// Independently decode and replay the exact logical evidence bytes the
// certificate binds, then run the resource checker with the reviewed catalog.
// A separately supplied document or recheck result cannot authenticate these
// bytes. The two-argument entry point is used by compilation as well as replay.
[[nodiscard]] resource::Verdict check_certificate(const resource::Certificate& certificate, std::string_view text);

// Compatibility for callers that already decoded evidence for reporting.
// The resource judgment still comes from replay of `text` itself.
[[nodiscard]] resource::Verdict check_certificate(const resource::Certificate& certificate, std::string_view text,
                                                  const EvidenceDocument& document, const Recheck& rechecked);

} // namespace cppl::artifact
