#pragma once

// The record of one resource check, for the reference checker extracted from
// the Rocq model (TRUST.md TCB-RES-005, formal/rocq/ResourceReference.v).
//
// A record states what `artifact::check_certificate` was given and what it
// answered: the logical evidence (its definitions and, for each obligation,
// how many premises it rests on, its goal and its proof), the certificate, and
// the verdict's assurance with the kind of each assumption. Each former of the
// certificate is written under the name of the model's constructor it stands
// for and each kernel object as the refinement snapshot writes it, so the
// model reads a record with no table but that correspondence.
//
// A record is an observation: it authorizes nothing, and no verdict of the
// compile depends on it but the one below.

#include "cppl/artifact/evidence.hpp"
#include "cppl/resource/certificate.hpp"

#include <optional>
#include <string>

namespace cppl::driver::detail {

// The record on one line, or nothing where it exceeds a bound of the writer.
[[nodiscard]] std::optional<std::string> resource_check_record(const resource::Certificate& certificate,
                                                               const artifact::EvidenceDocument& evidence,
                                                               const resource::Verdict& verdict);

// Where the environment's CPPL_CAPTURE_RESOURCE names a file, appends the
// record to it; otherwise does nothing. False only where a record was asked
// for and was not written whole: the caller refuses, so a compile that asked
// for its records never leaves a check unrecorded.
[[nodiscard]] bool capture_resource_check(const resource::Certificate& certificate,
                                          const artifact::EvidenceDocument& evidence, const resource::Verdict& verdict);

} // namespace cppl::driver::detail
