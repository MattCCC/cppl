#pragma once

#include <cstdint>
#include <string_view>

namespace cppl::resource {

// The resource calculus and its certificate format are versioned apart from the
// compiler and from the logical kernel (SPEC.md MEM-008, MEM-021; RFC 0031
// MSP-048, MSP-052). A change to what a rule requires or establishes changes
// the calculus version; a change to how a certificate is written changes the
// format version. A certificate names both and is refused by a checker of any
// other (MEM-021): another calculus may give the same certificate another
// meaning.
//
// `formal/rocq/Resource.v` states the calculus this version names, and
// tests/architecture/formal_model.sh requires the two to agree.
inline constexpr std::string_view kResourceCalculusVersion = "cppl-resource-0.3.0";

inline constexpr std::string_view kCertificateMagic = "cppl-resource-certificate";
inline constexpr std::uint32_t kCertificateVersion = 1;

} // namespace cppl::resource
