// SPEC: SCHEMA-100
// The claims that a certificate names, for the writers that record a claim with
// all that its proof needs and issue it again in another unit. The reader uses
// nothing of this: it reads what they write as any other certificate.
#include "cppl/artifact/evidence.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_schema_reader.hpp"

#include <cstddef>
#include <expected>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::artifact {
namespace {
using N = SchemaNode;

// A node names a claim by its slot, the place, and a digest among its parts;
// claims that stand one after the other by the place of the first and a digest
// for each.
bool digest(const N& n) {
    return n.tag.size() == 65 && n.tag.front() == 'd' && !n.slot && n.parts.empty() &&
           n.tag.find_first_not_of("0123456789abcdef", 1) == std::string::npos;
}

void collect(const N& n, std::vector<NamedClaim>& claims) {
    std::size_t place = n.slot;
    for (const auto& part : n.parts)
        if (digest(part))
            claims.push_back({place++, part.tag.substr(1)});
        else
            collect(part, claims);
}
} // namespace

std::expected<SchemaNode, std::string> decode_schema(std::string_view certificate) {
    try {
        return detail::read_schema(certificate);
    } catch (const detail::Invalid& error) {
        return std::unexpected(std::string(error.message));
    }
}

std::vector<NamedClaim> named_claims(const SchemaNode& certificate) {
    std::vector<NamedClaim> claims;
    collect(certificate, claims);
    return claims;
}

bool rename_claims(SchemaNode& certificate, const std::map<std::size_t, NamedClaim>& names) {
    std::optional<std::size_t> first;
    std::size_t index = 0;
    for (auto& part : certificate.parts) {
        if (!digest(part)) {
            if (!rename_claims(part, names))
                return false;
            continue;
        }
        const auto name = names.find(certificate.slot + index);
        if (name == names.end() || (first && name->second.place != *first + index))
            return false;
        if (!first)
            first = name->second.place;
        part.tag = "d" + name->second.identity;
        ++index;
    }
    if (first)
        certificate.slot = *first;
    return true;
}
} // namespace cppl::artifact
