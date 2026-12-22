// SPEC: SCHEMA-007, SCHEMA-067. Canonical and bounded certificate syntax.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_schema_reader.hpp"

#include <charconv>
#include <cstddef>
#include <expected>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::artifact {
namespace {
using N = SchemaNode;
using detail::Invalid;
using detail::kDepth;
using detail::kNodes;
using detail::kSlots;

// The declaration and the eliminator include one header or scrutinee
// and one entry for each constructor. Telescope limits stay unchanged.
// RFC 0068, COLLTERM-001. A sequence term holds its element type and up
// to kSlots segments.
std::size_t width(std::string_view tag) {
    if (tag == "sequence_of")
        return kSlots + 1;
    return tag == "data" || tag == "match" ? 129 : kSlots;
}

void require(bool ok, const char* message = "invalid typed Law certificate") {
    if (!ok)
        throw Invalid{message};
}

void emit(std::string& out, const N& node, std::size_t depth) {
    require(depth <= kDepth && node.tag.size() <= 65 && node.parts.size() <= width(node.tag));
    out += " (" + node.tag + " " + std::to_string(node.slot);
    for (const auto& child : node.parts)
        emit(out, child, depth + 1);
    require(out.size() < kMaxEvidenceText);
    out.push_back(')');
}

struct Cursor {
    std::string_view text;
    std::size_t remaining{kNodes};

    N read(std::size_t depth) {
        require(depth <= kDepth && remaining && text.starts_with(" ("), "malformed or excessive typed Law");
        --remaining;
        text.remove_prefix(2);
        const auto end = text.find(' ');
        require(end && end <= 65);
        N node{std::string(text.substr(0, end))};
        require(node.tag != "result_call", "internal application in typed Law");
        text.remove_prefix(end + 1);
        const auto [last, error] = std::from_chars(text.data(), text.data() + text.size(), node.slot);
        require(error == std::errc{});
        text.remove_prefix(static_cast<std::size_t>(last - text.data()));
        while (text.starts_with(" (")) {
            require(node.parts.size() < width(node.tag));
            node.parts.push_back(read(depth + 1));
        }
        require(text.starts_with(')'));
        text.remove_prefix(1);
        return node;
    }
};

} // namespace

bool detail::identifier(const N& n) {
    if (!n.tag.starts_with("name_") || n.tag.size() <= 5 || n.slot || !n.parts.empty())
        return false;
    for (std::size_t i = 5; i < n.tag.size(); ++i) {
        const auto c = n.tag[i];
        const bool letter = ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z');
        const bool continuation = i > 5 && (('0' <= c && c <= '9') || c == '_');
        if (!letter && !continuation)
            return false;
    }
    return true;
}

std::expected<SchemaClaim, std::string> reduce_schema(std::string_view certificate,
                                                      const std::vector<SchemaClaim>& prefix) {
    return reduce_schema(certificate, prefix, nullptr);
}

std::string schema_id(std::string_view certificate, const std::string& digest) {
    const bool scalar = certificate.starts_with("schema1 (scalar ") || certificate.starts_with("schema1 (numeric ");
    return (scalar ? "typed:scalar:" : "typed:") + digest;
}

std::string encode_schema(const SchemaNode& statement) {
    std::string out = "schema1";
    try {
        emit(out, statement, 0);
    } catch (const Invalid&) {
        return {};
    }
    return out;
}

SchemaNode detail::read_schema(std::string_view certificate) {
    require(certificate.size() <= kMaxEvidenceText && certificate.starts_with("schema1 "), "typed Law version or size");
    Cursor cursor{certificate.substr(7)};
    auto law = cursor.read(0);
    require(cursor.text.empty() && encode_schema(law) == certificate);
    return law;
}

bool scalar_theorem(std::string_view certificate) {
    try {
        const auto law = detail::read_schema(certificate);
        return law.tag == "scalar" && !law.slot && law.parts.size() == 2 && law.parts[1].tag == "theorem";
    } catch (const Invalid&) {
        return false;
    }
}

std::expected<void, std::string> validate_reductions(const EvidenceDocument& document) {
    std::vector<SchemaClaim> schemas;
    std::size_t remaining = std::size_t{16} * 1024 * 1024;
    for (const auto& entry : document.obligations) {
        if (entry.schema.empty()) {
            if (entry.id.starts_with("typed:"))
                return std::unexpected("missing typed Law certificate");
            continue;
        }
        if (entry.schema.size() > remaining)
            return std::unexpected("typed Law reduction limit");
        remaining -= entry.schema.size();
        auto claim = reduce_schema(entry.schema, schemas);
        if (!claim)
            return std::unexpected(claim.error());
        if (claim->statement.tag == "scalar" || entry.schema.starts_with("schema1 (numeric ")) {
            if (!entry.proof || !entry.premises.empty() || entry.origin != "law proposition" || entry.subject.empty() ||
                (claim->statement.tag == "scalar" && claim->statement.parts[0].tag != "name_" + entry.subject) ||
                entry.id != schema_id(entry.schema, claim->identity) || claim->goal != entry.goal)
                return std::unexpected("scalar Law goal, proof or identity mismatch");
        } else if (!entry.proof || !entry.premises.empty() || entry.origin != "law proposition" ||
                   entry.subject.empty() || entry.id != "typed:" + claim->identity || claim->goal != entry.goal ||
                   !uniform_schema_proof(claim->goal, *entry.proof))
            return std::unexpected("typed Law goal, proof or identity mismatch");
        schemas.push_back(std::move(*claim));
    }
    try {
        detail::complete_group(schemas, nullptr);
    } catch (const Invalid& error) {
        return std::unexpected(error.message);
    }
    return {};
}
namespace {
bool structural(const kernel::ProofTerm& proof, std::size_t depth) {
    if (depth > 128)
        return false;
    const auto& node = proof.node;
    if (std::holds_alternative<kernel::Hypothesis>(node))
        return true;
    if (const auto* intro = std::get_if<kernel::ImplicationIntroduction>(&node))
        return structural(*intro->body, depth + 1);
    if (const auto* elim = std::get_if<kernel::ImplicationElimination>(&node))
        return structural(*elim->evidence, depth + 1) && structural(*elim->premise, depth + 1);
    if (const auto* intro = std::get_if<kernel::ConjunctionIntroduction>(&node))
        return structural(*intro->left, depth + 1) && structural(*intro->right, depth + 1);
    if (const auto* elim = std::get_if<kernel::ConjunctionElimination>(&node))
        return structural(*elim->evidence, depth + 1);
    if (const auto* intro = std::get_if<kernel::DisjunctionIntroduction>(&node))
        return structural(*intro->evidence, depth + 1);
    if (const auto* cases = std::get_if<kernel::DisjunctionElimination>(&node))
        return structural(*cases->evidence, depth + 1) && structural(*cases->left_case, depth + 1) &&
               structural(*cases->right_case, depth + 1);
    if (const auto* elim = std::get_if<kernel::FalsityElimination>(&node))
        return structural(*elim->evidence, depth + 1);
    return false;
}
} // namespace

bool uniform_schema_proof(const kernel::Proposition& goal, const kernel::ProofTerm& proof) {
    auto* p = &proof;
    auto* g = &goal;
    while (const auto* q = std::get_if<kernel::Forall>(&g->node)) {
        const auto* intro = std::get_if<kernel::ForallIntroduction>(&p->node);
        if (!intro)
            return false;
        g = &*q->body;
        p = &*intro->body;
    }
    return structural(*p, 0);
}
} // namespace cppl::artifact
