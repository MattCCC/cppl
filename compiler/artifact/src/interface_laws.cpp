#include "interface_laws.hpp"

#include "cppl/artifact/interface.hpp"
#include "cppl/source/digest.hpp"
#include "interface_text.hpp"

#include <algorithm>
#include <cstddef>
#include <expected>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact {
namespace {

// The bytes of evidence one line carries. Escaped, each is at most three, so a
// whole piece is within the bound on a line.
constexpr std::size_t kPieceBytes = std::size_t{16} << 10U;
static_assert((3 * kPieceBytes) + 16 <= kMaxLineBytes);

} // namespace

bool record_law(std::vector<LawRecord>& laws, LawRecord law) {
    std::size_t held = law.evidence.size();
    if (held > kMaxLawEvidenceBytes || laws.size() == kMaxLaws) {
        return false;
    }
    for (const LawRecord& known : laws) {
        held += known.evidence.size();
        if (known.statement == law.statement || held > kMaxLawEvidenceBytes) {
            return false;
        }
    }
    laws.push_back(std::move(law));
    return true;
}

namespace detail {

std::expected<std::string, std::string> laws_text(const Interface& recorded) {
    std::vector<std::pair<std::string, const LawRecord*>> laws;
    laws.reserve(recorded.laws.size());
    std::size_t held = 0;
    for (const LawRecord& law : recorded.laws) {
        if (law.name.empty() || law.evidence.empty()) {
            return std::unexpected(std::string("a law has no name or no evidence"));
        }
        held += law.evidence.size();
        laws.emplace_back(law.statement.to_hex(), &law);
    }
    if (laws.size() > kMaxLaws || held > kMaxLawEvidenceBytes) {
        return std::unexpected(std::string("more laws, or more evidence for them, than an interface may record"));
    }
    std::ranges::sort(laws);

    std::string text;
    std::string_view previous;
    for (const auto& [statement, law] : laws) {
        if (statement == previous) {
            return std::unexpected("the law '" + law->name + "' is recorded twice");
        }
        previous = statement;
        text += "law " + statement + " " + encode(law->name) + "\n";
        const std::string_view evidence = law->evidence;
        for (std::size_t start = 0; start < evidence.size(); start += kPieceBytes) {
            text += "evidence " + encode(evidence.substr(start, kPieceBytes)) + "\n";
        }
    }
    return text;
}

std::expected<void, ParseError> parse_laws(Parser& parser, Interface& recorded) {
    std::string_view previous;
    std::size_t held = 0;
    while (true) {
        auto line = parser.take_if("law", 2);
        if (!line) {
            return std::unexpected(line.error());
        }
        if (!line->has_value()) {
            return {};
        }
        const Line& opening = **line;
        if (recorded.laws.size() == kMaxLaws) {
            return malformed("more than " + std::to_string(kMaxLaws) + " laws are recorded", opening);
        }
        // Ordered by statement, so no law is recorded twice.
        if (!previous.empty() && !(previous < opening.fields[1])) {
            return malformed("laws are not in canonical order, or one is recorded twice", opening);
        }
        previous = opening.fields[1];
        const auto statement = digest_field(opening, 1);
        if (!statement) {
            return std::unexpected(statement.error());
        }
        auto name = text_field(opening, 2);
        if (!name) {
            return std::unexpected(name.error());
        }
        LawRecord law{*statement, std::move(*name), {}};
        bool ended = false;
        while (true) {
            const auto piece = parser.take_if("evidence", 1);
            if (!piece) {
                return std::unexpected(piece.error());
            }
            if (!piece->has_value()) {
                break;
            }
            const Line& piece_line = **piece;
            const auto text = text_field(piece_line, 1);
            if (!text) {
                return std::unexpected(text.error());
            }
            if (ended || text->size() > kPieceBytes) {
                return malformed("a law's evidence is not split as an interface splits it", piece_line);
            }
            ended = text->size() < kPieceBytes;
            held += text->size();
            if (held > kMaxLawEvidenceBytes) {
                return malformed("the laws' evidence is larger than the " + std::to_string(kMaxLawEvidenceBytes) +
                                     " bytes an interface may record",
                                 piece_line);
            }
            law.evidence += *text;
        }
        if (law.evidence.empty()) {
            return malformed("a law is recorded with no evidence", opening);
        }
        recorded.laws.push_back(std::move(law));
    }
}

} // namespace detail

} // namespace cppl::artifact
