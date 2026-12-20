#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "evidence_names.hpp"
#include "evidence_reader.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>

namespace cppl::artifact {

namespace detail {

namespace {

constexpr kernel::WideUnsigned kWideMagnitude = kernel::WideUnsigned{1} << 127U;
// A 128-bit magnitude has at most 39 digits; one more is refused unread.
constexpr std::size_t kMaxDigits = 40;

bool is_lower(char character) {
    return character >= 'a' && character <= 'z';
}

bool is_digit(char character) {
    return character >= '0' && character <= '9';
}

} // namespace

std::optional<EvidenceDocument> Reader::document() {
    if (!input_.starts_with("(") || !input_.substr(1).starts_with(kEvidenceMagic)) {
        fail("not a C++L proof evidence document");
        return std::nullopt;
    }
    if (!open(kEvidenceMagic)) {
        return std::nullopt;
    }
    const std::optional<std::uint32_t> version = bounded<std::uint32_t>();
    if (!version) {
        return std::nullopt;
    }
    if (*version != kEvidenceVersion && *version != kTypedEvidenceVersion) {
        fail("evidence format version " + std::to_string(*version) + " is not version " +
             std::to_string(kEvidenceVersion) + ", the one this reader reads");
        return std::nullopt;
    }

    EvidenceDocument read;
    std::optional<std::string> kernel_version = tagged_text("kernel");
    std::optional<std::string> core_version = kernel_version ? tagged_text("core") : std::nullopt;
    if (!core_version) {
        return std::nullopt;
    }
    read.kernel = std::move(*kernel_version);
    read.core = std::move(*core_version);

    if (!open("definitions")) {
        return std::nullopt;
    }
    while (!at_close()) {
        if (read.definitions.size() == kMaxEvidenceDefinitions) {
            fail("more definitions than a document may hold");
            return std::nullopt;
        }
        std::optional<kernel::Definition> admitted = definition();
        if (!admitted) {
            return std::nullopt;
        }
        read.definitions.push_back(std::move(*admitted));
    }
    if (!close() || !open("obligations")) {
        return std::nullopt;
    }
    while (!at_close()) {
        if (read.obligations.size() == kMaxEvidenceObligations) {
            fail("more obligations than a document may hold");
            return std::nullopt;
        }
        std::optional<EvidenceObligation> recorded = obligation();
        if (!recorded) {
            return std::nullopt;
        }
        read.obligations.push_back(std::move(*recorded));
    }
    if (*version == kTypedEvidenceVersion &&
        std::ranges::none_of(read.obligations, [](const auto& entry) { return !entry.schema.empty(); })) {
        fail("evidence format version 2 is not version 1 required for documents without typed Laws");
        return std::nullopt;
    }
    if (!close() || !close()) {
        return std::nullopt;
    }
    skip_space();
    if (position_ != input_.size()) {
        fail("bytes follow the end of the document");
        return std::nullopt;
    }
    return read;
}

bool Reader::fail(const std::string& message) {
    if (!error_) {
        error_ = message + " (at byte " + std::to_string(position_) + ")";
    }
    return false;
}

void Reader::skip_space() {
    while (position_ < input_.size() && (input_[position_] == ' ' || input_[position_] == '\n')) {
        ++position_;
    }
}

bool Reader::at_close() {
    skip_space();
    return error_.has_value() || (position_ < input_.size() && input_[position_] == ')');
}

std::optional<std::string_view> Reader::symbol() {
    skip_space();
    const std::size_t start = position_;
    if (error_ || position_ >= input_.size() || !is_lower(input_[position_])) {
        fail("a symbol was expected");
        return std::nullopt;
    }
    while (position_ < input_.size() && (is_lower(input_[position_]) || is_digit(input_[position_]) ||
                                         input_[position_] == '_' || input_[position_] == '-')) {
        ++position_;
    }
    return input_.substr(start, position_ - start);
}

// `(` and the form's tag, counted against the bounds.
std::optional<std::string_view> Reader::open_any() {
    skip_space();
    if (error_ || position_ >= input_.size() || input_[position_] != '(') {
        fail("a form was expected");
        return std::nullopt;
    }
    if (depth_ == kMaxEvidenceDepth) {
        fail("forms nest deeper than a document may");
        return std::nullopt;
    }
    if (forms_ == kMaxEvidenceForms) {
        fail("more forms than a document may hold");
        return std::nullopt;
    }
    ++position_;
    ++depth_;
    deepest_ = std::max(deepest_, depth_);
    ++forms_;
    return symbol();
}

bool Reader::open(std::string_view tag) {
    const std::optional<std::string_view> found = open_any();
    if (!found) {
        return false;
    }
    if (*found != tag) {
        return fail("form '" + std::string(tag) + "' was expected, not '" + std::string(*found) + "'");
    }
    return true;
}

bool Reader::close() {
    skip_space();
    if (error_ || position_ >= input_.size() || input_[position_] != ')') {
        return fail("the end of a form was expected");
    }
    ++position_;
    --depth_;
    return true;
}

std::optional<kernel::WideUnsigned> Reader::digits() {
    const std::size_t start = position_;
    kernel::WideUnsigned magnitude = 0;
    while (position_ < input_.size() && is_digit(input_[position_])) {
        if (position_ - start == kMaxDigits) {
            fail("a number has more digits than any value it could stand for");
            return std::nullopt;
        }
        const auto digit = static_cast<kernel::WideUnsigned>(input_[position_] - '0');
        if (magnitude > (kWideMagnitude - digit) / 10) {
            fail("a number is outside the range of a 128-bit integer");
            return std::nullopt;
        }
        magnitude = (magnitude * 10) + digit;
        ++position_;
    }
    if (position_ == start) {
        fail("a number was expected");
        return std::nullopt;
    }
    return magnitude;
}

std::optional<kernel::Wide> Reader::integer() {
    skip_space();
    if (error_) {
        return std::nullopt;
    }
    const bool negative = position_ < input_.size() && input_[position_] == '-';
    if (negative) {
        ++position_;
    }
    const std::optional<kernel::WideUnsigned> magnitude = digits();
    if (!magnitude) {
        return std::nullopt;
    }
    if (position_ < input_.size() && input_[position_] == ':') {
        fail("a string was found where a number belongs");
        return std::nullopt;
    }
    if (negative) {
        return static_cast<kernel::Wide>(~*magnitude + 1);
    }
    if (*magnitude == kWideMagnitude) {
        fail("a number is outside the range of a 128-bit integer");
        return std::nullopt;
    }
    return static_cast<kernel::Wide>(*magnitude);
}

std::optional<std::string> Reader::text() {
    skip_space();
    if (error_) {
        return std::nullopt;
    }
    const std::optional<kernel::WideUnsigned> length = digits();
    if (!length) {
        return std::nullopt;
    }
    if (position_ >= input_.size() || input_[position_] != ':') {
        fail("a string was expected");
        return std::nullopt;
    }
    ++position_;
    if (*length > kMaxEvidenceText || *length > input_.size() - position_) {
        fail("a string is longer than a document allows or than what remains of it");
        return std::nullopt;
    }
    const auto size = static_cast<std::size_t>(*length);
    std::string value(input_.substr(position_, size));
    position_ += size;
    return value;
}

std::optional<std::string> Reader::tagged_text(std::string_view tag) {
    if (!open(tag)) {
        return std::nullopt;
    }
    std::optional<std::string> value = text();
    if (!value || !close()) {
        return std::nullopt;
    }
    return value;
}

std::optional<bool> Reader::side() {
    const std::optional<std::string_view> name = symbol();
    if (!name) {
        return std::nullopt;
    }
    if (*name != "left" && *name != "right") {
        fail("'left' or 'right' was expected");
        return std::nullopt;
    }
    return *name == "right";
}

std::optional<kernel::IntType> Reader::integer_type() {
    const std::optional<std::uint16_t> width = bounded<std::uint16_t>();
    const std::optional<std::string_view> sign = width ? symbol() : std::nullopt;
    if (!sign) {
        return std::nullopt;
    }
    if (*sign == signedness_name(kernel::Signedness::Signed)) {
        return kernel::IntType{*width, kernel::Signedness::Signed};
    }
    if (*sign == signedness_name(kernel::Signedness::Unsigned)) {
        return kernel::IntType{*width, kernel::Signedness::Unsigned};
    }
    fail("a signedness was expected");
    return std::nullopt;
}

std::optional<kernel::Definition> Reader::definition() {
    if (!open("define")) {
        return std::nullopt;
    }
    kernel::Definition admitted;
    const std::optional<std::uint32_t> id = bounded<std::uint32_t>();
    std::optional<std::string> name = id ? text() : std::nullopt;
    if (!name || !open("params") || !rest(admitted.parameters, [this] { return type(); })) {
        return std::nullopt;
    }
    std::optional<kernel::Type> result = type();
    std::optional<kernel::Term> body = result ? term() : std::nullopt;
    if (!body || !close()) {
        return std::nullopt;
    }
    admitted.id = kernel::DefId{*id};
    admitted.name = std::move(*name);
    admitted.result = std::move(*result);
    admitted.body = std::move(*body);
    return admitted;
}

std::optional<EvidencePremise> Reader::premise(std::size_t implications) {
    if (!open("premise")) {
        return std::nullopt;
    }
    std::optional<std::string> name = text();
    // A premise is a trusted law, and the report of a claim resting on it
    // names it (TRUST.md TCB-RECHECK-003): one with no name would be a premise
    // the verdict cannot say it rests on.
    if (name && name->empty()) {
        fail("a premise has no name");
        return std::nullopt;
    }
    deepest_ = depth_;
    std::optional<kernel::Proposition> stated = name ? proposition() : std::nullopt;
    if (!stated)
        return std::nullopt;
    if (deepest_ - depth_ > kMaxEvidenceDepth - implications) {
        fail("a premise under its implications exceeds the replay depth");
        return std::nullopt;
    }
    if (!close()) {
        return std::nullopt;
    }
    return EvidencePremise{std::move(*name), std::move(*stated)};
}

std::optional<EvidenceObligation> Reader::obligation() {
    const auto tag = open_any();
    if (!tag || (*tag != "obligation" && *tag != "typed_law")) {
        fail("expected an obligation");
        return std::nullopt;
    }
    EvidenceObligation recorded;
    if (*tag == "typed_law") {
        auto schema = text();
        if (!schema || schema->empty())
            return std::nullopt;
        recorded.schema = std::move(*schema);
    }
    std::optional<std::string> id = text();
    std::optional<std::string> origin = id ? text() : std::nullopt;
    std::optional<std::string> subject = origin ? text() : std::nullopt;
    if (!subject || !open("at")) {
        return std::nullopt;
    }
    std::optional<std::string> file = text();
    const std::optional<std::uint32_t> line = file ? bounded<std::uint32_t>() : std::nullopt;
    const std::optional<std::uint32_t> column = line ? bounded<std::uint32_t>() : std::nullopt;
    if (!column || !close()) {
        return std::nullopt;
    }
    std::optional<std::string> strategy = text();
    deepest_ = depth_;
    std::optional<kernel::Proposition> goal = strategy ? proposition() : std::nullopt;
    if (!goal)
        return std::nullopt;
    // The checked statement is p1 -> ... -> pn -> goal. The wire
    // nests none of these n implications. Charge the goal for all n
    // and each premise for its own position before folding the list.
    const std::size_t remaining = kMaxEvidenceDepth - (deepest_ - depth_);
    if (!open("premises"))
        return std::nullopt;
    while (!at_close()) {
        if (recorded.premises.size() >= remaining) {
            fail("the goal under its premises exceeds the replay depth");
            return std::nullopt;
        }
        auto item = premise(recorded.premises.size() + 1);
        if (!item)
            return std::nullopt;
        recorded.premises.push_back(std::move(*item));
    }
    if (!close())
        return std::nullopt;
    const std::optional<std::string_view> status = open_any();
    if (!status) {
        return std::nullopt;
    }
    if (*status == "proof") {
        recorded.proof = proof();
        if (!recorded.proof) {
            return std::nullopt;
        }
    } else if (*status != "trusted") {
        fail("'proof' or 'trusted' was expected");
        return std::nullopt;
    }
    if (!close() || !close()) {
        return std::nullopt;
    }
    recorded.id = std::move(*id);
    recorded.origin = std::move(*origin);
    recorded.subject = std::move(*subject);
    recorded.location = EvidenceLocation{std::move(*file), *line, *column};
    recorded.strategy = std::move(*strategy);
    recorded.goal = std::move(*goal);
    return recorded;
}

} // namespace detail

std::expected<EvidenceDocument, std::string> read_evidence(std::string_view text) {
    if (text.size() > kMaxEvidenceBytes) {
        return std::unexpected("the document is larger than " + std::to_string(kMaxEvidenceBytes) + " bytes");
    }
    detail::Reader reader(text);
    std::optional<EvidenceDocument> document = reader.document();
    if (!document) {
        return std::unexpected(reader.error().value_or("the document could not be read"));
    }
    // One spelling per document: anything the writer would not have written
    // byte for byte - another layout, a leading zero, `-0` - is refused, so
    // equal documents are equal bytes and no reading depends on a laxity.
    if (write_evidence(*document) != text) {
        return std::unexpected(std::string("the document is not in the canonical form this format writes"));
    }
    return std::move(*document);
}

} // namespace cppl::artifact
