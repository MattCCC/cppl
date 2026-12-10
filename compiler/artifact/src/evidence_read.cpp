#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "evidence_names.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact {

namespace {

using kernel::Box;

constexpr kernel::WideUnsigned kWideMagnitude = kernel::WideUnsigned{1} << 127U;
// A 128-bit magnitude has at most 39 digits; one more is refused unread.
constexpr std::size_t kMaxDigits = 40;

bool is_lower(char character) {
    return character >= 'a' && character <= 'z';
}

bool is_digit(char character) {
    return character >= '0' && character <= '9';
}

// A recursive-descent reader of the canonical text. Every production starts
// with `(`, and opening one counts against the depth and form bounds, so its
// recursion is no deeper than kMaxEvidenceDepth and its work no more than the
// input's length. The first failure is kept and every production after it
// returns nothing.
class Reader {
  public:
    explicit Reader(std::string_view input) : input_(input) {}

    [[nodiscard]] const std::optional<std::string>& error() const {
        return error_;
    }

    std::optional<EvidenceDocument> document() {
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
        if (*version != kEvidenceVersion) {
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

  private:
    std::string_view input_;
    std::size_t position_ = 0;
    std::size_t depth_ = 0;
    std::size_t forms_ = 0;
    std::optional<std::string> error_;

    bool fail(const std::string& message) {
        if (!error_) {
            error_ = message + " (at byte " + std::to_string(position_) + ")";
        }
        return false;
    }

    void skip_space() {
        while (position_ < input_.size() && (input_[position_] == ' ' || input_[position_] == '\n')) {
            ++position_;
        }
    }

    bool at_close() {
        skip_space();
        return error_.has_value() || (position_ < input_.size() && input_[position_] == ')');
    }

    std::optional<std::string_view> symbol() {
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
    std::optional<std::string_view> open_any() {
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
        ++forms_;
        return symbol();
    }

    bool open(std::string_view tag) {
        const std::optional<std::string_view> found = open_any();
        if (!found) {
            return false;
        }
        if (*found != tag) {
            return fail("form '" + std::string(tag) + "' was expected, not '" + std::string(*found) + "'");
        }
        return true;
    }

    bool close() {
        skip_space();
        if (error_ || position_ >= input_.size() || input_[position_] != ')') {
            return fail("the end of a form was expected");
        }
        ++position_;
        --depth_;
        return true;
    }

    std::optional<kernel::WideUnsigned> digits() {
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

    std::optional<kernel::Wide> integer() {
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

    template <typename Integer> std::optional<Integer> bounded() {
        const std::optional<kernel::Wide> value = integer();
        if (!value) {
            return std::nullopt;
        }
        if (*value < std::numeric_limits<Integer>::min() || *value > std::numeric_limits<Integer>::max()) {
            fail("a number is outside the range of its field");
            return std::nullopt;
        }
        return static_cast<Integer>(*value);
    }

    std::optional<std::string> text() {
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

    std::optional<std::string> tagged_text(std::string_view tag) {
        if (!open(tag)) {
            return std::nullopt;
        }
        std::optional<std::string> value = text();
        if (!value || !close()) {
            return std::nullopt;
        }
        return value;
    }

    std::optional<bool> side() {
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

    std::optional<kernel::IntType> integer_type() {
        const std::optional<std::uint16_t> width = bounded<std::uint16_t>();
        const std::optional<std::string_view> sign = width ? symbol() : std::nullopt;
        if (!sign) {
            return std::nullopt;
        }
        if (*sign == detail::signedness_name(kernel::Signedness::Signed)) {
            return kernel::IntType{*width, kernel::Signedness::Signed};
        }
        if (*sign == detail::signedness_name(kernel::Signedness::Unsigned)) {
            return kernel::IntType{*width, kernel::Signedness::Unsigned};
        }
        fail("a signedness was expected");
        return std::nullopt;
    }

    // Items up to the end of the enclosing form, which is left open.
    template <typename Item, typename Read> bool items(std::vector<Item>& read_items, Read read) {
        while (!at_close()) {
            std::optional<Item> item = read();
            if (!item) {
                return false;
            }
            read_items.push_back(std::move(*item));
        }
        return !error_.has_value();
    }

    // Items up to the end of the enclosing form, and that end.
    template <typename Item, typename Read> bool rest(std::vector<Item>& read_items, Read read) {
        return items(read_items, read) && close();
    }

    std::optional<kernel::Type> type() {
        const std::optional<std::string_view> tag = open_any();
        if (!tag) {
            return std::nullopt;
        }
        if (*tag == "int") {
            const std::optional<kernel::IntType> machine = integer_type();
            if (!machine || !close()) {
                return std::nullopt;
            }
            return kernel::Type{*machine};
        }
        if (*tag == "value") {
            kernel::ValueType value;
            std::optional<std::string> identity = text();
            if (!identity) {
                return std::nullopt;
            }
            value.identity = std::move(*identity);
            if (!rest(value.projections, [this] { return type(); })) {
                return std::nullopt;
            }
            return kernel::Type{std::move(value)};
        }
        if (*tag == "indexed") {
            kernel::IndexedType indexed;
            const std::optional<kernel::Wide> extent = integer();
            if (!extent) {
                return std::nullopt;
            }
            indexed.extent = *extent;
            if (!rest(indexed.element, [this] { return type(); })) {
                return std::nullopt;
            }
            return kernel::Type{std::move(indexed)};
        }
        fail("unknown type former '" + std::string(*tag) + "'");
        return std::nullopt;
    }

    bool arguments(std::vector<kernel::Term>& terms) {
        return rest(terms, [this] { return term(); });
    }

    std::optional<kernel::Term> term() {
        const std::optional<std::string_view> tag = open_any();
        if (!tag) {
            return std::nullopt;
        }
        if (*tag == "var") {
            const std::optional<std::uint32_t> index = bounded<std::uint32_t>();
            if (!index || !close()) {
                return std::nullopt;
            }
            return kernel::Term{kernel::Var{kernel::VarIndex{*index}}};
        }
        if (*tag == "lit") {
            const std::optional<kernel::IntType> machine = integer_type();
            const std::optional<kernel::Wide> value = machine ? integer() : std::nullopt;
            if (!value || !close()) {
                return std::nullopt;
            }
            return kernel::Term{kernel::Literal{*machine, *value}};
        }
        if (*tag == "call") {
            kernel::Call call;
            const std::optional<std::uint32_t> callee = bounded<std::uint32_t>();
            if (!callee) {
                return std::nullopt;
            }
            call.callee = kernel::DefId{*callee};
            if (!arguments(call.arguments)) {
                return std::nullopt;
            }
            return kernel::Term{std::move(call)};
        }
        if (*tag == "prim") {
            const std::optional<std::string_view> name = symbol();
            if (!name) {
                return std::nullopt;
            }
            const std::optional<kernel::PrimOp> op = detail::primitive_named(*name);
            if (!op) {
                fail("unknown primitive '" + std::string(*name) + "'");
                return std::nullopt;
            }
            const std::optional<kernel::IntType> machine = integer_type();
            if (!machine) {
                return std::nullopt;
            }
            kernel::Prim primitive{*op, *machine, {}};
            if (!arguments(primitive.arguments)) {
                return std::nullopt;
            }
            return kernel::Term{std::move(primitive)};
        }
        if (*tag == "proj") {
            std::optional<kernel::Type> domain = type();
            const std::optional<std::uint32_t> index = domain ? bounded<std::uint32_t>() : std::nullopt;
            if (!index) {
                return std::nullopt;
            }
            kernel::Projection projection{std::move(*domain), *index, {}};
            if (!arguments(projection.arguments)) {
                return std::nullopt;
            }
            return kernel::Term{std::move(projection)};
        }
        if (*tag == "elem") {
            std::optional<kernel::Type> domain = type();
            if (!domain) {
                return std::nullopt;
            }
            kernel::Element element{std::move(*domain), {}};
            if (!arguments(element.arguments)) {
                return std::nullopt;
            }
            return kernel::Term{std::move(element)};
        }
        fail("unknown term former '" + std::string(*tag) + "'");
        return std::nullopt;
    }

    std::optional<kernel::Proposition> proposition() {
        const std::optional<std::string_view> tag = open_any();
        if (!tag) {
            return std::nullopt;
        }
        std::optional<kernel::Proposition> read;
        if (*tag == "eq") {
            std::optional<kernel::Type> domain = type();
            std::optional<kernel::Term> lhs = domain ? term() : std::nullopt;
            std::optional<kernel::Term> rhs = lhs ? term() : std::nullopt;
            if (rhs) {
                read = kernel::Proposition{kernel::Eq{std::move(*domain), std::move(*lhs), std::move(*rhs)}};
            }
        } else if (*tag == "forall") {
            std::optional<kernel::Type> binder = type();
            std::optional<kernel::Proposition> body = binder ? proposition() : std::nullopt;
            if (body) {
                read = kernel::Proposition{kernel::Forall{std::move(*binder), Box(std::move(*body))}};
            }
        } else if (*tag == "implies" || *tag == "and" || *tag == "or") {
            const std::string_view former = *tag;
            std::optional<kernel::Proposition> left = proposition();
            std::optional<kernel::Proposition> right = left ? proposition() : std::nullopt;
            if (right) {
                Box<kernel::Proposition> first(std::move(*left));
                Box<kernel::Proposition> second(std::move(*right));
                if (former == "implies") {
                    read = kernel::Proposition{kernel::Implies{std::move(first), std::move(second)}};
                } else if (former == "and") {
                    read = kernel::Proposition{kernel::And{std::move(first), std::move(second)}};
                } else {
                    read = kernel::Proposition{kernel::Or{std::move(first), std::move(second)}};
                }
            }
        } else if (*tag == "false") {
            read = kernel::Proposition{kernel::Falsity{}};
        } else {
            fail("unknown proposition former '" + std::string(*tag) + "'");
        }
        if (!read || !close()) {
            return std::nullopt;
        }
        return read;
    }

    std::optional<std::pair<std::uint32_t, kernel::Wide>> pair() {
        if (!open("by")) {
            return std::nullopt;
        }
        const std::optional<std::uint32_t> index = bounded<std::uint32_t>();
        const std::optional<kernel::Wide> value = index ? integer() : std::nullopt;
        if (!value || !close()) {
            return std::nullopt;
        }
        return std::pair{*index, *value};
    }

    std::optional<kernel::ArithmeticCertificate> certificate() {
        const std::optional<std::string_view> tag = open_any();
        if (!tag) {
            return std::nullopt;
        }
        if (*tag == "farkas") {
            kernel::FarkasSum sum;
            if (!rest(sum.multipliers, [this] { return pair(); })) {
                return std::nullopt;
            }
            return kernel::ArithmeticCertificate{std::move(sum)};
        }
        if (*tag == "split") {
            const std::optional<std::int64_t> constant = bounded<std::int64_t>();
            std::optional<kernel::ArithmeticCertificate> at_most_zero = constant ? certificate() : std::nullopt;
            std::optional<kernel::ArithmeticCertificate> at_least_one = at_most_zero ? certificate() : std::nullopt;
            if (!at_least_one) {
                return std::nullopt;
            }
            kernel::IntegerSplit split{{}, *constant, Box(std::move(*at_most_zero)), Box(std::move(*at_least_one))};
            std::vector<std::pair<std::uint32_t, kernel::Wide>> terms;
            if (!rest(terms, [this] { return pair(); })) {
                return std::nullopt;
            }
            for (const auto& [index, coefficient] : terms) {
                if (coefficient < std::numeric_limits<std::int64_t>::min() ||
                    coefficient > std::numeric_limits<std::int64_t>::max()) {
                    fail("a coefficient is outside the range of a 64-bit integer");
                    return std::nullopt;
                }
                split.terms.emplace_back(index, static_cast<std::int64_t>(coefficient));
            }
            return kernel::ArithmeticCertificate{std::move(split)};
        }
        if (*tag == "cases") {
            const std::optional<std::uint32_t> disjunction = bounded<std::uint32_t>();
            std::optional<kernel::ArithmeticCertificate> first = disjunction ? certificate() : std::nullopt;
            std::optional<kernel::ArithmeticCertificate> second = first ? certificate() : std::nullopt;
            if (!second || !close()) {
                return std::nullopt;
            }
            return kernel::ArithmeticCertificate{
                kernel::DisjunctionCases{*disjunction, Box(std::move(*first)), Box(std::move(*second))}};
        }
        fail("unknown certificate former '" + std::string(*tag) + "'");
        return std::nullopt;
    }

    std::optional<kernel::ArithmeticFact> fact() {
        if (!open("fact")) {
            return std::nullopt;
        }
        std::optional<kernel::Proposition> stated = proposition();
        std::optional<kernel::ProofTerm> evidence = stated ? proof() : std::nullopt;
        if (!evidence || !close()) {
            return std::nullopt;
        }
        return kernel::ArithmeticFact{std::move(*stated), Box(std::move(*evidence))};
    }

    std::optional<kernel::ProofTerm> proof();
    std::optional<kernel::ProofTerm> proof_former(std::string_view former);

    std::optional<kernel::Definition> definition() {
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

    std::optional<EvidencePremise> premise() {
        if (!open("premise")) {
            return std::nullopt;
        }
        std::optional<std::string> name = text();
        std::optional<kernel::Proposition> stated = name ? proposition() : std::nullopt;
        if (!stated || !close()) {
            return std::nullopt;
        }
        return EvidencePremise{std::move(*name), std::move(*stated)};
    }

    std::optional<EvidenceObligation> obligation() {
        if (!open("obligation")) {
            return std::nullopt;
        }
        EvidenceObligation recorded;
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
        std::optional<kernel::Proposition> goal = strategy ? proposition() : std::nullopt;
        if (!goal || !open("premises") || !rest(recorded.premises, [this] { return premise(); })) {
            return std::nullopt;
        }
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
};

std::optional<kernel::ProofTerm> Reader::proof() {
    const std::optional<std::string_view> tag = open_any();
    if (!tag) {
        return std::nullopt;
    }
    std::optional<kernel::ProofTerm> read = proof_former(*tag);
    if (!read || !close()) {
        return std::nullopt;
    }
    return read;
}

// The fields of the proof former `former`, whose form is open; its end is not.
std::optional<kernel::ProofTerm> Reader::proof_former(std::string_view former) {
    using kernel::ProofTerm;
    if (former == "refl") {
        return ProofTerm{kernel::Reflexivity{}};
    }
    if (former == "forall_intro") {
        std::optional<kernel::Type> binder = type();
        std::optional<ProofTerm> body = binder ? proof() : std::nullopt;
        if (!body) {
            return std::nullopt;
        }
        return ProofTerm{kernel::ForallIntroduction{std::move(*binder), Box(std::move(*body))}};
    }
    if (former == "forall_elim") {
        std::optional<kernel::Proposition> quantified = proposition();
        std::optional<ProofTerm> evidence = quantified ? proof() : std::nullopt;
        std::optional<kernel::Term> argument = evidence ? term() : std::nullopt;
        if (!argument) {
            return std::nullopt;
        }
        return ProofTerm{
            kernel::ForallElimination{Box(std::move(*quantified)), Box(std::move(*evidence)), std::move(*argument)}};
    }
    if (former == "hyp") {
        const std::optional<std::uint32_t> index = bounded<std::uint32_t>();
        if (!index) {
            return std::nullopt;
        }
        return ProofTerm{kernel::Hypothesis{kernel::HypothesisIndex{*index}}};
    }
    if (former == "implies_intro") {
        std::optional<kernel::Proposition> premise = proposition();
        std::optional<ProofTerm> body = premise ? proof() : std::nullopt;
        if (!body) {
            return std::nullopt;
        }
        return ProofTerm{kernel::ImplicationIntroduction{Box(std::move(*premise)), Box(std::move(*body))}};
    }
    if (former == "implies_elim") {
        std::optional<kernel::Proposition> implication = proposition();
        std::optional<ProofTerm> evidence = implication ? proof() : std::nullopt;
        std::optional<ProofTerm> premise = evidence ? proof() : std::nullopt;
        if (!premise) {
            return std::nullopt;
        }
        return ProofTerm{kernel::ImplicationElimination{Box(std::move(*implication)), Box(std::move(*evidence)),
                                                        Box(std::move(*premise))}};
    }
    if (former == "eq_elim") {
        std::optional<kernel::Type> domain = type();
        std::optional<kernel::Term> lhs = domain ? term() : std::nullopt;
        std::optional<kernel::Term> rhs = lhs ? term() : std::nullopt;
        std::optional<kernel::Proposition> motive = rhs ? proposition() : std::nullopt;
        std::optional<ProofTerm> equality = motive ? proof() : std::nullopt;
        std::optional<ProofTerm> evidence = equality ? proof() : std::nullopt;
        if (!evidence) {
            return std::nullopt;
        }
        return ProofTerm{kernel::EqualityElimination{std::move(*domain), std::move(*lhs), std::move(*rhs),
                                                     Box(std::move(*motive)), Box(std::move(*equality)),
                                                     Box(std::move(*evidence))}};
    }
    if (former == "cond_elim") {
        std::optional<kernel::Type> domain = type();
        std::optional<kernel::Term> condition = domain ? term() : std::nullopt;
        std::optional<kernel::Term> when_true = condition ? term() : std::nullopt;
        std::optional<kernel::Term> when_false = when_true ? term() : std::nullopt;
        std::optional<kernel::Proposition> motive = when_false ? proposition() : std::nullopt;
        std::optional<ProofTerm> true_case = motive ? proof() : std::nullopt;
        std::optional<ProofTerm> false_case = true_case ? proof() : std::nullopt;
        if (!false_case) {
            return std::nullopt;
        }
        return ProofTerm{kernel::ConditionalElimination{
            std::move(*domain), std::move(*condition), std::move(*when_true), std::move(*when_false),
            Box(std::move(*motive)), Box(std::move(*true_case)), Box(std::move(*false_case))}};
    }
    if (former == "linear") {
        std::optional<kernel::ArithmeticCertificate> refutation = certificate();
        if (!refutation) {
            return std::nullopt;
        }
        kernel::LinearArithmetic arithmetic{{}, std::move(*refutation)};
        if (!items(arithmetic.facts, [this] { return fact(); })) {
            return std::nullopt;
        }
        return ProofTerm{std::move(arithmetic)};
    }
    if (former == "and_intro") {
        std::optional<ProofTerm> left = proof();
        std::optional<ProofTerm> right = left ? proof() : std::nullopt;
        if (!right) {
            return std::nullopt;
        }
        return ProofTerm{kernel::ConjunctionIntroduction{Box(std::move(*left)), Box(std::move(*right))}};
    }
    if (former == "and_elim") {
        std::optional<kernel::Proposition> conjunction = proposition();
        std::optional<ProofTerm> evidence = conjunction ? proof() : std::nullopt;
        const std::optional<bool> right = evidence ? side() : std::nullopt;
        if (!right) {
            return std::nullopt;
        }
        return ProofTerm{
            kernel::ConjunctionElimination{Box(std::move(*conjunction)), Box(std::move(*evidence)), *right}};
    }
    if (former == "or_intro") {
        std::optional<ProofTerm> evidence = proof();
        const std::optional<bool> right = evidence ? side() : std::nullopt;
        if (!right) {
            return std::nullopt;
        }
        return ProofTerm{kernel::DisjunctionIntroduction{Box(std::move(*evidence)), *right}};
    }
    if (former == "or_elim") {
        std::optional<kernel::Proposition> disjunction = proposition();
        std::optional<ProofTerm> evidence = disjunction ? proof() : std::nullopt;
        std::optional<ProofTerm> left_case = evidence ? proof() : std::nullopt;
        std::optional<ProofTerm> right_case = left_case ? proof() : std::nullopt;
        if (!right_case) {
            return std::nullopt;
        }
        return ProofTerm{kernel::DisjunctionElimination{Box(std::move(*disjunction)), Box(std::move(*evidence)),
                                                        Box(std::move(*left_case)), Box(std::move(*right_case))}};
    }
    if (former == "false_elim") {
        std::optional<ProofTerm> evidence = proof();
        if (!evidence) {
            return std::nullopt;
        }
        return ProofTerm{kernel::FalsityElimination{Box(std::move(*evidence))}};
    }
    if (former == "induction") {
        std::optional<kernel::Type> binder = type();
        std::optional<ProofTerm> base = binder ? proof() : std::nullopt;
        std::optional<ProofTerm> step = base ? proof() : std::nullopt;
        if (!step) {
            return std::nullopt;
        }
        return ProofTerm{kernel::UnsignedInduction{std::move(*binder), Box(std::move(*base)), Box(std::move(*step))}};
    }
    fail("unknown proof former '" + std::string(former) + "'");
    return std::nullopt;
}

} // namespace

std::expected<EvidenceDocument, std::string> read_evidence(std::string_view text) {
    if (text.size() > kMaxEvidenceBytes) {
        return std::unexpected("the document is larger than " + std::to_string(kMaxEvidenceBytes) + " bytes");
    }
    Reader reader(text);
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
