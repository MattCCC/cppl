#pragma once

#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {

// A recursive-descent reader of the canonical evidence text. Every production
// that recurses starts with `(`, and opening one counts against the depth and
// form bounds, so its recursion is no deeper than kMaxEvidenceDepth and its
// work no more than the input's length. The first failure is kept and every
// production after it returns nothing.
//
// The tokens and the document's structure are read in evidence_read.cpp, the
// recursive formers in evidence_read_formers.cpp. Each former that recurses is
// read by a function of its own, kept out of line, so a level of nesting costs
// the stack of the one former read there rather than the locals of every
// former at once: the stack is what kMaxEvidenceDepth is chosen against.
//
// The resource certificate's reader (certificate_read.cpp) extends it, so a
// certificate's tokens, bounds and kernel formers are read by these same
// productions.
class Reader {
  public:
    explicit Reader(std::string_view input) : input_(input) {}

    [[nodiscard]] const std::optional<std::string>& error() const {
        return error_;
    }

    std::optional<EvidenceDocument> document();

  protected:
    std::string_view input_;
    std::size_t position_ = 0;
    std::size_t depth_ = 0;
    // Peak depth since the start of the current goal or premise.
    std::size_t deepest_ = 0;
    std::size_t forms_ = 0;
    std::optional<std::string> error_;

    // Tokens (evidence_read.cpp).
    bool fail(const std::string& message);
    void skip_space();
    bool at_close();
    std::optional<std::string_view> symbol();
    std::optional<std::string_view> open_any();
    bool open(std::string_view tag);
    bool close();
    std::optional<kernel::WideUnsigned> digits();
    std::optional<kernel::Wide> integer();
    std::optional<std::string> text();
    std::optional<std::string> tagged_text(std::string_view tag);
    std::optional<bool> side();
    std::optional<kernel::IntType> integer_type();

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

    // `value`, once the end of its form is read.
    template <typename Value> std::optional<Value> ended(Value value) {
        if (!close()) {
            return std::nullopt;
        }
        return std::optional<Value>(std::move(value));
    }

    // The document's structure (evidence_read.cpp).
    std::optional<kernel::Definition> definition();
    std::optional<EvidencePremise> premise(std::size_t implications);
    std::optional<EvidenceObligation> obligation();

    // Formers (evidence_read_formers.cpp).
    std::optional<kernel::Type> type();
    [[gnu::noinline]] std::optional<kernel::Type> value_type();
    [[gnu::noinline]] std::optional<kernel::Type> indexed_type();

    bool arguments(std::vector<kernel::Term>& terms);
    std::optional<kernel::Term> term();
    [[gnu::noinline]] std::optional<kernel::Term> call_term();
    [[gnu::noinline]] std::optional<kernel::Term> primitive_term();
    [[gnu::noinline]] std::optional<kernel::Term> projection_term();
    [[gnu::noinline]] std::optional<kernel::Term> element_term();
    [[gnu::noinline]] std::optional<kernel::Term> float_primitive_term();
    std::optional<kernel::FloatFormat> float_format();

    std::optional<kernel::Proposition> proposition();
    [[gnu::noinline]] std::optional<kernel::Proposition> equality();
    [[gnu::noinline]] std::optional<kernel::Proposition> quantified(bool universal);
    [[gnu::noinline]] std::optional<kernel::Proposition> connective(std::string_view former);

    std::optional<std::pair<std::uint32_t, kernel::Wide>> pair();
    std::optional<kernel::ArithmeticCertificate> certificate();
    [[gnu::noinline]] std::optional<kernel::ArithmeticCertificate> farkas_sum();
    [[gnu::noinline]] std::optional<kernel::ArithmeticCertificate> integer_split();
    [[gnu::noinline]] std::optional<kernel::ArithmeticCertificate> disjunction_cases();

    // Each former's function reads its fields and the end of its form, which
    // the dispatching production opened.
    std::optional<kernel::ProofTerm> proof();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> forall_introduction();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> float_fact();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> int_fact();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> forall_elimination();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> hypothesis();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> implication_introduction();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> implication_elimination();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> equality_elimination();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> conditional_elimination();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> linear_arithmetic();
    [[gnu::noinline]] std::optional<kernel::ArithmeticFact> fact();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> conjunction_introduction();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> conjunction_elimination();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> disjunction_introduction();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> disjunction_elimination();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> falsity_elimination();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> unsigned_induction();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> existential_introduction();
    [[gnu::noinline]] std::optional<kernel::ProofTerm> existential_elimination();
};

} // namespace cppl::artifact::detail
