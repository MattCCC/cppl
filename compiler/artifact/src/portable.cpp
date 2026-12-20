#include "cppl/artifact/portable.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/source/digest.hpp"
#include "evidence_reader.hpp"
#include "evidence_writer.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact {

namespace {

using detail::Numbers;

// The definitions a goal and what is offered for it reach, in the order each is
// first met, every one after those it calls.
class Reached {
  public:
    explicit Reached(const kernel::Context& context) : context_(context) {}

    // Adds every definition the callees in `called` reach. False when one of
    // them is not in the context.
    bool add(const std::vector<std::uint32_t>& called) {
        return std::ranges::all_of(called, [this](std::uint32_t id) { return visit(id); });
    }

    [[nodiscard]] const std::vector<const kernel::Definition*>& order() const {
        return order_;
    }

    // The portable number of each definition reached, by its own.
    [[nodiscard]] const Numbers& numbers() const {
        return numbers_;
    }

  private:
    struct Open {
        const kernel::Definition* definition;
        std::vector<std::uint32_t> callees;
        std::size_t next = 0;
    };

    // Depth first without recursion: a chain of definitions can be as long as
    // the context, and no bound of the format limits it.
    bool visit(std::uint32_t root) {
        std::vector<Open> open;
        const auto enter = [&](std::uint32_t id) {
            const kernel::Definition* definition = context_.lookup(kernel::DefId{id});
            // A context admits a definition only after those it calls, so a
            // chain longer than the context cannot be one of its own.
            if (definition == nullptr || open.size() > context_.definition_count()) {
                return false;
            }
            open.push_back(Open{definition, called_definitions(*definition)});
            return true;
        };
        if (!numbers_.contains(root) && !enter(root)) {
            return false;
        }
        while (!open.empty()) {
            if (open.back().next < open.back().callees.size()) {
                const std::uint32_t callee = open.back().callees[open.back().next++];
                if (!numbers_.contains(callee) && !enter(callee)) {
                    return false;
                }
                continue;
            }
            const kernel::Definition* finished = open.back().definition;
            if (numbers_.emplace(finished->id.value, static_cast<std::uint32_t>(order_.size())).second) {
                order_.push_back(finished);
            }
            open.pop_back();
        }
        return true;
    }

    const kernel::Context& context_;
    std::vector<const kernel::Definition*> order_;
    Numbers numbers_;
};

// Everything `goal`, and the premises and proof offered for it, depend on. The
// goal comes first, so what it depends on is numbered alike with and without
// an answer.
std::optional<Reached> reach(const kernel::Context& context, const kernel::Proposition& goal,
                             const std::vector<EvidencePremise>& premises, const kernel::ProofTerm* proof) {
    Reached reached(context);
    // With no premises, the evidence writer visits the goal before its
    // proof. Their joint walk already has the required order.
    if (!reached.add(called_definitions(goal, premises.empty() ? proof : nullptr))) {
        return std::nullopt;
    }
    for (const EvidencePremise& premise : premises) {
        if (!reached.add(called_definitions(premise.proposition, nullptr))) {
            return std::nullopt;
        }
    }
    if (proof != nullptr && !premises.empty() && !reached.add(called_definitions(goal, proof))) {
        return std::nullopt;
    }
    return reached;
}

std::string question_of(const Reached& reached, const kernel::Proposition& goal) {
    detail::Writer writer;
    return detail::portable_document(writer, reached.order(), reached.numbers(),
                                     {{}, {}, {}, {}, {}, goal, {}, nullptr});
}

std::optional<std::string> portable_text(const kernel::Context& context, const detail::ObligationView& entry,
                                         std::size_t limit) {
    const auto reached = reach(context, entry.goal, entry.premises, entry.proof);
    if (!reached) {
        return std::nullopt;
    }
    detail::Writer writer;
    writer.limit = std::min(limit, kMaxEvidenceBytes);
    auto text = detail::portable_document(writer, reached->order(), reached->numbers(), entry);
    if (writer.overflow) {
        return std::nullopt;
    }
    return text;
}

std::optional<std::string> checked_text(const kernel::Context& context, const detail::ObligationView& entry,
                                        std::size_t limit = kMaxEvidenceBytes) {
    auto text = portable_text(context, entry, limit);
    // A text past a bound of the format could only ever be refused.
    if (!text || !read_evidence(*text).has_value()) {
        return std::nullopt;
    }
    return text;
}

// A form alone, read back from the text the writer gives it.
class Fragment final : public detail::Reader {
  public:
    explicit Fragment(std::string_view text) : Reader(text) {}

    std::optional<kernel::Term> whole_term() {
        return whole(term());
    }
    std::optional<kernel::Proposition> whole_proposition() {
        return whole(proposition());
    }
    std::optional<kernel::ProofTerm> whole_proof() {
        return whole(proof());
    }

  private:
    template <typename Form> std::optional<Form> whole(std::optional<Form> read) {
        if (error_.has_value() || position_ != input_.size()) {
            return std::nullopt;
        }
        return read;
    }
};

// Each `renumbered` is its form with every definition it calls numbered by
// `numbers`, or nothing when one has no number there. It is written by the one
// walk that writes every former and read back by the reader of that text, so a
// former the kernel gains is renumbered as soon as it can be written.
std::optional<kernel::Term> renumbered(const kernel::Term& term, const Numbers& numbers) {
    detail::Writer writer;
    writer.numbers = &numbers;
    writer.term(term);
    return writer.unnumbered ? std::nullopt : Fragment(writer.text).whole_term();
}

std::optional<kernel::Proposition> renumbered(const kernel::Proposition& proposition, const Numbers& numbers) {
    detail::Writer writer;
    writer.numbers = &numbers;
    writer.proposition(proposition);
    return writer.unnumbered ? std::nullopt : Fragment(writer.text).whole_proposition();
}

std::optional<kernel::ProofTerm> renumbered(const kernel::ProofTerm& proof, const Numbers& numbers) {
    detail::Writer writer;
    writer.numbers = &numbers;
    writer.proof(proof);
    return writer.unnumbered ? std::nullopt : Fragment(writer.text).whole_proof();
}

// The definition of `context` that is `recorded`, whose callees `numbers`
// already names, by name and content; one `numbers` does not name yet, so two
// alike are each matched once.
const kernel::Definition* matching(const kernel::Context& context, const kernel::Definition& recorded,
                                   const Numbers& numbers) {
    const std::optional<kernel::Term> body = renumbered(recorded.body, numbers);
    if (!body.has_value()) {
        return nullptr;
    }
    for (const kernel::Definition& candidate : context.definitions()) {
        if (candidate.name == recorded.name && candidate.parameters == recorded.parameters &&
            candidate.result == recorded.result && candidate.body == *body &&
            std::ranges::none_of(numbers,
                                 [&candidate](const auto& named) { return named.second == candidate.id.value; })) {
            return &candidate;
        }
    }
    return nullptr;
}

} // namespace

std::optional<std::vector<kernel::Definition>> portable_dependencies(const kernel::Context& context,
                                                                     const kernel::Proposition& goal,
                                                                     const kernel::ProofTerm* proof) {
    const std::optional<Reached> reached = reach(context, goal, {}, proof);
    if (!reached.has_value()) {
        return std::nullopt;
    }
    std::vector<kernel::Definition> dependencies;
    dependencies.reserve(reached->order().size());
    for (const kernel::Definition* definition : reached->order()) {
        dependencies.push_back(*definition);
    }
    return dependencies;
}

std::optional<std::string> portable_question(const kernel::Context& context, const kernel::Proposition& goal) {
    const std::optional<Reached> reached = reach(context, goal, {}, nullptr);
    return reached.has_value() ? std::optional(question_of(*reached, goal)) : std::nullopt;
}

std::optional<SearchQuestion> search_question(const kernel::Context& context, const kernel::Proposition& goal) {
    const auto reached = reach(context, goal, {}, nullptr);
    if (!reached) {
        return std::nullopt;
    }
    SearchQuestion question{question_of(*reached, goal), {}};
    question.definitions.reserve(reached->order().size());
    for (const auto* definition : reached->order()) {
        question.definitions.push_back(definition->id.value);
    }
    return question;
}

std::optional<EvidenceIdentity> evidence_identity(const kernel::Context& context, const EvidenceObligation& entry) {
    if (!entry.proof)
        return std::nullopt;
    const auto reached = reach(context, entry.goal, entry.premises, &*entry.proof);
    if (!reached)
        return std::nullopt;
    source::Hasher digest;
    detail::Writer writer;
    writer.digest = &digest;
    if (!entry.schema.empty()) {
        digest.update_field("typed-law");
        digest.update_field(entry.schema);
    }
    digest.update(detail::portable_document(
        writer, reached->order(), reached->numbers(),
        {{}, entry.origin, entry.subject, {}, {}, entry.goal, entry.premises, &*entry.proof}));
    if (writer.overflow || writer.unnumbered)
        return std::nullopt;
    EvidenceIdentity identity{digest.finish(), {}};
    for (const auto* definition : reached->order())
        identity.definitions.push_back(definition->name);
    return identity;
}

std::optional<std::string> write_portable(const kernel::Context& context, const kernel::Proposition& goal,
                                          const PortableEvidence& evidence) {
    return checked_text(context, {evidence.id,
                                  evidence.origin,
                                  evidence.subject,
                                  {},
                                  evidence.strategy,
                                  goal,
                                  evidence.premises,
                                  &evidence.proof});
}

std::optional<std::string> write_portable_answer(const kernel::Context& context, const kernel::Proposition& goal,
                                                 std::string_view id, std::string_view origin,
                                                 std::string_view strategy, const kernel::ProofTerm& proof) {
    return write_portable_answer(context, goal, id, origin, strategy, proof, kMaxEvidenceBytes);
}

std::optional<std::string> write_portable_answer(const kernel::Context& context, const kernel::Proposition& goal,
                                                 std::string_view id, std::string_view origin,
                                                 std::string_view strategy, const kernel::ProofTerm& proof,
                                                 std::size_t limit) {
    return checked_text(context, {id, origin, {}, {}, strategy, goal, {}, &proof}, limit);
}

std::expected<PortableEvidence, std::string> read_portable(std::string_view text, const kernel::Context& context,
                                                           const kernel::Proposition& goal) {
    std::expected<EvidenceDocument, std::string> document = read_evidence(text);
    if (!document.has_value()) {
        return std::unexpected("it is not proof evidence this compiler reads: " + document.error());
    }
    if (document->obligations.size() != 1) {
        return std::unexpected(std::string("it does not record exactly one proof"));
    }
    EvidenceObligation& recorded = document->obligations.front();
    if (!recorded.schema.empty() || recorded.id.starts_with("typed:"))
        return std::unexpected(std::string("a typed Law requires its complete evidence prefix"));
    if (!recorded.proof.has_value()) {
        return std::unexpected(std::string("it does not record exactly one proof"));
    }

    // The definitions the goal depends on are numbered alike in the text and
    // here when it is this goal's; that they are the same definitions is
    // established below, where the whole text is compared. One only a premise or
    // the proof reaches is looked for here by its name and content.
    const std::optional<Reached> reached = reach(context, goal, {}, nullptr);
    if (!reached.has_value()) {
        return std::unexpected(std::string("the goal calls a definition this compile does not have"));
    }
    const std::string_view differs = "it was not written for this goal: the goal, a definition it depends on, or the "
                                     "compiler, kernel or core that wrote it differs";
    if (document->definitions.size() < reached->order().size()) {
        return std::unexpected(std::string(differs));
    }
    Numbers here;
    bool unchanged = true;
    for (std::size_t index = 0; index < document->definitions.size(); ++index) {
        const kernel::Definition& definition = document->definitions[index];
        if (definition.id.value != index) {
            return std::unexpected(std::string(differs));
        }
        const kernel::Definition* own =
            index < reached->order().size() ? reached->order()[index] : matching(context, definition, here);
        if (own == nullptr) {
            return std::unexpected("its proof depends on definition '" + definition.name +
                                   "', which this compile does not have as it was");
        }
        unchanged = unchanged && definition.id == own->id;
        here.emplace(definition.id.value, own->id.value);
    }

    // With identical numbers the bounded reader already produced the local
    // proof. An unrecorded callee still fails the full comparison below:
    // it either has no definition here or adds one to the rewritten text.
    std::optional<kernel::ProofTerm> proof = unchanged ? std::move(recorded.proof) : renumbered(*recorded.proof, here);
    if (!proof.has_value()) {
        return std::unexpected(std::string("its proof depends on a definition it does not record"));
    }
    PortableEvidence evidence{recorded.id, recorded.origin, recorded.subject, {}, recorded.strategy, std::move(*proof)};
    for (const EvidencePremise& premise : recorded.premises) {
        std::optional<kernel::Proposition> stated = renumbered(premise.proposition, here);
        if (!stated.has_value()) {
            return std::unexpected(std::string("a premise of its proof depends on a definition it does not record"));
        }
        evidence.premises.push_back(EvidencePremise{premise.name, std::move(*stated)});
    }

    // Written again from what is asked now, the text is the same only if it was
    // written for this goal, under these definitions, for this kernel and core.
    // The bounded reader already accepted text. Equality below also
    // establishes that the reconstructed bytes pass those same bounds.
    const std::optional<std::string> expected = portable_text(context,
                                                              {evidence.id,
                                                               evidence.origin,
                                                               evidence.subject,
                                                               {},
                                                               evidence.strategy,
                                                               goal,
                                                               evidence.premises,
                                                               &evidence.proof},
                                                              text.size());
    if (!expected.has_value() || *expected != text) {
        return std::unexpected(std::string(differs));
    }
    return evidence;
}

} // namespace cppl::artifact
