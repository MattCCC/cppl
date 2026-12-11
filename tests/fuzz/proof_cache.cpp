// The proof-search cache's entry reader (TRUST.md 32.4): every entry comes from
// a directory whoever can write to it may have filled.
//
// Each input is read three ways: as an entry, and as the proof of an entry that
// is otherwise exactly this compiler's for a goal, once for a goal that holds
// and once for one that does not, so the search reaches the comparison with
// what this compiler writes and the proofs behind it.
//
// Properties: a refusal says why; an entry is read only when it is, byte for
// byte, the entry this compiler writes for the goal asked with the answer read;
// and no entry read for a false goal holds a proof the kernel accepts for it.

#include "cppl/artifact/proof_cache.hpp"

#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/testing/fuzz.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>

namespace {

namespace artifact = cppl::artifact;
namespace k = cppl::kernel;

const k::IntType kU32{32, k::Signedness::Unsigned};

k::Term call(std::uint32_t id) {
    return k::Term::call(k::DefId{id}, {});
}

k::Proposition less(const k::Term& a, const k::Term& b) {
    return k::Proposition::equality(k::Type{k::kBoolean}, k::Term::primitive(k::PrimOp::Less, kU32, {a, b}),
                                    k::Term::literal(k::kBoolean, 1));
}

// base() = 10, bound() = base(), other() = 7.
const k::Context& context() {
    static const k::Context made = [] {
        k::Context built;
        using cppl::testing::fuzz::require;
        require(
            built.define(k::Definition{k::DefId{0}, "base", {}, k::Type{kU32}, k::Term::literal(kU32, 10)}).has_value(),
            "base() is admitted");
        require(built.define(k::Definition{k::DefId{1}, "bound", {}, k::Type{kU32}, call(0)}).has_value(),
                "bound() is admitted");
        require(
            built.define(k::Definition{k::DefId{2}, "other", {}, k::Type{kU32}, k::Term::literal(kU32, 7)}).has_value(),
            "other() is admitted");
        return built;
    }();
    return made;
}

// forall x. x < bound() -> x < limit: true at 11, false at 5.
k::Proposition goal(k::Wide limit) {
    const k::Term x = k::Term::variable(k::VarIndex{0});
    return k::Proposition::for_all(
        k::Type{kU32}, k::Proposition::implication(less(x, call(1)), less(x, k::Term::literal(kU32, limit))));
}

const artifact::SearchIdentity& identity() {
    static const artifact::SearchIdentity made{"1.0.0", "cppl-verification-10", cppl::source::hash_bytes("semantics")};
    return made;
}

// This compiler's entry for `asked`, up to where its proof begins.
std::string before_proof(const k::Proposition& asked) {
    const std::optional<std::string> text = artifact::write_search_entry(
        identity(), context(), asked, artifact::SearchAnswer{k::ProofTerm::reflexivity(), "linear-arithmetic"});
    constexpr std::string_view kProof = "(premises) (proof ";
    if (!text.has_value() || text->find(kProof) == std::string::npos) {
        return {};
    }
    return text->substr(0, text->find(kProof) + kProof.size());
}

void check(const std::string& text) {
    using cppl::testing::fuzz::require;
    for (const k::Wide limit : {k::Wide{11}, k::Wide{5}}) {
        const k::Proposition asked = goal(limit);
        const auto read = artifact::read_search_entry(text, identity(), context(), asked);
        if (!read.has_value()) {
            require(!read.error().empty(), "a refusal says why");
            continue;
        }
        const std::optional<std::string> again = artifact::write_search_entry(identity(), context(), asked, *read);
        require(again.has_value() && *again == text, "only the entry this compiler writes is read");
        if (limit == 5) {
            require(!k::check(context(), asked, read->proof, k::CoreLimits{}).has_value(),
                    "no entry proves a false goal");
        }
    }
}

} // namespace

extern "C" int LLVMFuzzerTestOneInput(const std::uint8_t* data, std::size_t size) {
    const std::string input = cppl::testing::fuzz::text({data, size});
    check(input);
    static const std::string holds = before_proof(goal(11));
    static const std::string fails = before_proof(goal(5));
    check(holds + input);
    check(fails + input);
    return 0;
}
