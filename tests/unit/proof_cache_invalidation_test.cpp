// Semantic invalidation of the proof-search cache, over obligations generated
// from verified functions (TRUST.md 32.4, TCB-CACHE-003, TCB-CACHE-005).
//
// A caller's searches are asked about goals that state its callee's contract,
// over definitions that include the callee's. So an edit to the callee's
// contract changes the keys of the caller's searches, and the caller's earlier
// entries are never consulted for its new goals; an edit to a function neither
// calls leaves every one of their keys as it was.

#include "cppl/artifact/proof_cache.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/elaboration/elaborate.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/generate.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/testing/test.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace {

namespace artifact = cppl::artifact;
namespace k = cppl::kernel;
namespace o = cppl::obligations;
namespace v = cppl::vir;

const auto vUnsigned = v::Type::integer(32, false);

v::Expr parameter(std::uint32_t position) {
    v::Expr expression;
    expression.type = vUnsigned;
    expression.node = v::ParameterRef{position, {}};
    return expression;
}

v::Expr equality(v::Expr left, v::Expr right) {
    v::Expr expression;
    expression.type = v::Type::boolean();
    expression.node = v::Binary{v::BinaryOp::Equal, {std::move(left), std::move(right)}};
    return expression;
}

// A function of x and y returning x, with `result == x` as its postcondition.
// name(x, y) requires x == y, returns `returned` and ensures `postcondition`.
v::Function function(std::uint32_t id, const std::string& name, v::Expr returned, v::Expr postcondition) {
    v::Function made;
    made.id = v::FunctionId{id};
    made.symbol = v::SymbolId{name};
    made.qualified_name = name;
    made.parameters = {{"x", vUnsigned}, {"y", vUnsigned}};
    made.result = vUnsigned;
    made.returned_value = std::move(returned);
    made.contract =
        v::Contract{.preconditions = {equality(parameter(0), parameter(1))}, .postcondition = std::move(postcondition)};
    return made;
}

enum class Edit : std::uint8_t { None, CalleeContract, Unrelated };

// first(x, y), and swapped(x, y) = first(y, x), which states `result == y`
// from first's contract; then unrelated(x, y), which neither calls.
o::Program program(Edit edit) {
    // Edited, first ensures `result == y` and unrelated returns and ensures y.
    const std::uint32_t first_ensured = edit == Edit::CalleeContract ? 1 : 0;
    const std::uint32_t unrelated_returned = edit == Edit::Unrelated ? 1 : 0;
    v::Function callee = function(0, "first", parameter(0), equality(parameter(2), parameter(first_ensured)));
    v::Expr call;
    call.id = v::ExprId{1};
    call.type = vUnsigned;
    call.node = v::Call{callee.symbol, callee.qualified_name, {parameter(1), parameter(0)}};
    v::Function caller = function(1, "swapped", std::move(call), equality(parameter(2), parameter(1)));
    v::Function unrelated =
        function(2, "unrelated", parameter(unrelated_returned), equality(parameter(2), parameter(unrelated_returned)));
    cppl::elaboration::Result elaborated;
    elaborated.module.functions = {std::move(caller), std::move(callee), std::move(unrelated)};
    cppl::diagnostics::Engine engine;
    o::Program generated = o::generate(elaborated.module, elaborated, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(generated.contracts.size(), std::size_t{3});
    return generated;
}

enum class Searches : std::uint8_t {
    All,           // every goal: each obligation's and each reasoning goal
    Postcondition, // each path's goal reasoning from its callees' postconditions
    Precondition,  // each call's goal reasoning toward the callee's precondition
};

// The key of every search of `name` that `which` selects.
std::set<std::string> keys_of(const o::Program& generated, const std::string& name, Searches which = Searches::All) {
    const bool all = which == Searches::All;
    const artifact::SearchIdentity identity{"1.0.0", "cppl-verification-10", cppl::source::hash_bytes("semantics")};
    std::set<std::string> keys;
    const auto add = [&](const k::Proposition& goal) {
        const std::optional<cppl::source::Digest> key = artifact::search_key(identity, generated.context, goal);
        CPPL_CHECK(key.has_value());
        if (key.has_value()) {
            keys.insert(key->to_hex());
        }
    };
    bool found = false;
    for (const o::ContractVerification& contract : generated.contracts) {
        if (contract.name != name) {
            continue;
        }
        found = true;
        if (all) {
            add(generated.obligations[contract.obligation].goal);
        }
        for (const o::ReturnPath& path : contract.paths) {
            if (all) {
                add(generated.obligations[path.obligation].goal);
            }
            if (all || which == Searches::Postcondition) {
                add(path.reasoning_goal);
            }
            for (const o::CallVerification& call : path.calls) {
                for (const o::CallPrecondition& precondition : call.preconditions) {
                    if (all) {
                        add(generated.obligations[precondition.obligation].goal);
                    }
                    if (all || which == Searches::Precondition) {
                        add(precondition.reasoning_goal);
                    }
                }
            }
        }
    }
    CPPL_CHECK(found);
    return keys;
}

bool disjoint(const std::set<std::string>& a, const std::set<std::string>& b) {
    for (const std::string& key : a) {
        if (b.contains(key)) {
            return false;
        }
    }
    return true;
}

CPPL_TEST(the_keys_of_a_program_are_the_same_when_it_is_generated_again) {
    CPPL_CHECK(keys_of(program(Edit::None), "swapped") == keys_of(program(Edit::None), "swapped"));
    CPPL_CHECK(keys_of(program(Edit::None), "first") == keys_of(program(Edit::None), "first"));
}

// An edit to a callee's contract invalidates its callers' entries.
CPPL_TEST(an_edit_to_a_callee_contract_changes_the_keys_of_its_callers_searches) {
    const std::set<std::string> before = keys_of(program(Edit::None), "swapped");
    const std::set<std::string> after = keys_of(program(Edit::CalleeContract), "swapped");
    CPPL_CHECK(before != after);
    // Each goal the caller reasons from the callee's postcondition with states
    // it, so each is a new question and no entry of the old one answers it.
    const std::set<std::string> reasoned = keys_of(program(Edit::None), "swapped", Searches::Postcondition);
    CPPL_CHECK(!reasoned.empty());
    CPPL_CHECK(disjoint(reasoned, keys_of(program(Edit::CalleeContract), "swapped", Searches::Postcondition)));
    CPPL_CHECK(keys_of(program(Edit::None), "first") != keys_of(program(Edit::CalleeContract), "first"));
    // The goal toward the callee's precondition states its precondition and no
    // postcondition, so an edit to the postcondition alone leaves it as it was.
    const std::set<std::string> toward = keys_of(program(Edit::None), "swapped", Searches::Precondition);
    CPPL_CHECK(!toward.empty());
    CPPL_CHECK(toward == keys_of(program(Edit::CalleeContract), "swapped", Searches::Precondition));
}

// An unrelated edit does not.
CPPL_TEST(an_edit_to_a_function_neither_calls_changes_none_of_their_keys) {
    CPPL_CHECK(keys_of(program(Edit::None), "swapped") == keys_of(program(Edit::Unrelated), "swapped"));
    CPPL_CHECK(keys_of(program(Edit::None), "first") == keys_of(program(Edit::Unrelated), "first"));
    CPPL_CHECK(keys_of(program(Edit::None), "unrelated") != keys_of(program(Edit::Unrelated), "unrelated"));
}

} // namespace
