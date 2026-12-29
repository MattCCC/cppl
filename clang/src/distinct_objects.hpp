#pragma once

#include "collect.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::clangbridge::detail {

// The parameters a precondition states to be different objects, `&a != &b`
// (SPEC.md STORAGE-012, RFC 0073).
//
// An address is no value this implementation models, so the conjunct is not a
// proposition over the parameters' values. It is a parameter of its own: a
// truth value the function takes after the parameters it writes, which the
// conjunct reads and every clause restating the parameter list restates. A
// call hands it `true` only where the calling body shows the two arguments to
// be different objects, and `false` everywhere else, so the precondition is
// owed at the call like any other and the kernel decides it. The body
// supposes the precondition, and its own alias model keeps the two parameters
// apart on the strength of the conjunct.
//
// Read only where it is a conjunct of a precondition that is a plain
// condition, of a function that is no member and no template, between two
// lvalue reference parameters to one scalar type. Anywhere else the address
// stays refused (CONSTRUCT-022).
struct DistinctContract {
    struct Premise {
        std::uint32_t left = 0; // among the parameters the function writes, before `right`
        std::uint32_t right = 0;
        std::string spelling;
    };
    std::size_t offset = 0;        // of the declaration the contract is stated on
    std::size_t parameters = 0;    // how many parameters the function writes
    std::vector<Premise> premises; // in the order of their parameters, however the clauses order them

    // Whether it states that `left` and `right`, parameters of a declaration
    // of the function that writes `written`, are different objects.
    [[nodiscard]] bool apart(const std::vector<CXCursor>& written, CXCursor left, CXCursor right) const;
};

class DistinctObjects {
  public:
    using Contract = DistinctContract;

    DistinctObjects(const Collector& collector, const Selection& selection);

    // What the declaration at `offset` states of its function, and what a
    // call of the function named `usr` owes, when either states any.
    [[nodiscard]] const Contract* at(std::size_t offset) const;
    [[nodiscard]] const Contract* of(const std::string& usr) const;

    // The truth value `conjunct` reads, when it is one read here.
    [[nodiscard]] std::optional<Expr> stated(CXCursor conjunct) const;

    // Gives `function` the truth values its contract states: after its
    // parameters where it is the function, and where it is one of its probes
    // restating them, before whatever the probe names beyond them.
    void restate(Function& function, const Selection& selection) const;

  private:
    struct Conjunct {
        CXCursor expression = clang_getNullCursor();
        std::size_t contract = 0;
        std::uint32_t left = 0;
        std::uint32_t right = 0;
    };
    void read(std::size_t offset, CXCursor probe);
    void conjuncts(CXCursor expression, const std::vector<CXCursor>& parameters, Contract& contract, std::size_t index,
                   unsigned depth);

    std::vector<Contract> contracts_;
    std::vector<Conjunct> conjuncts_;
    std::vector<std::pair<std::string, std::size_t>> named_;
};

// Gives every name in probe `function` the position it has once `taken` more
// parameters stand after the `written` ones: those are the names from `last`
// down, and what the probe names beyond the written ones moves past them.
// False where the clause indexes a type by a position that moved.
[[nodiscard]] bool take_after(Function& function, std::uint32_t written, std::uint32_t taken, std::uint32_t last);

// What the call `at` of `callee` hands for the truth values its contract
// states, after the arguments written: `true` where its two arguments name
// two different objects local to the calling body, and `false` otherwise,
// which that body replaces where its alias model keeps the two places handed
// apart (`BodyLowering::call_effects`). After them, the value each object its
// contract speaks of holds (pointee_values.hpp). Then whether a capability the
// call needs has ended (unsafe.hpp).
std::optional<std::string> complete_arguments(const Signature& signature, const Locals& locals, Call& call,
                                              CXCursor callee, CXCursor at);

// `cursor` read as a truth value about addresses, when it is one: a conjunct
// stating two parameters different objects, or a comparison of the addresses
// of two locals (array_addresses.hpp); or as the value of the object a pointer
// parameter designates, where a clause speaks of it (pointee_values.hpp).
std::optional<Expr> address_observation(CXCursor cursor, const Signature& signature, const Locals& locals);

} // namespace cppl::clangbridge::detail
