#pragma once

#include "collect.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/location.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::clangbridge::detail {

struct BodyLowering;
struct RefinementScope;

// The reference members of a class a destructor writes through (SPEC.md
// CLASS-044, RFC 0076).
//
// A reference member is no storage of its object: it designates an object of
// the caller's, which outlives the member. A class may hold one where it is a
// reference to one integer or `bool` object and every constructor of the class
// binds it to a parameter it takes by reference to that type, and does nothing
// else with the parameter. The constructor then neither reads nor writes the
// object, and a local of the class is bound, where it is declared, to the
// variable the construction names.
//
// The destructor of such a class takes the value of each object after the
// places of its own object, as it would take the object by reference: its
// body holds the object as a place that any other place it is handed may be,
// its postcondition reads what it leaves there, and the body that declares the
// local hands the bound variable and takes back what the destructor leaves,
// wherever the local's lifetime ends, an exception leaving its block included.
struct BoundMember {
    CXCursor field = clang_getNullCursor();
    std::uint32_t ordinal = 0; // among the members its class declares
    Type type;                 // of the object it designates
    std::string spelling;
};

// The reference members of class `record`, where they are followed: each data
// member of the class is a reference, not to const, to one integer or `bool`
// object of a type stating no refinement, and the class is no union and has no
// base. Nothing where the class holds anything else.
[[nodiscard]] std::vector<BoundMember> bound_members(CXType record, const RefinementScope* refinements);

// The parameter of the constructor defined at `definition` each of `members`
// is bound to, in their order. Why the constructor is not one that binds them
// otherwise: a member is initialized from anything but a parameter the
// constructor takes by reference to the member's type, or the constructor names
// that parameter anywhere else.
[[nodiscard]] std::expected<std::vector<std::uint32_t>, std::string> bound_parameters(
    CXCursor definition, const std::vector<BoundMember>& members);

// Whether `parameter` is one a constructor binds a followed reference member
// of its class to.
[[nodiscard]] bool binds_member(CXCursor parameter, const RefinementScope* refinements);

// What a destructor takes beside its object: the object each reference member
// of its class designates.
struct BoundContract {
    std::size_t offset = 0;     // of the destructor's declaration
    std::size_t parameters = 0; // how many places of its object the destructor takes
    std::vector<BoundMember> members;
};

class BoundMembers {
  public:
    // Reads the destructors of the unit whose classes hold such members.
    void read(const Collector& collector, const RefinementScope* refinements);

    // What the destructor declared at `offset`, or named `usr`, takes.
    [[nodiscard]] const BoundContract* at(std::size_t offset) const;
    [[nodiscard]] const BoundContract* of(const std::string& usr) const;

    // What `function` takes where it is such a destructor, and where it is a
    // clause of one's contract.
    [[nodiscard]] const BoundContract* standing(const Function& function, const Selection& selection) const;

    // Gives `function` the objects it takes: after the places of its object
    // where it is the destructor, and where it is a clause of its contract
    // restating them, before whatever the clause names beyond them.
    void restate(Function& function, const Selection& selection) const;

  private:
    std::vector<BoundContract> contracts_;
    std::vector<std::pair<std::string, std::size_t>> named_;
};

// The member of `contract` the member access `cursor` names on the implicit
// object, where it names one.
[[nodiscard]] std::optional<std::size_t> bound_member_named(CXCursor cursor, const BoundContract& contract);

// `cursor` read in a clause of a destructor's contract as the object a
// reference member designates, when it names one.
[[nodiscard]] std::optional<Expr> stated_bound_member(CXCursor cursor, const Signature& signature);

// The place a destructor's body holds the object the member access `cursor`
// names in, when it names one.
[[nodiscard]] std::optional<std::size_t> bound_place(CXCursor cursor, const Locals& locals, const Signature& signature);

// The object each reference member designates, as a place the destructor's
// body holds from entry.
void enter_bound(BodyLowering& body, Locals& entry);

// The value place `local` of the entry state enters with, where it is such an
// object: the parameter standing for it.
[[nodiscard]] std::optional<Expr> entered_bound(const BodyLowering& body, const Local& local,
                                                const source::SourceLocation& location);

// What the body leaves in each such object where it returns at `at`, after
// what it leaves in its parameters. False where a place is not held there.
[[nodiscard]] bool return_bound(const BodyLowering& body, const Locals& locals, CXCursor at,
                                std::vector<Expr>& operands);

// Where a local of a class with such members records what member `ordinal` of
// it is bound to: an entry of the local's, at that member, whose referent is
// the bound variable's place.
[[nodiscard]] std::optional<std::size_t> bound_referent(const Locals& locals, CXCursor declaration,
                                                        std::uint32_t ordinal);

} // namespace cppl::clangbridge::detail
