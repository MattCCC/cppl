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
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::clangbridge::detail {

struct BodyLowering;

// The objects a contract speaks of through its pointer parameters, `*p`
// (SPEC.md STORAGE-013, RFC 0074).
//
// A pointer is a value, and what it designates is storage the caller owns, so
// `*p` in a clause is no term over the parameters' values. It is a parameter
// of its own: the value the object holds, which the function takes after the
// parameters it writes and after the truth values its contract states
// (distinct_objects.hpp), as it would take the object by reference. A
// precondition reads it as the call finds it, a postcondition as the function
// leaves it, and `old(*p)` as the call found it. The body holds the object as
// a place from its first statement, which every write that may reach it
// leaves unknown, and hands back what the place holds where it returns. A call
// hands the value its own place of the object holds and takes back the one the
// callee leaves.
//
// Read only of a pointer parameter to one integer or `bool` object, of a
// function that is no member and no template, where a precondition clause
// states `readable(p)` of that one object without a condition; a
// postcondition reads what the function leaves under `writable(p)` too. Any
// other dereference in a clause stays refused.
struct PointeeContract {
    struct Pointee {
        std::uint32_t parameter = 0; // the pointer, among the parameters the function writes
        bool written = false;        // to an object the function may write
        Type type;
        std::string spelling;
    };
    std::size_t offset = 0;        // of the declaration the contract is stated on
    std::size_t parameters = 0;    // how many parameters the function writes
    std::vector<Pointee> pointees; // in the order of their pointers
};

class PointeeValues {
  public:
    using Contract = PointeeContract;

    // A capability a precondition clause states of the one object a pointer
    // parameter designates, without a condition.
    struct Grant {
        std::size_t offset = 0; // of the declaration whose contract states it
        std::uint32_t parameter = 0;
        bool readable = false; // `readable`, where not `writable`
        std::string clause;    // the probe of the clause stating it
    };

    // Reads the clauses of the unit's contracts under the capabilities they
    // state.
    void read(const Collector& collector, const Selection& selection, const std::vector<Grant>& grants);

    // What the declaration at `offset` speaks of, and what a call of the
    // function named `usr` hands and takes back, when either is anything.
    [[nodiscard]] const Contract* at(std::size_t offset) const;
    [[nodiscard]] const Contract* of(const std::string& usr) const;

    // The value `read` reads, when it is a dereference read here.
    [[nodiscard]] std::optional<Expr> stated(CXCursor read) const;

    // Gives `function` the values its contract speaks of: after its parameters
    // where it is the function, and where it is one of its probes restating
    // them, before whatever the probe names beyond them.
    void restate(Function& function, const Selection& selection) const;

  private:
    struct Read {
        CXCursor expression = clang_getNullCursor();
        std::size_t contract = 0;
        std::uint32_t parameter = 0;
    };
    struct Clause {
        std::size_t contract = 0;
        std::size_t precondition = 0; // its place among the preconditions, where it is one
        bool is_precondition = false;
        bool is_postcondition = false;
        std::vector<CXCursor> parameters = {};
    };
    void scan(CXCursor expression, const Clause& clause, const std::vector<Grant>& grants, const Selection& selection,
              bool entry, unsigned depth);

    std::vector<Contract> contracts_;
    std::vector<Read> reads_;
    std::vector<std::pair<std::string, std::size_t>> named_;
    bool refinements_ = false;
};

// Whether `cursor`, in a clause, reads the object a pointer parameter
// designates as the value its contract speaks of.
[[nodiscard]] bool reads_pointee_value(CXCursor cursor, const Signature& signature);

// Where the value of the object pointee `index` of `contract` names stands
// among the parameters of the function named `usr`.
[[nodiscard]] std::uint32_t pointee_position(const Signature& signature, const std::string& usr,
                                             const PointeeContract& contract, std::size_t index);

// The object each pointer the contract of `body` speaks of designates, as a
// place the body holds from entry. Nothing where one cannot be formed, with
// the reason in the body's rejection.
[[nodiscard]] bool enter_pointees(BodyLowering& body, Locals& entry);

// The value place `local` of the entry state enters with, where it is such an
// object: the parameter standing for it.
[[nodiscard]] std::optional<Expr> entered_pointee(const BodyLowering& body, const Local& local,
                                                  const source::SourceLocation& location);

// What the body leaves in each such object where it returns at `at`, after
// what it leaves in its parameters. False where a place is not held there.
[[nodiscard]] bool return_pointees(const BodyLowering& body, const Locals& locals, CXCursor at,
                                   std::vector<Expr>& operands);

// Forms the place of each object the callee of `call` speaks of, which the
// call hands as a pointer parameter of this body. False, with the reason in
// the body's rejection, where it hands anything else.
[[nodiscard]] bool hand_pointees(BodyLowering& body, CXCursor call, Locals& state);

// The value each object the callee of `call` speaks of holds where the call is
// made, after the arguments written and the truth values stated. The reason
// where one is not a place of the calling body.
std::optional<std::string> pointee_arguments(const Signature& signature, const Locals& locals, Call& call,
                                             CXCursor callee, CXCursor at);

// The place of each such object and the position its value is handed at.
struct HandedPointee {
    std::uint32_t argument = 0;
    std::size_t storage = 0;
    bool written = false;
};
[[nodiscard]] std::optional<std::vector<HandedPointee>> handed_pointees(const BodyLowering& body, const Locals& state,
                                                                        CXCursor call, CXCursor callee,
                                                                        const Call& lowered);

} // namespace cppl::clangbridge::detail
