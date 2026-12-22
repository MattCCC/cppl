#pragma once

#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/source/location.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::clangbridge {

// The modeled program of a verified body under the memory safety profile
// (SPEC.md 32.10, MEM-047 to MEM-052; RFC 0031 MSP-002, MSP-017).
//
// The bridge lowers a body to it from what Clang resolved, one node per
// operation the body performs, implicit ones included, in the shapes of
// resource/include/cppl/resource/program.hpp. It is the input a resource
// certificate is checked against, so that it is the source's program is
// source-to-model correspondence: trusted, and classified (TRUST.md
// TCB-MEM-006). The lowering admits the forms it models and refuses every
// other by name; it never steps over an operation it does not model.
//
// Nothing here is evidence. A program is a description of what the body
// does, and whether it is memory-safe is decided by a checked certificate,
// never by the lowering having succeeded (MSP-055).

// Why a body has no modeled program: the operation, where it stands, and the
// rule of SPEC.md 32.10 it falls under. It says what the lowering does not
// model, never that the body is unsafe (RFC 0031 10).
struct ResourceRefusal {
    std::string rule;
    std::string message;
    source::SourceLocation location;

    friend bool operator==(const ResourceRefusal&, const ResourceRefusal&) = default;
};

// A run of an array's elements held as one chunk (MEM-057): the leaves
// [lo, hi) of its region, the state of their objects and the version of their
// contents.
struct LiveRun {
    std::uint32_t lo = 0;
    std::uint32_t hi = 0;
    resource::ObjectState state = resource::ObjectState::Absent;
    resource::Version version;
    // A bound that moves with a loop's counter, where one does: a term of
    // `@Z` over the function's logical variables standing for `lo` or `hi`
    // (MEM-061). Only a node's plan has one.
    std::optional<kernel::Term> from = std::nullopt;
    std::optional<kernel::Term> to = std::nullopt;

    friend bool operator==(const LiveRun&, const LiveRun&) = default;
};

// An automatic object the lowering holds live where a node starts: the
// pointer variable its storage was acquired as and the one its object was
// begun as, its region, its leaves, the state of its objects and the version
// of its contents, as the lowering tracks them along the paths that reach the
// node (MEM-048). Until the object is begun, `pointer` is `storage`.
//
// An array's elements are `runs`, in leaf order and covering all its leaves,
// each a chunk of its own; `state` is then the least state of a run and
// `version` the first run's. A scalar has no runs: it is one chunk at `state`
// and `version` (MEM-057).
//
// An object `new` made is listed after every automatic one, as long as it
// exists; while a non-throwing allocation's resources are guarded by its
// pointer, it is `guarded`, held by no chunk but under the guard (MEM-014,
// MEM-056).
struct LiveObject {
    std::string name;
    resource::PointerVar storage;
    resource::PointerVar pointer;
    resource::RegionVar region;
    std::uint32_t leaves = 1;
    resource::ObjectState state = resource::ObjectState::Absent;
    resource::Version version;
    std::vector<LiveRun> runs = {};
    bool guarded = false;

    friend bool operator==(const LiveObject&, const LiveObject&) = default;
};

// The summary a program states of the object `this` designates where the
// lowering derives it from the class and the body, never from a statement: a
// constructor's or destructor's (MEM-067), a non-static member function's,
// `const` or not (MEM-065); none for any other function. The compile's gate
// admits such a summary only in the one form its rule gives it.
enum class ImplicitSummary : std::uint8_t { None, Constructor, Destructor, Member, ConstMember };

// The summary a program states of the object an lvalue reference parameter
// designates, derived from its type alone (MEM-069): of a reference to const,
// a share given back as it was taken, and otherwise the whole given back at a
// version of its own; of a class object, all its leaves at offset 0, and of a
// scalar, one element at a pointer whose offset and bounds are ghosts.
struct ImplicitReference {
    bool shared = false;
    bool object = false;

    friend bool operator==(const ImplicitReference&, const ImplicitReference&) = default;
};

struct ResourceProgram {
    resource::Function program;
    // For each node of `program`, in node order: where the operation stands,
    // and the automatic objects live as control reaches it, the first
    // declared first. A certificate producer starts from these; a checker
    // reads neither.
    std::vector<source::SourceLocation> locations;
    std::vector<std::vector<LiveObject>> live;
    // For each `Require` node, by node: the C++ operation whose definedness
    // it states (MEM-063), for a reason to name. Nothing reads it to decide.
    std::vector<std::pair<std::uint32_t, std::string>> requirements = {};
    // Which implicit summary the program states, set where the compile
    // lowers a runtime definition (MEM-065, MEM-067).
    ImplicitSummary implicit = ImplicitSummary::None;
    // The implicit summary of each lvalue reference parameter, in parameter
    // order, set where `implicit` is (MEM-069).
    std::vector<ImplicitReference> references = {};
};

// One capability a verified function's `expects` states, as the bridge read
// it for the body it lowers (VERIFIED-036, VERIFIED-046): of the parameter at
// `parameter` among all the function's parameters, `readable` or `writable`,
// with a count or of one object, under a null test of it or not.
struct StatedResourceClause {
    std::uint32_t parameter = 0;
    bool writable = false;
    bool sized = false;
    bool nullable = false;

    friend bool operator==(const StatedResourceClause&, const StatedResourceClause&) = default;
};

// The resource contract a verified definition of the unit states, under the
// memory safety profile only, as the driver derives its summary from it
// (SPEC.md MEM-059). `definition` is where the definition names the function,
// which ties it to the runtime definition at the same place with the same
// identity. A statement, never evidence: whatever the summary says, the
// resource checker decides whether the body meets it and each call does.
//
// Each verified declaration of a function has a record of its own, and each
// carries the body of the one definition Clang resolves it to: a forward
// declaration's record names that definition's place here, not its own, so
// the records of one function agree on it (SPEC.md Annex D.1). Of a member
// function, static or not, and of a function with a reference parameter, only
// `definition` is recorded: no summary is derived of their contracts, and
// those of a non-static member and of a reference parameter are derived of
// the runtime definition (MEM-065, MEM-067, MEM-069).
struct StatedResourceContract {
    source::SourceLocation definition;
    // For each parameter, in order: whether it is a pointer, and, where it
    // is, the scalar type its pointee is, if the resource program models it.
    struct Parameter {
        bool pointer = false;
        std::optional<kernel::IntType> pointee;

        friend bool operator==(const Parameter&, const Parameter&) = default;
    };
    std::vector<Parameter> parameters;
    // The function returns a value, and it is a scalar the resource program
    // models (`result`), or it returns one it does not model.
    bool returns = false;
    std::optional<kernel::IntType> result;
    std::vector<StatedResourceClause> clauses;

    friend bool operator==(const StatedResourceContract&, const StatedResourceContract&) = default;
};

} // namespace cppl::clangbridge
