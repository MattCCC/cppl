#pragma once

#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/source/location.hpp"

#include <cstdint>
#include <string>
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

struct ResourceProgram {
    resource::Function program;
    // For each node of `program`, in node order: where the operation stands,
    // and the automatic objects live as control reaches it, the first
    // declared first. A certificate producer starts from these; a checker
    // reads neither.
    std::vector<source::SourceLocation> locations;
    std::vector<std::vector<LiveObject>> live;
};

} // namespace cppl::clangbridge
