#pragma once

// The runtime-bearing definitions of one translation unit, as the memory safety
// profile's compilation domain counts them (RFC 0031 MSP-041, SPEC.md MEM-036).
//
// A compilation-domain claim covers every definition a unit emits or analyzes
// as a definition, whether or not anything reaches it, together with the
// initialization and teardown of its variables of static and thread storage
// duration. Clang decides what each declaration is; this scan decides only
// which of them can make code run, and it decides that conservatively: a
// declaration it cannot classify is listed, never passed over.
//
// What it does not list are the definitions only a listed one can bring into
// the program: an inline function or an implicit instantiation is emitted only
// where emitted code refers to it, and an implicit special member only where
// one is used. Every function definition the unit's own files write is listed,
// and so is every initializer that refers to a function, so nothing unlisted
// is emitted unless a listed definition brings it in. A checker that accepts a
// listed definition takes on the definitions it brings in (MSP-002).

#include "cppl/clang/resource_program.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/source/location.hpp"

#include <cstdint>
#include <expected>
#include <functional>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::clangbridge {

// Why a declaration is in the runtime domain.
enum class RuntimeDefinitionKind : std::uint8_t {
    // A function, member function, constructor, destructor or conversion
    // function with a body.
    Function,
    // A variable of static or thread storage duration whose initialization or
    // destruction may run code, or that holds a way to reach code.
    StaticStorage,
    // `template ...;`, which emits the definitions it instantiates.
    ExplicitInstantiation,
    // A namespace-scope `asm` declaration.
    FileScopeAssembly,
    // A declaration whose kind the scan does not know.
    Unclassified,
};

struct RuntimeDefinition {
    RuntimeDefinitionKind kind = RuntimeDefinitionKind::Function;
    std::string name;   // qualified, as Clang names it
    std::string symbol; // Clang's USR, empty for an unnamed declaration
    source::SourceLocation location;
    // Why the declaration can make code run, said of it: "its initializer calls
    // 'make'".
    std::string reason;
    // Declared in a system header (included with `-isystem` or from the
    // toolchain), as opposed to a file of the program.
    bool system_header = false;
    // A function of external linkage: an entry point another unit or a
    // foreign caller may call (MSP-042).
    bool external = false;
    // The function `main` of the global namespace, where an executable starts.
    bool main = false;
    // Declared `unsafe` (SPEC.md UNSAFE-001), on this or another of its
    // declarations: its body is a declared boundary (MSP-025).
    bool unsafe = false;
    // The unsafe blocks written within the definition, where each begins
    // (SPEC.md 26).
    std::vector<source::SourceLocation> unsafe_blocks;
    // A proposed program lowered from this exact runtime definition, never a
    // checked verdict. Only populated for the standalone certificate slice.
    std::optional<ResourceProgram> resource_program = std::nullopt;
    // Where that program may iterate, the loops of its verified definition
    // whose termination the ordinary verification proved, which its admission
    // rests on (SPEC.md MEM-060).
    std::vector<source::SourceLocation> terminating_loops = {};
};

// Possible boundaries observed in the runtime syntax. Never used to infer
// that a call executes, is pure, or supplies a fact (SPEC: FFI-001, FFI-002).
enum class BoundaryKind : std::uint8_t {
    ExternalCall,
    IndirectCall,
    DynamicCall,
    ObjectiveCMessage,
    Assembly,
    NativeEntry
};
[[nodiscard]] std::string_view describe(BoundaryKind kind);

// What the ordinary verification of the same compilation established of one
// verified definition's loops (SPEC.md MEM-060): the position of the name of
// the definition it verified, and the position of each loop statement of that
// body whose termination the kernel proved; or, where it established none,
// why. Nothing here is a verdict of the resource checker: it decides only
// whether a modeled program that may iterate is given to it.
struct TerminationEvidence {
    std::string name;
    source::SourceLocation definition;
    std::vector<source::SourceLocation> loops;
    std::string refusal;
};
// By semantic identity (USR).
using TerminationEvidences = std::map<std::string, TerminationEvidence, std::less<>>;

struct RuntimeBoundary {
    BoundaryKind kind;
    source::SourceLocation location;
    std::string name;
    std::string symbol;
};

struct RuntimeDomainRequest {
    // A preprocessed unit: the runtime program of a unit with C++L in it, or
    // the preprocessed text of one without. Read as `language`, preprocessed
    // text, so locations are those its line markers name.
    std::string path;
    // `c++-cpp-output` or `objective-c++-cpp-output`.
    std::string language = "c++-cpp-output";
    // The build's options, as the analysis is given them.
    std::vector<std::string> arguments;
    // Where each `unsafe` function declaration of the unit names its function,
    // and where each outermost unsafe block begins, as recognition found them.
    std::vector<source::SourceLocation> unsafe_functions;
    std::vector<source::SourceLocation> unsafe_blocks;
    // Only the driver that will compile these exact erased bytes enables this.
    bool certify_runtime = false;
    // The summaries the driver derived from the resource contracts the unit's
    // verified definitions state, by semantic identity (USR), given to the
    // lowering of each certified definition so that pointer parameters and
    // calls passing pointers are lowered (SPEC.md MEM-059). The gate, not the
    // lowering, decides whether a definition is the one a summary is stated of.
    std::map<std::string, resource::Summary, std::less<>> resource_summaries;
    // What the ordinary verification established of the loops of the unit's
    // verified definitions, given to the admission of each certified one: a
    // modeled program that may iterate is admitted only where each loop
    // statement of its definition is one these name (SPEC.md MEM-060).
    TerminationEvidences terminating_loops;
    bool observe_boundaries = false;
};

struct RuntimeDomain {
    // In the order the unit declares them.
    std::vector<RuntimeDefinition> definitions;
    // Clang's errors. Where there is one, the unit was not analyzed in full and
    // the list above is not complete.
    std::vector<std::string> errors;
    // Target actually selected by libclang and content of its main file.
    // Empty values cannot authenticate a compile-local resource judgment.
    std::string target = {};
    std::string runtime_digest = {};
    std::vector<RuntimeBoundary> boundaries = {};
    bool truncated = false;
};

// Lists the runtime-bearing definitions of a unit. An error result means the
// scan itself could not run.
[[nodiscard]] std::expected<RuntimeDomain, std::string> scan_runtime_domain(const RuntimeDomainRequest& request);

} // namespace cppl::clangbridge
