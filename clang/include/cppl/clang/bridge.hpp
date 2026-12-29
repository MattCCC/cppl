#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/profile.hpp"
#include "cppl/source/projection.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <vector>

namespace cppl::clangbridge {

// Which declarations the bridge should describe in full.
//
// A preprocessed translation unit contains every declaration of every header it
// included. CPPL only needs the declarations its formal layer refers to, so the
// caller names them: by the generated specification-function prefix, and by the
// physical analysis-buffer offset of declarations the frontend marked.
struct Selection {
    std::string specification_prefix;
    std::vector<std::size_t> offsets;
    std::vector<std::size_t> verified_offsets;
    // Of `offsets`, the functions stating the propositions of the unit's Laws.
    std::vector<std::size_t> law_offsets = {};
    struct PropositionProbe {
        std::string name;
        source::ProjectionShape shape;

        // The clause probe whose proposition this one states. A memory
        // capability is attributed through it, because the capability
        // constrains the function that clause belongs to.
        std::string owner;
    };
    std::vector<PropositionProbe> proposition_probes;

    // The loop invariants that state an implication, an equivalence, or a
    // conjunction or disjunction of them, by the name of the local each is
    // projected into, with its form. Every other invariant is a C++ condition.
    struct InvariantForm {
        std::string name;
        source::ProjectionShape shape;
    };
    std::vector<InvariantForm> invariant_forms;

    // Which verified function each contract clause probe belongs to, by the
    // analysis offset of that function's declaration. A memory capability a
    // clause states constrains that function's body and no other
    // (SPEC.md VERIFIED-043).
    struct ClauseOwner {
        std::string probe;
        std::size_t function_offset = 0;
        bool operator==(const ClauseOwner&) const = default;
    };
    std::vector<ClauseOwner> clause_owners;

    // The same for every function that states a part of the contract: a clause,
    // its proposition where that is no plain condition, the measure, and the
    // memberships of the parameters and the result. What one names, the
    // contract names.
    std::vector<ClauseOwner> contract_probes = {};
    // The probes among them that state a precondition as a plain condition, by
    // their own names, and the names of those that restate only the parameters
    // up to one. A precondition may state that two parameters are different
    // objects, which every other probe restating the whole list then restates
    // as well (SPEC.md STORAGE-012).
    std::vector<ClauseOwner> precondition_probes = {};
    std::vector<std::string> prefix_probes = {};
    // The probes among them that state a postcondition as a plain condition: a
    // dereference in one reads what the function leaves in the object a pointer
    // parameter designates (SPEC.md STORAGE-013).
    std::vector<std::string> postcondition_probes = {};

    // The refinement types declared in this unit (SPEC.md 17). Clang resolves
    // their aliases like any other, so the bridge needs the names to tell a
    // refinement apart from an ordinary alias to the same base type.
    struct Refinement {
        std::string name;
        std::string probe; // the generated function stating its predicate
        std::size_t index_count = 0;
        std::size_t alias_offset = 0;
        std::size_t predicate_offset = 0;
        std::vector<std::size_t> validation_calls = {};
    };
    std::vector<Refinement> refinements;

    // Every run of the analysis text the program run lacks, as ascending
    // offsets of that text. Nothing ordinary C++ there names may be a template
    // whose instantiation could change what the rest of the unit means
    // (SPEC.md ERASE-019). Empty for a text that is a program as written.
    std::vector<source::ByteSpan> proof_only;

    // The clause probes of the verified functions this unit defines. Each
    // restates its function's parameters and return type, which the definition
    // standing before it has completed already, so the restatement completes
    // nothing the program run does not. A declaration completes none of them.
    std::vector<std::string> defined_clause_probes;

    // The functions of other units a verification interface records, each by the
    // name the unit that verified it gave it (`Function::usr`), with the first
    // unsafe block its contract rests on, or nothing where it rests on none. A
    // call to one that rests on such a block may change whatever unsafe code
    // reaches, and so may one to a function no interface records (TRUST.md
    // TCB-UNSAFE-004).
    struct RecordedFunction {
        std::string usr;
        std::optional<source::SourceLocation> unsafe;
    };
    std::vector<RecordedFunction> recorded_functions = {};

    // The declarations of the verified functions whose return type C++ deduces,
    // by their offsets in the analysis text (SPEC.md VERIFIED-009).
    std::vector<std::size_t> deduced_offsets = {};
    // Definitions explicitly marked pure. A guard on any declaration
    // prevents unconditional expansion, including for constexpr calls.
    std::vector<std::size_t> pure_offsets = {};
};

// `wchar_t` as Clang resolves it for the target and the arguments: its width
// and whether it is signed, which the target decides and libclang does not
// report of the type itself.
struct WideCharacter {
    std::uint16_t width = 0;
    bool is_signed = false;
};

// Whether the driver compiles `float` and `double` as IEC 559 binary32 and
// binary64, evaluated with no excess precision and no contraction, under no
// option or pragma that relaxes IEEE 754 (SPEC.md FLOAT-004), and why not
// where it does not. Unestablished, nothing floating is modeled.
struct FloatingTarget {
    bool modeled = false;
    std::string refusal = "the floating-point semantics the program is compiled with were not established "
                          "(SPEC.md FLOAT-004)";
};

// A function an erased-runtime ABI scan looks for: the name the verifying
// parse gave it and the symbol it is linked as. The scan is another parse,
// which does not name declarations as the first did, so a definition is the
// one meant where it is linked as that symbol (SPEC.md BIND-001).
struct AbiSymbol {
    std::string symbol;
    std::string linkage;
};

struct ParseRequest {
    std::string path;
    std::vector<std::string> arguments;
    Selection selection;
    std::optional<std::string> content;
    bool recover_bindings = false;
    bool recover_contract_types = false;
    // What the Clang driver resolves `wchar_t` to for the same arguments. A
    // `wchar_t` value is modeled only where it is given and the analysis gives
    // the type the same width; otherwise it is refused.
    std::optional<WideCharacter> wide_character;
    // The width of `int` for the same arguments, or 0 where the driver does not
    // say; a computation in a promoted type no operand shows is modeled only
    // where it is given (SPEC.md ARITH-013).
    std::uint16_t int_width = 0;
    // What the driver compiles `float` and `double` as, for the same
    // arguments; a floating value is modeled only where it says they are
    // modeled exactly.
    FloatingTarget floating;
    // The memory safety profile the unit is compiled under (RFC 0031). Under
    // `Ordinary`, every build that names none, nothing is computed for it.
    source::MemoryProfile profile = source::MemoryProfile::Ordinary;
    // The unit is Objective-C++: every Objective-C construct, and every value
    // and type that is or holds an Objective-C object, block or selector, in a
    // selected declaration is refused by name (RFC 0032 CLI-012, CLI-016,
    // CLI-017). A C++ unit has none of either to look for.
    bool objective_c = false;
    // Independent erased-runtime ABI scan, not a verification or body-lowering
    // request. Nonempty: enumerate exactly these concrete external symbols.
    std::vector<AbiSymbol> abi_symbols = {};

    // A name lookup pass for validate<R>. Offsets refer to this request's
    // physical analysis buffer, before any #line remapping.
    struct ValidationLookup {
        std::size_t type_use;
        std::size_t alias_declaration;
        std::size_t function_use;
        std::size_t function_declaration;
        std::string refinement;
        source::SourceLocation location;
    };
    std::vector<ValidationLookup> validation_lookups = {};
};

// Parses with Clang and returns the resolved semantic facts.
//
// An error result means the bridge itself could not run. A translation unit
// that Clang rejected is returned normally, with has_errors set and Clang's
// diagnostics attached: those are the user's C++ errors, not bridge failures.
// Such a unit describes no declarations.
[[nodiscard]] std::expected<TranslationUnit, std::string> parse(const ParseRequest& request);

// The libclang version backing this build, for trust reporting.
[[nodiscard]] std::string clang_version();

} // namespace cppl::clangbridge
