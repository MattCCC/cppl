#pragma once

#include "cppl/source/digest.hpp"
#include "cppl/source/profile.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::artifact {

// A verification interface: what one translation unit proved about the
// functions it defines, recorded so that another unit may use those contracts
// without their bodies (SPEC.md TUBOUND-002, RFC 0017).
//
// To every unit that reads one it is untrusted input. This component only
// writes the canonical text and reads it back strictly: a read establishes that
// the bytes are an intact, well-formed artifact of this format version, and
// nothing more. Whether the artifact was produced under the reader's
// configuration, whether its sources are unchanged, and whether the reader's
// own declaration states the contract recorded are separate checks, made by the
// driver and by the obligation layer, and every one of them must pass before a
// recorded contract is used (SPEC.md TUBOUND-004, TUBOUND-005, TRUST.md TCB-XTU-*).
//
// The text is line oriented. Every field is one token, with each byte outside
// printable ASCII, a space and `%` written as `%XX` in upper-case hex, so a
// path, a Clang USR or a version string with spaces in it is still one field
// and has exactly one spelling. A repeated item is written in the byte order of
// its line, which is what makes the text of a given content unique, and the
// last line is the SHA-256 of every byte before it.

inline constexpr std::string_view kMagic = "cppl-verification-interface";
// Version 2 records the models of code outside the program an entry rests on
// (`Model`), and version 3 the runtime validation sites (`RuntimeCheck`). A
// reader refuses an interface of an earlier version, which could not say
// whether a contract rested on either (SPEC.md TUBOUND-005).
//
// Version 4 binds every record to the implementation it describes (SPEC.md
// BIND-001 to BIND-008, RFC 0032 CLI-030): an entry names the native symbol
// that defines its function and, by digest, the object defining it; the
// interface names the object its unit compiled to, or the library it
// describes and every object that library was built from; and it names every
// record of another interface what it describes rests on, so a link can check
// that each one is bound to what it links. An interface of version 3 binds
// nothing, and is refused.
// An interface a compile under a memory safety profile writes also records
// the policy, the claim and the domain of its unit (SPEC.md MEM-053); one
// compiled under the ordinary rules records none of it.
// An interface of a unit that proved laws also carries their evidence, for the
// kernel of a unit stating one of them to check (SPEC.md TU-004, LAW-007), and
// names the laws it has no room for (SCHEMA-100); one of a unit that proved
// none carries nothing of it.
// Version 5 distinguishes validation expressions with the same presumed
// location and refinement, even across imports (RUNTIMECHECK-015).
// Version 6 includes the definitions Clang may coalesce across units, even
// where the final object omits an inlined copy (BIND-005, BIND-006).
inline constexpr std::uint32_t kFormatVersion = 6;

// Bounds on what a reader accepts and a writer produces. A reader never scans or
// allocates past them, whatever the input claims.
inline constexpr std::size_t kMaxBytes = std::size_t{64} << 20U;
inline constexpr std::size_t kMaxLineBytes = std::size_t{64} << 10U;
inline constexpr std::size_t kMaxEntries = std::size_t{1} << 16U;
inline constexpr std::size_t kMaxSources = std::size_t{1} << 16U;
inline constexpr std::size_t kMaxFlags = std::size_t{1} << 12U;
inline constexpr std::size_t kMaxEntryItems = std::size_t{1} << 14U;
inline constexpr std::size_t kMaxObjects = std::size_t{1} << 16U;
inline constexpr std::size_t kMaxDefinitions = std::size_t{1} << 16U;
inline constexpr std::size_t kMaxRelies = std::size_t{1} << 16U;
inline constexpr std::size_t kMaxSafetyItems = std::size_t{1} << 16U;
// The claims of laws, each counted once for every law that it is the claim of.
inline constexpr std::size_t kMaxLaws = std::size_t{1} << 14U;
// The evidence of all the laws of one interface together, before it is escaped
// (SPEC.md SCHEMA-100). An escaped byte is at most three, so a quarter of an
// interface is left for everything else that it holds.
inline constexpr std::size_t kMaxLawEvidenceBytes = std::size_t{16} << 20U;
static_assert(3 * kMaxLawEvidenceBytes <= kMaxBytes - (kMaxBytes / 4));
// The names of the laws that an interface leaves out, and of those among all of
// its laws that stand in a source file.
inline constexpr std::size_t kMaxOmittedLaws = std::size_t{1} << 16U;
inline constexpr std::size_t kMaxOwnLaws = kMaxLaws + kMaxOmittedLaws;

// What must be the same where an interface is produced and where it is used for
// a recorded contract to mean the same thing in both places (SPEC.md TUBOUND-005).
// The compiler version, the verification semantics version, the verifier
// semantics digest, the kernel, core, Clang, language and target are compared
// exactly, and a consumer names the first that differs. The digest of the
// compiler's executable is provenance, recorded so a record can be traced to the
// build that wrote it (TRUST.md TCB-VERSION-004) and never compared: two builds
// of one compiler version from the same semantic sources use each other's
// interfaces.
struct Configuration {
    std::string compiler;    // the CPPL compiler version
    source::Digest build;    // the SHA-256 of the compiler executable, for audit
    std::string semantics;   // the verification semantics version, declared by hand
    source::Digest verifier; // the verifier semantics digest, computed from its sources
    std::string kernel;      // kernel::kKernelVersion
    std::string core;        // kernel::kFormalCoreVersion
    std::string clang;       // the Clang that resolved C++ semantics
    std::string language;    // the selected -std, or `default`
    std::string target;      // the effective target triple
    // The options that can change C++ meaning, in command-line order.
    std::vector<std::string> flags;

    friend bool operator==(const Configuration&, const Configuration&) = default;
};

// A file the producing unit was preprocessed from, and its content then. A
// consumer refuses the interface when any of them has changed since (SPEC.md
// TUBOUND-005), which is what makes an interface older than its unit stale.
struct SourceFile {
    std::string path; // absolute
    source::Digest digest;

    friend bool operator==(const SourceFile&, const SourceFile&) = default;
};

// A trusted law a recorded contract rests on, as the producing unit's trust
// report names it (SPEC.md TUBOUND-006).
struct Premise {
    source::Digest identity;
    std::string name;
    std::string file;
    std::uint32_t line = 0;

    friend bool operator==(const Premise&, const Premise&) = default;
};

// A trusted model a recorded contract rests on that is not a law of the
// program: what the producing compiler takes code outside the program, such as
// the standard library the program runs with, to do, which nothing verified
// (SPEC.md TUBOUND-006, STDMODEL-018). The format knows nothing of what is
// modeled: the identity is the producing compiler's, and the name is what a
// report shows. Like a premise, it is carried and reported by every unit whose
// claims rest on the entry, never re-affirmed.
struct Model {
    source::Digest identity;
    std::string name;

    friend bool operator==(const Model&, const Model&) = default;
};

// An unsafe block a recorded contract rests on (SPEC.md TUBOUND-006).
struct UnsafeBlock {
    std::string file;
    std::uint32_t line = 0;
    std::uint32_t column = 0;

    friend bool operator==(const UnsafeBlock&, const UnsafeBlock&) = default;
};

// A runtime validation site a recorded contract rests on: a validation
// expression, `validate<R>(e)`, in a verified body, whose success the proof
// took the fact that a value satisfies R from (SPEC.md RUNTIMECHECK-011,
// RUNTIMECHECK-015). Its identity is where it is and what it tests; the
// predicate is recorded only to be shown.
struct RuntimeCheck {
    std::string file;
    std::uint32_t line = 0;
    std::uint32_t column = 0;
    std::string refinement;
    std::string predicate;
    std::string owner;      // Clang USR of the body that contains this test
    std::size_t offset = 0; // physical probe offset in that unit's analysis buffer

    friend bool operator==(const RuntimeCheck&, const RuntimeCheck&) = default;
};

// A contract another interface recorded that a recorded contract rests on,
// directly or through what it calls: the callable, and the identity of the
// entry that recorded it (SPEC.md TUBOUND-006, TUBOUND-008).
struct Dependency {
    std::string symbol;
    source::Digest entry;

    friend bool operator==(const Dependency&, const Dependency&) = default;
};

enum class Correctness : std::uint8_t {
    Total,   // established, and so is the function's termination
    Partial, // holds if the function returns (SPEC.md CORRECT-006)
};

// One contract the producing unit proved, and what its proof rests on, each
// kind of dependency apart: trusted laws, library models, unsafe code, runtime
// validation and contracts of further units are different premises and are
// reported as such wherever the contract is used (SPEC.md TUBOUND-002,
// TUBOUND-006, RUNTIMECHECK-015).
struct Entry {
    // Clang's USR for the function: its qualified declaration, overload,
    // parameter types, qualifiers and template arguments (SPEC.md TUBOUND-004).
    std::string symbol;
    std::string name; // the qualified name, for diagnostics
    // The canonical identity of the contract statement, as the obligation layer
    // builds it from a declaration. A consumer rebuilds it from its own.
    source::Digest statement;
    // The statement as the producer described it. Diagnostics only: nothing
    // is ever read back out of it.
    std::string contract;
    Correctness correctness = Correctness::Partial;
    // The symbol that defines the function in a native object, as Clang
    // mangles it for the target, and the object that defines it, by digest:
    // one of the interface's `objects` (SPEC.md BIND-001). A link relies on
    // the record only where it links that object, or a library bound to it,
    // and it defines this symbol there (BIND-004). The symbol is part of the
    // record's identity, since a call is linked by it (BIND-003); the object is
    // not, since a link checks it anew and a caller never does.
    std::string linkage;
    source::Digest object;
    // Whether the library the record is bound to exports its symbol. A shared
    // library's record of a function it defines and does not export is kept,
    // marked so: only the library's own code calls the function, and another
    // unit relies on the record only through records of the library resting on
    // it (SPEC.md BIND-002). Every record of an object or an archive is
    // exported. Like the object, it is not part of the record's identity.
    bool exported = true;
    std::vector<Premise> premises;
    std::vector<Model> models;
    std::vector<UnsafeBlock> unsafe;
    std::vector<RuntimeCheck> runtime;
    std::vector<Dependency> depends;

    friend bool operator==(const Entry&, const Entry&) = default;
};

// A law the producing unit proved, with the evidence its kernel accepted (SPEC.md
// TU-004, LAW-007).
//
// Unlike an entry, it is no result to rely on: a unit stating the same law puts
// the evidence to its own kernel, and the law is proven there by that check or
// not at all. So nothing here says what the law states, and nothing about where
// it came from has to be trusted or reported. A proof that supposes trusted laws
// holds each as a premise, and proves the law only where the reader supposes it
// too, as a trusted law of its own (TRUSTED-002).
struct LawRecord {
    // The identity of what the law states, by content: its proposition and every
    // definition it depends on (portable_question). A reader computes it of its
    // own law.
    source::Digest statement;
    std::string name; // as the producing unit declares it, for a person to find it by
    // The evidence, as write_portable writes it. Untrusted text to any reader.
    std::string evidence;
    // The other laws that this is the claim of: the certificate of a
    // mathematical law does not say whose it is, so two laws may have one
    // (SPEC.md SCHEMA-100). Like `name`, each only says for which law the claim
    // is asked, never what the claim states.
    std::vector<std::string> aliases = {};

    friend bool operator==(const LawRecord&, const LawRecord&) = default;
};

// Whether `record` is the claim of a law of this name.
[[nodiscard]] bool claim_of(const LawRecord& record, std::string_view name);

// A claim to record for one law: `name` is the name of the record or another.
struct NamedLaw {
    const LawRecord* record = nullptr;
    std::string_view name;
};

// Adds the claims of `group` to `laws`, all of them or none, and says whether
// `laws` has them now. One whose statement is there already is not added again,
// and the record that is there gets the name. They are left out where `laws`
// would be more than an interface records (SPEC.md SCHEMA-100), or where one of
// them has no evidence. The claim of two laws counts for both.
[[nodiscard]] bool record_laws(std::vector<LawRecord>& laws, const std::vector<NamedLaw>& group);

// What a refusal or a warning says of what an interface records of laws.
[[nodiscard]] std::string law_bounds();

// A native file evidence is bound to: its SHA-256, which is what a link
// compares, and its name when the binding was made, which is provenance only
// (SPEC.md BIND-001, BIND-002). A library's member is named by its path on the
// command that built the library.
struct BoundFile {
    source::Digest digest;
    std::string path;

    friend bool operator==(const BoundFile&, const BoundFile&) = default;
};

// What a compile under a memory safety profile decided of its unit (SPEC.md
// MEM-053, RFC 0031 MSP-042, MSP-043): the policy, the claim and the domain it
// covers, and what the claim rests on beyond the baseline. A reader judges an
// interface it imports by these, never by what the importing unit assumes. A
// Rejected claim writes no interface (MEM-042), so none is recorded.
enum class SafetyOutcome : std::uint8_t { Checked, Conditional, Unchecked };

enum class SafetyScope : std::uint8_t { Modular, Executable, SharedLibrary };

// A program-specific dependency, as cppl/driver/memory_safety.hpp classifies
// it; a checked library summary is no dependency, and behavior nothing models
// writes no interface.
enum class SafetyAssumption : std::uint8_t { UnsafeCode, TrustedLaw, TrustedMemoryLaw, LibraryModel, ImportedContract };

// A runtime-bearing definition of the domain and its outcome. `symbol` is
// Clang's USR, the identity; `name` is for a report. An external one is an
// entry point another unit may call.
struct SafetyDefinition {
    SafetyOutcome outcome = SafetyOutcome::Unchecked;
    bool external = false;
    std::string symbol;
    std::string name;

    friend bool operator==(const SafetyDefinition&, const SafetyDefinition&) = default;
};

// A dependency the claim rests on, or the domain declares, beyond the baseline:
// its kind, and what it is as the report names it.
struct SafetyDependency {
    SafetyAssumption kind = SafetyAssumption::UnsafeCode;
    std::string subject;

    friend bool operator==(const SafetyDependency&, const SafetyDependency&) = default;
};

struct MemorySafetyRecord {
    // Never `Ordinary`: an ordinary compile records no section at all.
    source::MemoryProfile policy = source::MemoryProfile::MemorySafe;
    SafetyOutcome claim = SafetyOutcome::Checked;
    SafetyScope scope = SafetyScope::Modular;
    std::uint32_t baseline = 0; // the version of the baseline the claim names
    std::vector<SafetyDefinition> definitions;
    std::vector<SafetyDependency> assumes;

    friend bool operator==(const MemorySafetyRecord&, const MemorySafetyRecord&) = default;
};

// Native symbol to the meaning of its definition. A missing digest
// records a definition whose agreement with another cannot be checked.
using Definitions = std::map<std::string, std::optional<source::Digest>>;

struct Interface {
    Configuration configuration;
    std::string unit; // the producing unit's main input, absolute; a library's path for a library
    // The library the interface describes, as the native toolchain built it,
    // when it describes one (SPEC.md BIND-002). Absent for one unit's interface.
    std::optional<BoundFile> library;
    // The object one unit compiled to, exactly one; or every object a library
    // was built from (SPEC.md BIND-001, BIND-002). Every entry's `object` is one
    // of them.
    std::vector<BoundFile> objects;
    Definitions definitions;
    // Every record of another interface a claim of the unit, or of a unit of
    // the library, rests on, directly or through the records it rests on: what
    // a link of what this interface describes must bind too (SPEC.md BIND-004).
    std::vector<Dependency> relies;
    // The memory safety profile the unit was compiled under and what it
    // claimed; absent for a unit compiled under the ordinary rules (SPEC.md
    // MEM-053).
    std::optional<MemorySafetyRecord> memory_safety;
    std::vector<SourceFile> sources;
    std::vector<Entry> entries;
    // The laws the unit, or the units of the library, proved outright. They bind
    // no object and no link relies on them.
    std::vector<LawRecord> laws;
    // The names of those of which `laws` has no room for every claim (SPEC.md
    // SCHEMA-100). They are only shown, to say why another unit is refused such
    // a law, and decide nothing.
    std::vector<std::string> omitted;
    // The names of those, recorded or left out, that stand in the source file
    // of the unit, or of a unit of the library, and not in a header. A library
    // records them before the others and warns where it has no room for one
    // (SPEC.md SCHEMA-100). They decide nothing else.
    std::vector<std::string> own;

    friend bool operator==(const Interface&, const Interface&) = default;
};

// The verification-result identity of one entry by meaning (SPEC.md
// TUBOUND-009): the callable, the native symbol defining it, the statement
// identity, whether it is total, and by identity every trusted law, model,
// unsafe block, runtime validation site and contract of another unit it rests
// on, each once. Two entries share it exactly when a caller may conclude the
// same from either. The name, the contract's description, the names and
// locations a law or model is reported with and the predicate a runtime check
// established are provenance and do not enter, so rewording one changes no
// dependent record; nor does the object the record is bound to, which a link
// checks anew (SPEC.md BIND-004).
[[nodiscard]] source::Digest identify(const Entry& entry);

// The canonical text. Repeated items are put in canonical order and exact
// duplicates dropped; an empty field, two sources at one path with different
// content, two entries for one symbol, a unit's interface that does not name
// exactly one object, an entry whose object the interface does not name, a
// memory safety record whose claim is stronger than its parts, a law recorded
// twice or without evidence, or a result past the bounds above is an error,
// because it could not be read back as written.
[[nodiscard]] std::expected<std::string, std::string> serialize(const Interface& recorded);

struct ParseError {
    std::string reason;
    std::size_t line = 0; // 1-based, 0 when the failure is not one line's
};

// A text read from an interface, as a report or a diagnostic shows it:
// printable ASCII as itself, and every other byte and `%` as `%XX`. A name
// decoded from a hostile interface may hold any byte, and shown raw, a newline
// in it could forge a line of the report that shows it (SPEC.md TUBOUND-005,
// TRUST.md TCB-XTU-007).
[[nodiscard]] std::string displayed(std::string_view text);

// Reads an interface. Anything that is not exactly the canonical text of some
// interface of this format version is refused with the reason: a different
// magic or version, a size or line past the bounds, a checksum that does not
// match, a missing, unknown, repeated or misplaced field, an out-of-order or
// duplicated item, a non-canonical token or number, a status other than
// `proven`, a unit's interface that does not name exactly one object, an
// entry bound to an object the interface does not name, and a memory safety
// record whose claim is stronger than its parts (SPEC.md MEM-053).
[[nodiscard]] std::expected<Interface, ParseError> parse(std::string_view text);

} // namespace cppl::artifact
