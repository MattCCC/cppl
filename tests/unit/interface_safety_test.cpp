// The memory safety section of a verification interface (SPEC.md MEM-053;
// RFC 0031 MSP-042, MSP-043).
//
// A compile under a memory safety profile records in its interface the
// policy, the claim and the domain of its unit, for every reader to judge it
// by. The reader treats the section as it treats the rest of an interface:
// exactly the canonical text is accepted, anything unknown, repeated or out of
// place is refused, and so is a claim stronger than its parts, however the
// text came to say it.

#include "cppl/artifact/interface.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/profile.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>

namespace {

namespace artifact = cppl::artifact;
using artifact::SafetyAssumption;
using artifact::SafetyOutcome;
using artifact::SafetyScope;
using cppl::source::hash_bytes;
using cppl::source::MemoryProfile;

constexpr std::string_view kReadCell = "c:@F@read_cell#*1I#I#";
constexpr std::string_view kHelper = "c:@F@helper#";

// The record of a modular compile under memory-safe: an unsafe entry point,
// a helper, an unsafe block and a trusted law.
artifact::MemorySafetyRecord record() {
    artifact::MemorySafetyRecord safety;
    safety.policy = MemoryProfile::MemorySafe;
    safety.claim = SafetyOutcome::Unchecked;
    safety.scope = SafetyScope::Modular;
    safety.baseline = 1;
    safety.definitions = {{SafetyOutcome::Unchecked, true, std::string(kReadCell), "read_cell"},
                          {SafetyOutcome::Checked, false, std::string(kHelper), "helper"}};
    safety.assumes = {{SafetyAssumption::UnsafeCode, "the unsafe block (/work/src/cells.cpp:9)"},
                      {SafetyAssumption::TrustedLaw, "the trusted law 'adding_zero' (/work/src/cells.cpp:3)"}};
    return safety;
}

artifact::Interface sample(std::optional<artifact::MemorySafetyRecord> safety = record()) {
    artifact::Interface recorded;
    recorded.configuration.compiler = "0.0.1";
    recorded.configuration.build = hash_bytes("the compiler");
    recorded.configuration.semantics = "cppl-verification-3";
    recorded.configuration.verifier = hash_bytes("the verifier sources");
    recorded.configuration.kernel = "cppl-kernel-0.7.0";
    recorded.configuration.core = "cppl-core-0.7.0";
    recorded.configuration.clang = "clang version 22.1.8";
    recorded.configuration.language = "c++20";
    recorded.configuration.target = "x86_64-unknown-linux-gnu";
    recorded.unit = "/work/src/cells.cpp";
    recorded.objects = {{hash_bytes("the object"), "/work/build/cells.o"}};
    recorded.sources = {{"/work/src/cells.cpp", hash_bytes("source")}};
    recorded.memory_safety = std::move(safety);
    return recorded;
}

bool written(const artifact::MemorySafetyRecord& safety) {
    return artifact::serialize(sample(safety)).has_value();
}

std::string text_of(const artifact::Interface& recorded) {
    const std::expected<std::string, std::string> text = artifact::serialize(recorded);
    if (!text) {
        cppl::testing::fail(__FILE__, __LINE__, "serialize refused a valid interface: " + text.error());
    }
    return *text;
}

// The text with its checksum recomputed, as an edit that knows the format
// would leave it: what is left for the reader to refuse is the edit.
std::string resealed(std::string_view body) {
    return std::string(body) + "checksum " + hash_bytes(body).to_hex() + "\n";
}

std::string body_of(const std::string& text) {
    return text.substr(0, text.rfind("checksum "));
}

std::string replaced(std::string text, std::string_view from, std::string_view to) {
    const std::size_t at = text.find(from);
    if (at == std::string::npos) {
        cppl::testing::fail(__FILE__, __LINE__, "the sample has no '" + std::string(from) + "'");
    }
    text.replace(at, from.size(), to);
    return text;
}

void expect_refused(const std::string& text, std::string_view reason) {
    const std::expected<artifact::Interface, artifact::ParseError> read = artifact::parse(text);
    if (read) {
        cppl::testing::fail(__FILE__, __LINE__,
                            "accepted an interface that should be refused for: " + std::string(reason));
    }
    if (read.error().reason.find(reason) == std::string::npos) {
        cppl::testing::fail(__FILE__, __LINE__,
                            "refused for '" + read.error().reason + "', expected '" + std::string(reason) + "'");
    }
}

const std::string kSection = "profile memory-safe\nclaim unchecked\nscope modular\nbaseline 1\n";
const std::string kHelperLine = "definition c:@F@helper# checked internal helper\n";
const std::string kReadCellLine = "definition c:@F@read_cell#*1I#I# unchecked external read_cell\n";
const std::string kTrustedLine = "assumes trusted-law the%20trusted%20law%20'adding_zero'%20(/work/src/cells.cpp:3)\n";
const std::string kUnsafeLine = "assumes unsafe-code the%20unsafe%20block%20(/work/src/cells.cpp:9)\n";

} // namespace

// SPEC: MEM-053
CPPL_TEST(a_profile_record_reads_back_as_written_between_the_binding_and_the_sources) {
    const std::string text = text_of(sample());
    const auto read = artifact::parse(text);
    CPPL_CHECK(read.has_value());
    // Definitions come back ordered by symbol, dependencies by their lines.
    artifact::MemorySafetyRecord expected = record();
    std::swap(expected.definitions[0], expected.definitions[1]);
    std::swap(expected.assumes[0], expected.assumes[1]);
    CPPL_CHECK(*read == sample(expected));
    CPPL_CHECK_EQ(text_of(*read), text);
    const std::string object_line = "object " + hash_bytes("the object").to_hex() + " /work/build/cells.o\n";
    CPPL_CHECK(text.find(object_line + kSection + kHelperLine + kReadCellLine + kTrustedLine + kUnsafeLine +
                         "source ") != std::string::npos);
}

// SPEC: MEM-053
CPPL_TEST(an_ordinary_compile_records_no_section_and_none_may_say_ordinary) {
    const std::string body = body_of(text_of(sample(std::nullopt)));
    CPPL_CHECK(body.find("profile ") == std::string::npos);
    const auto read = artifact::parse(resealed(body));
    CPPL_CHECK(read.has_value());
    CPPL_CHECK(*read == sample(std::nullopt));
    const std::string source_line = "source " + hash_bytes("source").to_hex();
    expect_refused(resealed(replaced(body, source_line,
                                     "profile ordinary\nclaim checked\nscope modular\nbaseline 1\n" + source_line)),
                   "'ordinary', which is no memory safety policy");
    artifact::MemorySafetyRecord ordinary = record();
    ordinary.policy = MemoryProfile::Ordinary;
    CPPL_CHECK(!written(ordinary));
}

// SPEC: MEM-053
CPPL_TEST(unknown_missing_repeated_and_misplaced_fields_of_the_section_are_refused) {
    const std::string body = body_of(text_of(sample()));
    CPPL_CHECK(artifact::parse(resealed(body)).has_value());
    expect_refused(resealed(replaced(body, "profile memory-safe\n", "profile memory-safer\n")),
                   "which is no memory safety policy");
    expect_refused(resealed(replaced(body, "claim unchecked", "claim rejected")), "which is no claim");
    expect_refused(resealed(replaced(body, "scope modular", "scope everywhere")), "which is no scope");
    expect_refused(resealed(replaced(body, "baseline 1", "baseline 0")), "malformed number");
    expect_refused(resealed(replaced(body, "baseline 1", "baseline 01")), "malformed number");
    expect_refused(resealed(replaced(body, "claim unchecked\n", "")), "where 'claim' was expected");
    expect_refused(resealed(replaced(body, "baseline 1\n", "")), "where 'baseline' was expected");
    expect_refused(resealed(replaced(body, "claim unchecked\n", "claim unchecked\nclaim unchecked\n")),
                   "where 'scope' was expected");
    expect_refused(resealed(replaced(body, "baseline 1\n", "baseline 1\nsurprise field\n")),
                   "where an entry or the checksum was expected");
    expect_refused(resealed(replaced(body, " unchecked external ", " unchecked global ")), "which is no linkage");
    expect_refused(resealed(replaced(body, "assumes trusted-law ", "assumes magic ")),
                   "which is no kind of dependency");
    expect_refused(resealed(replaced(body, " checked internal helper", " checked internal")), "has 3 fields, not 4");
    expect_refused(resealed(replaced(body, kHelperLine + kReadCellLine, kReadCellLine + kHelperLine)),
                   "runtime-bearing definitions are not in canonical order");
    expect_refused(resealed(replaced(body, kHelperLine, kHelperLine + kHelperLine)),
                   "runtime-bearing definitions are not in canonical order");
    expect_refused(resealed(replaced(body, kTrustedLine + kUnsafeLine, kUnsafeLine + kTrustedLine)),
                   "dependencies are not in canonical order");
    expect_refused(resealed(replaced(body, kTrustedLine, kTrustedLine + kTrustedLine)),
                   "dependencies are not in canonical order");
    // Out of its place, it is a field the reader did not expect there.
    const std::string source_line = "source " + hash_bytes("source").to_hex() + " /work/src/cells.cpp\n";
    const std::string section = kSection + kHelperLine + kReadCellLine + kTrustedLine + kUnsafeLine;
    expect_refused(resealed(replaced(body, section + source_line, source_line + section)),
                   "where an entry or the checksum was expected");
    expect_refused(resealed(replaced(body, kTrustedLine, kTrustedLine + kHelperLine)),
                   "where an entry or the checksum was expected");
}

// SPEC: MEM-041, MEM-043, MEM-053
CPPL_TEST(a_claim_stronger_than_its_parts_is_neither_written_nor_read) {
    const std::string body = body_of(text_of(sample()));
    // Stronger than a definition's outcome.
    expect_refused(resealed(replaced(body, "claim unchecked", "claim conditional")),
                   "stronger than the outcome of 'read_cell'");
    artifact::MemorySafetyRecord safety = record();
    safety.claim = SafetyOutcome::Conditional;
    CPPL_CHECK(!written(safety));

    // Checked with an open entry point, which only an executable closes.
    safety = record();
    safety.definitions.front().outcome = SafetyOutcome::Checked;
    safety.claim = SafetyOutcome::Conditional;
    const std::string conditional = body_of(text_of(sample(safety)));
    expect_refused(resealed(replaced(conditional, "claim conditional", "claim checked")), "is an open entry point");
    safety.claim = SafetyOutcome::Checked;
    CPPL_CHECK(!written(safety));
    safety.scope = SafetyScope::Executable;
    CPPL_CHECK(artifact::parse(text_of(sample(safety))).has_value());
    safety.scope = SafetyScope::SharedLibrary;
    CPPL_CHECK(!written(safety));

    // Under memory-safe-strict, nothing runs unchecked and no claim rests on
    // unchecked code, a trusted memory law or an asserted model.
    expect_refused(resealed(replaced(body, "profile memory-safe\n", "profile memory-safe-strict\n")),
                   "memory-safe-strict claim is Unchecked");
    safety = record();
    safety.policy = MemoryProfile::MemorySafeStrict;
    safety.definitions.front().outcome = SafetyOutcome::Conditional;
    safety.claim = SafetyOutcome::Conditional;
    safety.assumes = {{SafetyAssumption::TrustedLaw, "the trusted law 'adding_zero'"},
                      {SafetyAssumption::ImportedContract, "the imported contract 'a.cppli'"}};
    const std::string strict = body_of(text_of(sample(safety)));
    CPPL_CHECK(artifact::parse(resealed(strict)).has_value());
    expect_refused(resealed(replaced(strict, " conditional external ", " unchecked external ")),
                   "'read_cell' runs unchecked");
    for (const SafetyAssumption kind :
         {SafetyAssumption::UnsafeCode, SafetyAssumption::TrustedMemoryLaw, SafetyAssumption::LibraryModel}) {
        artifact::MemorySafetyRecord refused = safety;
        refused.assumes.push_back({kind, "what the strict policy refuses"});
        CPPL_CHECK(!written(refused));
    }
    expect_refused(resealed(replaced(strict, "assumes trusted-law ", "assumes trusted-memory-law ")),
                   "which that policy refuses");
}

// SPEC: MEM-053
CPPL_TEST(a_record_that_could_not_be_read_back_is_not_written) {
    artifact::MemorySafetyRecord safety = record();
    safety.baseline = 0;
    CPPL_CHECK(!written(safety));
    safety = record();
    safety.definitions.front().name.clear();
    CPPL_CHECK(!written(safety));
    safety = record();
    safety.definitions.front().symbol.clear();
    CPPL_CHECK(!written(safety));
    safety = record();
    safety.assumes.front().subject.clear();
    CPPL_CHECK(!written(safety));
    // One definition with two outcomes.
    safety = record();
    safety.definitions.push_back({SafetyOutcome::Conditional, false, std::string(kHelper), "helper"});
    CPPL_CHECK(!written(safety));
    // An exact duplicate is one definition.
    safety = record();
    safety.definitions.push_back(safety.definitions.back());
    safety.assumes.push_back(safety.assumes.back());
    CPPL_CHECK_EQ(text_of(sample(safety)), text_of(sample()));
}
