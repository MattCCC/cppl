// The verification-interface reader and writer (SPEC.md TUBOUND-002, TUBOUND-005;
// TRUST.md TCB-XTU-005, TCB-ARTIFACT-001).
//
// An interface is read by units that did not produce it, so the reader treats
// it as hostile: it accepts exactly the canonical text of some interface of
// this format version, and names what is wrong with anything else. Each refusal
// below is paired with the text it was made from, which the reader accepts, so
// what is refused is the one thing changed.

#include "cppl/artifact/interface.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/testing/test.hpp"

#include <algorithm>
#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

namespace artifact = cppl::artifact;
using cppl::source::Digest;
using cppl::source::hash_bytes;

artifact::Interface sample() {
    artifact::Interface recorded;
    recorded.configuration.compiler = "0.0.1";
    recorded.configuration.build = hash_bytes("the compiler");
    recorded.configuration.semantics = "cppl-verification-3";
    recorded.configuration.verifier = hash_bytes("the verifier sources");
    recorded.configuration.kernel = "cppl-kernel-0.7.0";
    recorded.configuration.core = "cppl-core-0.7.0";
    recorded.configuration.clang = "clang version 22.1.8 (with spaces)";
    recorded.configuration.language = "c++20";
    recorded.configuration.target = "arm64-apple-macosx15.0.0";
    recorded.configuration.flags = {"-fwrapv", "-fno-exceptions"};
    recorded.unit = "/work/src/clamp library.cpp";
    recorded.objects = {{hash_bytes("the object"), "/work/build/clamp library.o"}};
    recorded.relies = {{"c:@F@helper#i#", hash_bytes("helper entry")}, {"c:@F@leaf#", hash_bytes("leaf entry")}};
    recorded.sources = {{"/work/src/clamp library.cpp", hash_bytes("source")},
                        {"/work/include/clamp.hpp", hash_bytes("header")}};

    artifact::Entry clamp;
    clamp.symbol = "c:@F@clamp4#i#";
    clamp.name = "clamp4";
    clamp.statement = hash_bytes("statement");
    clamp.contract = "forall (x: u32). x < 100 -> result < 4";
    clamp.correctness = artifact::Correctness::Total;
    clamp.linkage = "_Z6clamp4j";
    clamp.object = hash_bytes("the object");
    clamp.premises = {{hash_bytes("law"), "bounded", "/work/src/clamp library.cpp", 3}};
    clamp.models = {{hash_bytes("a model"), "std::vector model"}, {hash_bytes("another model"), "std::span model"}};
    clamp.unsafe = {{"/work/src/clamp library.cpp", 12, 5}};
    clamp.runtime = {{"/work/src/clamp library.cpp", 20, 9, "Small", "(self < 4)", clamp.symbol, 305},
                     {"/work/src/clamp library.cpp", 18, 13, "Positive", "(self > 0)", clamp.symbol, 280}};
    clamp.depends = {{"c:@F@helper#i#", hash_bytes("helper entry")}};

    artifact::Entry other;
    other.symbol = "c:@F@another#";
    other.name = "another";
    other.statement = hash_bytes("other statement");
    other.contract = "true";
    other.correctness = artifact::Correctness::Partial;
    other.linkage = "_Z7anotherv";
    other.object = hash_bytes("the object");

    recorded.entries = {clamp, other};
    return recorded;
}

std::string text_of(const artifact::Interface& recorded) {
    const std::expected<std::string, std::string> text = artifact::serialize(recorded);
    if (!text) {
        cppl::testing::fail(__FILE__, __LINE__, "serialize refused a valid interface: " + text.error());
    }
    return *text;
}

// The text with its checksum line recomputed, as a hand edit that knows the
// format would leave it: what is left for the reader to refuse is the edit.
std::string resealed(std::string_view body) {
    return std::string(body) + "checksum " + hash_bytes(body).to_hex() + "\n";
}

// Everything but the checksum line.
std::string body_of(const std::string& text) {
    const std::size_t last = text.rfind("checksum ");
    return text.substr(0, last);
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

// Adds each claim of `group` under the name of its record.
bool add(std::vector<artifact::LawRecord>& laws, const std::vector<const artifact::LawRecord*>& group) {
    std::vector<artifact::NamedLaw> named;
    named.reserve(group.size());
    for (const artifact::LawRecord* const law : group) {
        named.push_back({law, law->name});
    }
    return artifact::record_laws(laws, named);
}

} // namespace

// SPEC: TUBOUND-002
CPPL_TEST(an_interface_reads_back_as_written) {
    const artifact::Interface recorded = sample();
    const std::string text = text_of(recorded);
    const auto read = artifact::parse(text);
    CPPL_CHECK(read.has_value());
    // Sources, entries and an entry's models come back in canonical order;
    // everything else as given.
    artifact::Interface expected = recorded;
    std::swap(expected.sources[0], expected.sources[1]);
    std::swap(expected.entries[0], expected.entries[1]);
    std::ranges::sort(expected.entries[1].models, {},
                      [](const artifact::Model& model) { return model.identity.to_hex(); });
    std::swap(expected.entries[1].runtime[0], expected.entries[1].runtime[1]);
    std::ranges::sort(expected.relies, {}, [](const artifact::Dependency& record) { return record.entry.to_hex(); });
    CPPL_CHECK(*read == expected);
    CPPL_CHECK_EQ(text_of(*read), text);
}

// SPEC: TUBOUND-002
CPPL_TEST(the_text_of_an_interface_does_not_depend_on_the_order_it_was_assembled_in) {
    artifact::Interface first = sample();
    artifact::Interface second = sample();
    std::swap(second.sources[0], second.sources[1]);
    std::swap(second.entries[0], second.entries[1]);
    second.entries[1].premises.push_back(second.entries[1].premises.front());
    std::swap(second.entries[1].models[0], second.entries[1].models[1]);
    second.entries[1].models.push_back(second.entries[1].models.front());
    CPPL_CHECK_EQ(text_of(first), text_of(second));
}

// SPEC: TUBOUND-004, TUBOUND-009
CPPL_TEST(an_entry_identity_covers_every_field_of_meaning) {
    const artifact::Entry base = sample().entries.front();
    const Digest identity = artifact::identify(base);
    CPPL_CHECK(artifact::identify(base) == identity);

    const auto differs = [&identity](const artifact::Entry& changed) {
        return !(artifact::identify(changed) == identity);
    };
    artifact::Entry changed = base;
    changed.symbol = "c:@F@clamp4#l#";
    CPPL_CHECK(differs(changed));
    changed = base;
    changed.statement = hash_bytes("another statement");
    CPPL_CHECK(differs(changed));
    changed = base;
    changed.correctness = artifact::Correctness::Partial;
    CPPL_CHECK(differs(changed));
    // SPEC: BIND-003 -- a record of another native symbol describes another
    // function; the object it is bound to is checked where it is linked.
    changed = base;
    changed.linkage = "_Z6clamp4i";
    CPPL_CHECK(differs(changed));
    changed = base;
    changed.object = hash_bytes("a rebuilt object");
    CPPL_CHECK(!differs(changed));
    changed = base;
    changed.premises.clear();
    CPPL_CHECK(differs(changed));
    // SPEC: STDMODEL-018 -- a record that drops a model it rested on is
    // another record, so nothing proven through the first is used with it.
    changed = base;
    changed.models.pop_back();
    CPPL_CHECK(differs(changed));
    changed = base;
    changed.models.front().identity = hash_bytes("a different model");
    CPPL_CHECK(differs(changed));
    changed = base;
    changed.premises.front().identity = hash_bytes("another law");
    CPPL_CHECK(differs(changed));
    changed = base;
    changed.unsafe.clear();
    CPPL_CHECK(differs(changed));
    // SPEC: RUNTIMECHECK-015
    // A runtime validation site is where it is and what it enters.
    changed = base;
    changed.runtime.clear();
    CPPL_CHECK(differs(changed));
    changed = base;
    changed.runtime.pop_back();
    CPPL_CHECK(differs(changed));
    changed = base;
    changed.runtime.front().line = 21;
    CPPL_CHECK(differs(changed));
    changed = base;
    changed.runtime.front().column = 10;
    CPPL_CHECK(differs(changed));
    changed = base;
    changed.runtime.front().file = "/work/src/other.cpp";
    CPPL_CHECK(differs(changed));
    changed = base;
    changed.runtime.front().refinement = "Positive";
    CPPL_CHECK(differs(changed));
    changed = base;
    changed.runtime.front().owner = "c:@F@other#i#";
    CPPL_CHECK(differs(changed));
    changed = base;
    changed.runtime.front().offset++;
    CPPL_CHECK(differs(changed));
    changed = base;
    auto other_site = base.runtime.front();
    ++other_site.offset;
    changed.runtime.push_back(other_site);
    CPPL_CHECK(differs(changed));
    changed = base;
    changed.depends.front().entry = hash_bytes("a different helper entry");
    CPPL_CHECK(differs(changed));
    changed = base;
    changed.depends.front().symbol = "c:@F@other_helper#i#";
    CPPL_CHECK(differs(changed));
    changed = base;
    changed.unsafe.front().line = 13;
    CPPL_CHECK(differs(changed));

    // What only describes the record is provenance: rewording it, renaming
    // the function or an assumption, moving where a law is written, or showing
    // a runtime check's predicate otherwise leaves every dependent record
    // usable (SPEC.md TUBOUND-009, RUNTIMECHECK-015).
    changed = base;
    changed.contract = "forall (x: u32). x < 100 -> result < 5";
    changed.name = "clamp_to_four";
    changed.premises.front().name = "bounded_again";
    changed.premises.front().file = "/elsewhere/clamp.cpp";
    changed.premises.front().line = 30;
    changed.models.front().name = "the vector model, renamed";
    changed.runtime.front().predicate = "(self <= 3)";
    CPPL_CHECK(!differs(changed));
    changed.premises.push_back(changed.premises.front());
    CPPL_CHECK(!differs(changed));

    // One dependency of each kind never stands for one of another kind.
    artifact::Entry only_premise = base;
    only_premise.unsafe.clear();
    only_premise.models.clear();
    only_premise.depends.clear();
    only_premise.runtime.clear();
    artifact::Entry only_model = only_premise;
    only_model.premises.clear();
    only_model.models = {{only_premise.premises.front().identity, "a model with a law's identity"}};
    CPPL_CHECK(!(artifact::identify(only_premise) == artifact::identify(only_model)));
    // An unsafe block and a runtime check at one place are different
    // dependencies (SPEC.md RUNTIMECHECK-015).
    artifact::Entry only_unsafe = only_model;
    only_unsafe.models.clear();
    only_unsafe.unsafe = {{"/work/src/clamp library.cpp", 20, 9}};
    artifact::Entry only_check = only_unsafe;
    only_check.unsafe.clear();
    only_check.runtime = {base.runtime.front()};
    CPPL_CHECK(!(artifact::identify(only_unsafe) == artifact::identify(only_check)));
}

// SPEC: TUBOUND-009
CPPL_TEST(a_result_identity_is_not_the_identity_of_the_entrys_bytes) {
    const artifact::Entry base = sample().entries.front();
    const Digest identity = artifact::identify(base);
    // What is recorded only to be shown does not change what a caller may
    // conclude, and so does not change the identity.
    artifact::Entry shown = base;
    shown.name = "clamp_to_four";
    shown.contract = "the same contract, described differently";
    shown.premises.front().name = "renamed_law";
    shown.premises.front().file = "/elsewhere/clamp.cpp";
    shown.premises.front().line = 30;
    // SPEC: RUNTIMECHECK-015
    shown.runtime.front().predicate = "(self <= 3)";
    CPPL_CHECK(artifact::identify(shown) == identity);
    // Order and repetition are not content either.
    artifact::Entry reordered = base;
    std::swap(reordered.models[0], reordered.models[1]);
    reordered.models.push_back(reordered.models.front());
    CPPL_CHECK(artifact::identify(reordered) == identity);
}

// SPEC: RUNTIMECHECK-015, TUBOUND-005
CPPL_TEST(a_runtime_validation_site_is_read_only_as_written) {
    const std::string body = body_of(text_of(sample()));
    const std::string unsafe = "unsafe 12 5 /work/src/clamp%20library.cpp\n";
    const std::string small = "runtime 20 9 /work/src/clamp%20library.cpp Small (self%20<%204) c:@F@clamp4#i# 305\n";
    const std::string positive =
        "runtime 18 13 /work/src/clamp%20library.cpp Positive (self%20>%200) c:@F@clamp4#i# 280\n";
    CPPL_CHECK(body.find(positive + small) != std::string::npos);
    // Between the unsafe blocks and the dependencies, in canonical order.
    CPPL_CHECK(body.find(unsafe + positive) != std::string::npos);
    CPPL_CHECK(body.find(small + "depends ") != std::string::npos);
    expect_refused(resealed(replaced(body, positive + small, small + positive)), "runtime validation sites are not in");
    expect_refused(resealed(replaced(body, positive, positive + positive)), "runtime validation sites are not in");
    expect_refused(resealed(replaced(body, "runtime 18 13", "runtime 0 13")), "malformed number");
    expect_refused(resealed(replaced(body, " Small (self%20<%204)", " Small")), "has 6 fields, not 7");
    expect_refused(resealed(replaced(body, " Small (self%20<%204)", " Small (self%20<%204) extra")), "too many fields");
    expect_refused(resealed(replaced(body, " 305\n", " 0\n")), "malformed number");
    expect_refused(resealed(replaced(body, " 305\n", " 4294967296\n")), "malformed number");
    expect_refused(resealed(replaced(body, " c:@F@clamp4#i# 305\n", "\n")), "has 5 fields, not 7");
    expect_refused(resealed(replaced(body, " c:@F@clamp4#i# 305\n", " %GG 305\n")), "not canonically encoded");
    // Out of its place, it is a field the reader did not expect there.
    expect_refused(resealed(replaced(body, unsafe + positive, positive + unsafe)), "was expected");
    artifact::Interface recorded = sample();
    recorded.entries.front().runtime.front().refinement.clear();
    CPPL_CHECK(!artifact::serialize(recorded).has_value());
    recorded = sample();
    recorded.entries.front().runtime.front().owner.clear();
    CPPL_CHECK(!artifact::serialize(recorded).has_value());
    recorded = sample();
    recorded.entries.front().runtime.front().offset = 0;
    CPPL_CHECK(!artifact::serialize(recorded).has_value());
    recorded = sample();
    recorded.entries.front().runtime.front().line = 0;
    CPPL_CHECK(!artifact::serialize(recorded).has_value());
}

// SPEC: TUBOUND-005
CPPL_TEST(any_edit_that_does_not_recompute_the_checksum_is_refused) {
    const std::string text = text_of(sample());
    expect_refused(replaced(text, "forall", "Forall"), "checksum does not match");
    expect_refused(replaced(text, "total", "partial"), "checksum does not match");
}

// SPEC: TUBOUND-005
CPPL_TEST(a_truncated_interface_is_refused) {
    const std::string text = text_of(sample());
    CPPL_CHECK(artifact::parse(text).has_value());
    expect_refused(text.substr(0, text.size() - 1), "truncated");
    expect_refused(body_of(text), "truncated");
    expect_refused(text.substr(0, text.find('\n') + 1), "truncated");
    expect_refused(text.substr(0, text.size() / 2), "truncated");
    expect_refused("", "not a C++L verification interface");
}

// SPEC: BIND-005, BIND-006
CPPL_TEST(definitions_are_canonical_and_unique_by_symbol) {
    auto recorded = sample();
    const auto digest = hash_bytes("meaning");
    recorded.definitions = {{"a b", digest}, {"y", std::nullopt}};
    const auto text = text_of(recorded);
    const auto read = artifact::parse(text);
    CPPL_CHECK(read.has_value());
    CPPL_CHECK(read->definitions == recorded.definitions);
    const auto body = body_of(text);
    const auto known = "definition a%20b " + digest.to_hex() + "\n";
    const std::string unknown = "definition y -\n";
    expect_refused(resealed(replaced(body, known + unknown, unknown + known)), "definitions are not in");
    expect_refused(resealed(replaced(body, unknown, unknown + "definition y " + digest.to_hex() + "\n")),
                   "a symbol has two definitions");
    expect_refused(resealed(replaced(body, known, "definition a 0\n")), "malformed digest");
    expect_refused(resealed(replaced(body, known, "definition %GG -\n")), "not canonically encoded");
    recorded.definitions.emplace("", digest);
    CPPL_CHECK(!artifact::serialize(recorded));
}

// SPEC: TUBOUND-005
CPPL_TEST(another_format_or_version_is_named_as_such) {
    const std::string body = body_of(text_of(sample()));
    CPPL_CHECK(body.starts_with("cppl-verification-interface 6\n"));
    expect_refused(resealed(replaced(body, "cppl-verification-interface 6", "cppl-verification-interface 7")),
                   "format version '7'");
    expect_refused(resealed(replaced(body, "cppl-verification-interface 6", "some-other-format 6")),
                   "not a C++L verification interface");
    // Version 1 recorded no models, and version 2 no runtime validation sites,
    // so their entries could not say whether a contract rested on one: each is
    // refused as another version, whatever it holds (SPEC.md STDMODEL-018,
    // RUNTIMECHECK-015).
    const auto without = [](std::string text, std::string_view key) {
        const std::string opening = "\n" + std::string(key) + " ";
        while (text.find(opening) != std::string::npos) {
            const std::size_t at = text.find(opening) + 1;
            text.erase(at, text.find('\n', at) + 1 - at);
        }
        return text;
    };
    // Version 5 had no definitions to compare at a link.
    expect_refused(resealed(replaced(body, "cppl-verification-interface 6", "cppl-verification-interface 5")),
                   "it is format version '5', and this compiler reads only version 6");
    // Version 4 merged physically distinct validation sites under #line.
    const auto version_four =
        replaced(replaced(replaced(body, "cppl-verification-interface 6", "cppl-verification-interface 4"),
                          " c:@F@clamp4#i# 305\n", "\n"),
                 " c:@F@clamp4#i# 280\n", "\n");
    expect_refused(resealed(version_four), "it is format version '4', and this compiler reads only version 6");
    // Version 3 bound no record to the implementation it describes, so
    // nothing could check that the code linked is the code proven (SPEC.md
    // BIND-001).
    const std::string version_three = without(
        without(without(replaced(version_four, "cppl-verification-interface 4", "cppl-verification-interface 3"),
                        "linkage"),
                "object"),
        "relies");
    expect_refused(resealed(version_three), "it is format version '3', and this compiler reads only version 6");
    const std::string version_two =
        without(replaced(version_three, "cppl-verification-interface 3", "cppl-verification-interface 2"), "runtime");
    expect_refused(resealed(version_two), "it is format version '2', and this compiler reads only version 6");
    const std::string version_one =
        without(replaced(version_two, "cppl-verification-interface 2", "cppl-verification-interface 1"), "model");
    expect_refused(resealed(version_one), "it is format version '1', and this compiler reads only version 6");
    expect_refused("\x7f"
                   "ELF",
                   "not a C++L verification interface");
}

// SPEC: TUBOUND-002
CPPL_TEST(a_status_other_than_proven_is_refused) {
    const std::string body = body_of(text_of(sample()));
    CPPL_CHECK(artifact::parse(resealed(body)).has_value());
    expect_refused(resealed(replaced(body, "status proven", "status refused")), "only a proven contract");
    expect_refused(resealed(replaced(body, "status proven", "status not-attempted")), "only a proven contract");
    expect_refused(resealed(replaced(body, "correctness total", "correctness maybe")), "neither 'total'");
}

// SPEC: TUBOUND-005
CPPL_TEST(missing_unknown_and_misplaced_fields_are_refused) {
    const std::string body = body_of(text_of(sample()));
    expect_refused(resealed(replaced(body, "kernel cppl-kernel-0.7.0\n", "")), "where 'kernel' was expected");
    expect_refused(resealed(replaced(body, "semantics cppl-verification-3\n", "")), "where 'semantics' was expected");
    expect_refused(resealed(replaced(body, "verifier ", "verifier x")), "malformed digest");
    expect_refused(resealed(replaced(body, "status proven\n", "")), "where 'status' was expected");
    expect_refused(resealed(replaced(body, "status proven\n", "status proven\nstatus proven\n")),
                   "where 'correctness' was expected");
    expect_refused(resealed(replaced(body, "end\n", "")), "where 'end' was expected");
    expect_refused(resealed(body + "surprise field\n"), "where an entry or the checksum was expected");
    expect_refused(resealed(replaced(body, "language c++20", "language c++20 extra")), "has 2 fields, not 1");
    expect_refused(resealed(replaced(body, "unit ", "unit  ")), "empty field");
    expect_refused(resealed(replaced(body, "language c++20", "language c++20 ")), "empty field");
    expect_refused(resealed(replaced(body, "language c++20", "language c++20\r")), "must be escaped");
}

// SPEC: TUBOUND-005
CPPL_TEST(a_token_has_exactly_one_spelling) {
    const std::string body = body_of(text_of(sample()));
    // `(with` is written with its space escaped; a raw one splits the field.
    CPPL_CHECK(body.find("clang clang%20version%2022.1.8%20%28with") == std::string::npos);
    CPPL_CHECK(body.find("clang clang%20version%2022.1.8%20(with%20spaces)") != std::string::npos);
    expect_refused(resealed(replaced(body, "clang%20version", "clang%2Fversion%20")), "not canonically encoded");
    expect_refused(resealed(replaced(body, "clang%20version", "clang%41version")), "not canonically encoded");
    expect_refused(resealed(replaced(body, "clang%20version", "clang%2aversion")), "not canonically encoded");
    expect_refused(resealed(replaced(body, "clang%20version", "clang%2version")), "not canonically encoded");
    expect_refused(resealed(replaced(body, "clang%20version%2022.1.8%20(with%20spaces)", "%")),
                   "not canonically encoded");
}

// SPEC: TUBOUND-005
CPPL_TEST(digests_and_numbers_are_canonical) {
    const std::string body = body_of(text_of(sample()));
    const std::string statement = "statement " + hash_bytes("statement").to_hex();
    std::string upper = statement;
    for (std::size_t index = std::string_view("statement ").size(); index < upper.size(); ++index) {
        if (upper[index] >= 'a' && upper[index] <= 'f') {
            upper[index] = static_cast<char>(upper[index] - 'a' + 'A');
        }
    }
    CPPL_CHECK(!(upper == statement));
    expect_refused(resealed(replaced(body, statement, upper)), "malformed digest");
    expect_refused(resealed(replaced(body, statement, statement.substr(0, statement.size() - 1))), "malformed digest");
    expect_refused(resealed(replaced(body, "unsafe 12 5", "unsafe 012 5")), "malformed number");
    expect_refused(resealed(replaced(body, "unsafe 12 5", "unsafe 0 5")), "malformed number");
    expect_refused(resealed(replaced(body, "unsafe 12 5", "unsafe 12 99999999999")), "malformed number");
    expect_refused(resealed(replaced(body, "unsafe 12 5", "unsafe -12 5")), "malformed number");
}

// SPEC: TUBOUND-005, TUBOUND-009
CPPL_TEST(repeated_or_reordered_items_are_refused) {
    const std::string body = body_of(text_of(sample()));
    const std::size_t first_entry = body.find("entry ");
    const std::size_t second_entry = body.find("entry ", first_entry + 1);
    const std::string entries = body.substr(first_entry);
    const std::string head = body.substr(0, first_entry);
    const std::string first = body.substr(first_entry, second_entry - first_entry);
    const std::string second = body.substr(second_entry);
    CPPL_CHECK(artifact::parse(resealed(head + first + second)).has_value());
    expect_refused(resealed(head + second + first), "one function is recorded twice");
    expect_refused(resealed(head + first + first + second), "one function is recorded twice");

    const std::size_t first_source = body.find("source ");
    const std::size_t second_source = body.find("source ", first_source + 1);
    const std::string source_a = body.substr(first_source, second_source - first_source);
    const std::string source_b = body.substr(second_source, first_entry - second_source);
    const std::string before_sources = body.substr(0, first_source);
    expect_refused(resealed(before_sources + source_b + source_a + entries), "source files are not in canonical order");
    expect_refused(resealed(before_sources + source_a + source_a + source_b + entries),
                   "source files are not in canonical order");

    const std::size_t premise = body.find("premise ");
    const std::string premise_line = body.substr(premise, body.find('\n', premise) + 1 - premise);
    expect_refused(resealed(replaced(body, premise_line, premise_line + premise_line)), "premises are not in");

    const std::size_t first_model = body.find("model ");
    const std::size_t second_model = body.find("model ", first_model + 1);
    const std::string model_a = body.substr(first_model, second_model - first_model);
    const std::string model_b = body.substr(second_model, body.find('\n', second_model) + 1 - second_model);
    expect_refused(resealed(replaced(body, model_a + model_b, model_b + model_a)), "models are not in");
    expect_refused(resealed(replaced(body, model_a, model_a + model_a)), "models are not in");
    // A model belongs between the premises and the unsafe blocks.
    const std::size_t unsafe = body.find("unsafe ");
    const std::string unsafe_line = body.substr(unsafe, body.find('\n', unsafe) + 1 - unsafe);
    expect_refused(
        resealed(replaced(replaced(body, model_a + model_b, ""), unsafe_line, unsafe_line + model_a + model_b)),
        "found 'model' where 'end' was expected");
}

// SPEC: TUBOUND-005
CPPL_TEST(sizes_past_the_bounds_are_refused_without_reading_them) {
    expect_refused(std::string(artifact::kMaxBytes + 1, 'x'), "larger than");
    const std::string body = body_of(text_of(sample()));
    const std::string long_name(artifact::kMaxLineBytes, 'n');
    expect_refused(resealed(replaced(body, "name another", "name " + long_name)), "longer than");
}

// SPEC: TUBOUND-002
CPPL_TEST(an_interface_that_could_not_be_read_back_is_not_written) {
    artifact::Interface recorded = sample();
    recorded.entries.push_back(recorded.entries.front());
    recorded.entries.back().statement = hash_bytes("a second statement");
    CPPL_CHECK(!artifact::serialize(recorded).has_value());

    recorded = sample();
    recorded.entries.front().contract.clear();
    CPPL_CHECK(!artifact::serialize(recorded).has_value());

    recorded = sample();
    recorded.sources.push_back({recorded.sources.front().path, hash_bytes("other content")});
    CPPL_CHECK(!artifact::serialize(recorded).has_value());

    recorded = sample();
    recorded.configuration.target.clear();
    CPPL_CHECK(!artifact::serialize(recorded).has_value());

    recorded = sample();
    recorded.configuration.semantics.clear();
    CPPL_CHECK(!artifact::serialize(recorded).has_value());

    recorded = sample();
    recorded.entries.front().premises.front().line = 0;
    CPPL_CHECK(!artifact::serialize(recorded).has_value());

    recorded = sample();
    recorded.entries.front().models.front().name.clear();
    CPPL_CHECK(!artifact::serialize(recorded).has_value());
}

// A name read from an interface is shown with every byte a report could be
// forged with escaped, and a printable one as itself.
//
// SPEC: TUBOUND-005, TUBOUND-006
CPPL_TEST(a_recorded_text_is_shown_without_the_bytes_that_could_forge_a_line) {
    CPPL_CHECK_EQ(artifact::displayed("std::vector model"), std::string("std::vector model"));
    CPPL_CHECK_EQ(artifact::displayed("forall (x: u32). x < 100 -> result < 4"),
                  std::string("forall (x: u32). x < 100 -> result < 4"));
    CPPL_CHECK_EQ(artifact::displayed("x\nAssumption-free claims: 7"), std::string("x%0AAssumption-free claims: 7"));
    CPPL_CHECK_EQ(artifact::displayed(std::string("a\0b\r\x7f%", 6)), std::string("a%00b%0D%7F%25"));
    CPPL_CHECK_EQ(artifact::displayed("\xc3\xa9"), std::string("%C3%A9"));
}

// SPEC: TUBOUND-002
CPPL_TEST(every_byte_of_a_field_survives_the_round_trip) {
    artifact::Interface recorded = sample();
    std::string every_byte;
    for (int byte = 1; byte < 256; ++byte) {
        every_byte.push_back(static_cast<char>(byte));
    }
    every_byte.push_back('\0');
    recorded.entries.front().name = every_byte;
    recorded.unit = std::string("/path with\nnewline and %25 escape");
    const std::string text = text_of(recorded);
    const auto read = artifact::parse(text);
    CPPL_CHECK(read.has_value());
    CPPL_CHECK_EQ(read->unit, recorded.unit);
    CPPL_CHECK_EQ(read->entries.back().name, every_byte);
}

// What an interface binds its records to is read as strictly as the records:
// the one object a unit compiled to, every entry bound to it by its native
// symbol, and the records the unit's claims rest on, each once and in order.
//
// SPEC: BIND-001, BIND-003, BIND-004
CPPL_TEST(the_binding_of_records_to_an_object_is_read_strictly) {
    const std::string body = body_of(text_of(sample()));
    CPPL_CHECK(artifact::parse(resealed(body)).has_value());
    const std::string object_line = "object " + hash_bytes("the object").to_hex() + " /work/build/clamp%20library.o\n";
    CPPL_CHECK(body.find("unit /work/src/clamp%20library.cpp\n" + object_line + "relies ") != std::string::npos);
    CPPL_CHECK(body.find("correctness total\nlinkage _Z6clamp4j\nobject " + hash_bytes("the object").to_hex() + "\n") !=
               std::string::npos);

    // A unit's interface names exactly the one object its unit compiled to.
    expect_refused(resealed(replaced(body, object_line, "")), "names 0 objects");
    const std::string second_object = "object " + hash_bytes("the object").to_hex() + " /work/build/z.o\n";
    expect_refused(resealed(replaced(body, object_line, object_line + second_object)), "names 2 objects");
    // Every entry is bound to an object the interface names.
    expect_refused(resealed(replaced(body, "linkage _Z6clamp4j\nobject " + hash_bytes("the object").to_hex(),
                                     "linkage _Z6clamp4j\nobject " + hash_bytes("another object").to_hex())),
                   "which the interface does not name");
    expect_refused(resealed(replaced(body, "linkage _Z6clamp4j\n", "")), "where 'linkage' was expected");
    expect_refused(resealed(replaced(body, "linkage _Z6clamp4j\nobject ", "linkage _Z6clamp4j\n")),
                   "where 'object' was expected");
    expect_refused(resealed(replaced(body, "linkage _Z6clamp4j", "linkage _Z6clamp4j extra")), "has 2 fields, not 1");
    expect_refused(resealed(replaced(body, object_line, "object " + hash_bytes("the object").to_hex() + "\n")),
                   "has 1 fields, not 2");

    // The records relied on, each once and in canonical order.
    const std::size_t first_relies = body.find("relies ");
    const std::size_t second_relies = body.find("relies ", first_relies + 1);
    const std::string relies_a = body.substr(first_relies, second_relies - first_relies);
    const std::string relies_b = body.substr(second_relies, body.find('\n', second_relies) + 1 - second_relies);
    expect_refused(resealed(replaced(body, relies_a + relies_b, relies_b + relies_a)), "records relied on are not in");
    expect_refused(resealed(replaced(body, relies_a, relies_a + relies_a)), "records relied on are not in");
    expect_refused(resealed(replaced(body, relies_a, "relies " + hash_bytes("x").to_hex() + "\n")),
                   "has 1 fields, not 2");
    // Out of its place, the object is missing where it belongs.
    expect_refused(resealed(replaced(body, object_line + relies_a, relies_a + object_line)), "names 0 objects");
}

// SPEC: BIND-001
CPPL_TEST(an_interface_that_binds_nothing_it_holds_is_not_written) {
    artifact::Interface recorded = sample();
    recorded.entries.front().linkage.clear();
    CPPL_CHECK(!artifact::serialize(recorded).has_value());

    recorded = sample();
    recorded.entries.front().object = hash_bytes("another object");
    CPPL_CHECK(!artifact::serialize(recorded).has_value());

    recorded = sample();
    recorded.objects.clear();
    CPPL_CHECK(!artifact::serialize(recorded).has_value());

    recorded = sample();
    recorded.objects.push_back({hash_bytes("another object"), "/work/build/other.o"});
    CPPL_CHECK(!artifact::serialize(recorded).has_value());

    recorded = sample();
    recorded.objects.front().path.clear();
    CPPL_CHECK(!artifact::serialize(recorded).has_value());

    recorded = sample();
    recorded.relies.front().symbol.clear();
    CPPL_CHECK(!artifact::serialize(recorded).has_value());

    // An interface with no record of its own still names its object and what
    // its unit relies on, so a link of the unit binds those.
    recorded = sample();
    recorded.entries.clear();
    const auto read = artifact::parse(text_of(recorded));
    CPPL_CHECK(read.has_value());
    CPPL_CHECK_EQ(read->relies.size(), std::size_t{2});
}

// A library's interface names the library and every object it was built
// from, and each entry is bound to one of them.
//
// SPEC: BIND-002
CPPL_TEST(a_library_interface_names_the_library_and_its_objects) {
    artifact::Interface recorded = sample();
    recorded.library = artifact::BoundFile{hash_bytes("the library"), "/work/build/libclamp.a"};
    recorded.objects.push_back({hash_bytes("another object"), "/work/build/other.o"});
    recorded.entries.back().object = hash_bytes("another object");
    const std::string text = text_of(recorded);
    const auto read = artifact::parse(text);
    CPPL_CHECK(read.has_value());
    CPPL_CHECK(read->library == recorded.library);
    CPPL_CHECK_EQ(read->objects.size(), std::size_t{2});
    CPPL_CHECK_EQ(text_of(*read), text);

    const std::string body = body_of(text);
    const std::string library_line = "library " + hash_bytes("the library").to_hex() + " /work/build/libclamp.a\n";
    CPPL_CHECK(body.find("unit /work/src/clamp%20library.cpp\n" + library_line + "object ") != std::string::npos);
    // Without the library line, it is one unit's interface naming two objects.
    expect_refused(resealed(replaced(body, library_line, "")), "names 2 objects");

    recorded.objects.clear();
    CPPL_CHECK(!artifact::serialize(recorded).has_value());
    recorded = sample();
    recorded.library = artifact::BoundFile{hash_bytes("the library"), ""};
    CPPL_CHECK(!artifact::serialize(recorded).has_value());
}

// A law is carried as evidence for another kernel to check (SPEC.md TU-004), so
// what is read is every byte of it, once, or nothing.
CPPL_TEST(a_law_is_read_only_as_written) {
    artifact::Interface recorded = sample();
    const std::string piece(std::size_t{16} << 10U, 'p');
    recorded.laws = {{hash_bytes("one law"), "adds up", "(proof %\n)"},
                     {hash_bytes("another law"), "long", piece + piece + "rest"},
                     {hash_bytes("a third law"), "whole", piece}};
    std::ranges::sort(recorded.laws, {}, [](const artifact::LawRecord& law) { return law.statement.to_hex(); });
    const std::string text = text_of(recorded);
    const auto read = artifact::parse(text);
    CPPL_CHECK(read.has_value());
    CPPL_CHECK(read.has_value() && read->laws == recorded.laws);
    CPPL_CHECK(read.has_value() && text_of(*read) == text);

    // One short law, so a line more is never a piece of its evidence.
    recorded.laws = {{hash_bytes("one law"), "adds up", "(proof %\n)"}};
    const std::string body = body_of(text_of(recorded));
    const std::string last = "law " + std::string(64, 'f') + " last\n";
    const std::size_t laws = body.find("law ");
    CPPL_CHECK(laws != std::string::npos);
    CPPL_CHECK(artifact::parse(resealed(body + last + "evidence " + piece + "\nevidence p\n")).has_value());
    expect_refused(resealed(body + "evidence more\n"), "a law's evidence is not split as an interface splits it");
    expect_refused(resealed(body + last + "evidence " + piece + "p\n"),
                   "a law's evidence is not split as an interface splits it");
    expect_refused(resealed(body + last), "a law is recorded with no evidence");
    expect_refused(resealed(body + body.substr(laws)), "laws are not in canonical order, or one is recorded twice");
    expect_refused(resealed(body.substr(0, laws) + "evidence stray\n"), "where an entry or the checksum was expected");
}

// Laws are added to those of an interface together or not at all, up to the last
// byte of evidence that it records.
//
// SPEC: SCHEMA-100
CPPL_TEST(laws_past_what_an_interface_records_are_left_out_and_never_written) {
    const artifact::LawRecord one{hash_bytes("one law"), "one", "evidence"};
    const artifact::LawRecord same{hash_bytes("one law"), "one", "other evidence"};
    const std::size_t room = artifact::kMaxLawEvidenceBytes - one.evidence.size();
    const artifact::LawRecord full{hash_bytes("a long law"), "full", std::string(room, 'p')};
    const artifact::LawRecord over{hash_bytes("a long law"), "over", std::string(room + 1, 'p')};
    const artifact::LawRecord last{hash_bytes("a last law"), "last", "p"};
    const artifact::LawRecord bare{hash_bytes("a bare law"), "bare", ""};

    std::vector<artifact::LawRecord> laws;
    CPPL_CHECK(add(laws, {&one}));
    // The same statement again is held already.
    CPPL_CHECK(add(laws, {&same}));
    CPPL_CHECK(laws == std::vector{one});
    // One byte too many, and a law without evidence, take nothing of their group.
    CPPL_CHECK(!add(laws, {&over}));
    CPPL_CHECK(!add(laws, {&last, &over}));
    CPPL_CHECK(!add(laws, {&last, &bare}));
    CPPL_CHECK(laws == std::vector{one});
    CPPL_CHECK(add(laws, {&full, &one}));
    CPPL_CHECK(laws == std::vector({one, full}));
    CPPL_CHECK(!add(laws, {&last}));
    CPPL_CHECK(laws == std::vector({one, full}));

    std::vector<artifact::LawRecord> many;
    many.reserve(artifact::kMaxLaws);
    for (std::size_t law = 0; law < artifact::kMaxLaws; ++law) {
        many.push_back({hash_bytes("law " + std::to_string(law)), "one of many", "p"});
    }
    std::vector<artifact::LawRecord> most(many.begin(), many.end() - 1);
    CPPL_CHECK(!add(most, {&last, &one}));
    CPPL_CHECK(add(most, {&many.back()}));
    CPPL_CHECK(most == many);
    CPPL_CHECK(!add(most, {&last}));

    artifact::Interface recorded = sample();
    recorded.laws = {one, one};
    CPPL_CHECK(!artifact::serialize(recorded).has_value());
    recorded.laws = {bare};
    CPPL_CHECK(!artifact::serialize(recorded).has_value());
    recorded.laws = {{hash_bytes("one law"), "", "evidence"}};
    CPPL_CHECK(!artifact::serialize(recorded).has_value());
}

// The certificate of a mathematical law does not say whose it is. The claim of
// two laws is recorded once and under both names, and counts for both.
//
// SPEC: SCHEMA-100, TUBOUND-005
CPPL_TEST(a_claim_of_two_laws_is_recorded_once_under_both_names) {
    using Names = std::vector<std::string>;
    const artifact::LawRecord one{hash_bytes("one law"), "one", "evidence"};
    const artifact::LawRecord two{hash_bytes("one law"), "two", "the same evidence"};
    const artifact::LawRecord both{one.statement, "one", "evidence", {"two"}};
    const artifact::LawRecord bare{hash_bytes("a bare law"), "bare", ""};
    std::vector<artifact::LawRecord> laws;
    CPPL_CHECK(add(laws, {&one, &two, &one}));
    CPPL_CHECK(add(laws, {&two}));
    CPPL_CHECK(laws == std::vector{both});
    CPPL_CHECK(artifact::claim_of(both, "one"));
    CPPL_CHECK(artifact::claim_of(both, "two"));
    CPPL_CHECK(!artifact::claim_of(both, "three"));
    CPPL_CHECK(!artifact::claim_of(one, "two"));
    // A group that is left out leaves no name behind.
    CPPL_CHECK(!artifact::record_laws(laws, {{&one, "three"}, {&two, "four"}, {&bare, "bare"}}));
    CPPL_CHECK(laws == std::vector{both});
    // Evidence is written for one law, whose name it keeps.
    laws.clear();
    CPPL_CHECK(artifact::record_laws(laws, {{&one, "two"}}));
    CPPL_CHECK(laws == std::vector{both});

    artifact::Interface recorded = sample();
    recorded.laws = {{one.statement, "one", "evidence", {"two laws", "again", "two laws"}}};
    const std::string body = body_of(text_of(recorded));
    const std::string law = "law " + one.statement.to_hex() + " one\n";
    const std::string aliases = "also again\nalso two%20laws\n";
    CPPL_CHECK(body.ends_with(law + aliases + "evidence evidence\n"));
    const auto read = artifact::parse(resealed(body));
    CPPL_CHECK(read.has_value());
    CPPL_CHECK_EQ(read->laws.size(), std::size_t{1});
    CPPL_CHECK(read->laws.front().aliases == Names({"again", "two laws"}));

    const std::string disorder = "the names of a law are not in canonical order, or one is repeated";
    expect_refused(resealed(replaced(body, aliases, aliases + "also two%20laws\n")), disorder);
    expect_refused(resealed(replaced(body, aliases, aliases + "also other\n")), disorder);
    expect_refused(resealed(replaced(body, aliases, "also one\n")), "a law has its own name a second time");
    expect_refused(resealed(replaced(body, aliases, "also\n")), "'also' has 0 fields, not 1");
    expect_refused(resealed(replaced(body, aliases, "also two laws\n")), "'also' has 2 fields, not 1");
    expect_refused(resealed(body + "also late\n"), "where an entry or the checksum was expected");
    for (const Names& names : {Names{""}, Names{"one"}, Names{"two", "one"}}) {
        recorded.laws.front().aliases = names;
        CPPL_CHECK(!artifact::serialize(recorded).has_value());
    }

    // The name of the record is one of those that are counted.
    recorded.laws.front().aliases.clear();
    for (std::size_t number = 1; number < artifact::kMaxLaws; ++number) {
        recorded.laws.front().aliases.push_back("law " + std::to_string(number));
    }
    const std::string most = body_of(text_of(recorded));
    CPPL_CHECK(artifact::parse(resealed(most)).has_value());
    const std::string past = "there is no room for the law 'one': an interface records at most 16384 claims of laws";
    expect_refused(resealed(replaced(most, "evidence evidence\n", "also next\nevidence evidence\n")), past);
    expect_refused(resealed(most + "law " + std::string(64, 'f') + " past\nevidence p\n"),
                   "there is no room for the law 'past': ");
    CPPL_CHECK(add(recorded.laws, {&one}));
    CPPL_CHECK(!add(recorded.laws, {&two}));
    recorded.laws.front().aliases.emplace_back("next");
    const auto text = artifact::serialize(recorded);
    CPPL_CHECK(!text.has_value());
    CPPL_CHECK(text.error().starts_with(past));
}

// What does not fit is refused by the name of the law and by the rule, by the
// writer and by the reader, and one byte less is written and read back.
//
// SPEC: SCHEMA-100, TUBOUND-005
CPPL_TEST(an_interface_holds_the_evidence_of_laws_up_to_its_last_byte) {
    const auto refused = [](const artifact::Interface& recorded, std::string_view law) {
        const auto text = artifact::serialize(recorded);
        return !text && text.error() == "there is no room for the law '" + std::string(law) +
                                            "': an interface records at most 16384 claims of laws, with at most "
                                            "16777216 bytes of evidence in all (SPEC.md SCHEMA-100)";
    };
    // Every byte of the evidence is escaped, so no interface has more of it.
    artifact::Interface recorded = sample();
    recorded.laws = {{hash_bytes("one law"), "one", "\n"},
                     {hash_bytes("a long law"), "long", std::string(artifact::kMaxLawEvidenceBytes - 1, '%')}};
    std::ranges::sort(recorded.laws, {}, [](const artifact::LawRecord& law) { return law.statement.to_hex(); });
    const std::string text = text_of(recorded);
    CPPL_CHECK(text.size() > 3 * artifact::kMaxLawEvidenceBytes);
    const auto read = artifact::parse(text);
    CPPL_CHECK(read.has_value() && read->laws == recorded.laws);

    const std::string law = "law " + std::string(64, 'f') + " past%20it\n";
    const std::string body = body_of(text);
    expect_refused(resealed(body + law + "evidence p\n"),
                   "there is no room for the law 'past it': an interface records at most 16384 claims of laws, with "
                   "at most 16777216 bytes of evidence in all (SPEC.md SCHEMA-100)");
    recorded.laws.push_back({hash_bytes("a last law"), "past it", "p"});
    CPPL_CHECK(refused(recorded, "past it"));

    recorded.laws.clear();
    for (std::size_t number = 0; number < artifact::kMaxLaws; ++number) {
        recorded.laws.push_back({hash_bytes("law " + std::to_string(number)), "one of many", "p"});
    }
    const std::string many = text_of(recorded);
    CPPL_CHECK(artifact::parse(many).has_value());
    expect_refused(resealed(body_of(many) + law + "evidence p\n"), "there is no room for the law 'past it': ");
    recorded.laws.push_back({hash_bytes("a last law"), "past it", "p"});
    CPPL_CHECK(refused(recorded, "past it"));
}

// The laws that an interface leaves out are named after those that it records,
// and then those of a source file, each once and in order. They are nothing
// that it records.
//
// SPEC: SCHEMA-100, TUBOUND-005
CPPL_TEST(the_names_of_laws_after_the_laws_are_read_only_as_written) {
    using Names = std::vector<std::string>;
    const std::string misplaced = "where an entry or the checksum was expected";
    const auto check = [&](Names artifact::Interface::* names, const std::string& key, const std::string& are,
                           std::size_t bound) {
        artifact::Interface recorded = sample();
        recorded.laws = {{hash_bytes("one law"), "one", "evidence"}};
        const std::string without = body_of(text_of(recorded));
        recorded.*names = {"the wide law", "a long law", "the wide law"};
        const std::string body = body_of(text_of(recorded));
        CPPL_CHECK_EQ(body, without + key + " a%20long%20law\n" + key + " the%20wide%20law\n");
        const auto read = artifact::parse(resealed(body));
        CPPL_CHECK(read.has_value() && read->laws == recorded.laws);
        CPPL_CHECK(read.has_value() && (*read).*names == Names({"a long law", "the wide law"}));

        const std::string disorder = "laws " + are + " are not in canonical order, or one is repeated";
        expect_refused(resealed(body + key + " the%20wide%20law\n"), disorder);
        expect_refused(resealed(body + key + " a%20law\n"), disorder);
        expect_refused(resealed(body + key + "\n"), "'" + key + "' has 0 fields, not 1");
        expect_refused(resealed(body + key + " two laws\n"), "'" + key + "' has 2 fields, not 1");
        expect_refused(resealed(body + "law " + std::string(64, 'f') + " late\nevidence p\n"), misplaced);

        recorded.*names = {""};
        CPPL_CHECK(!artifact::serialize(recorded).has_value());
        (recorded.*names).clear();
        for (std::size_t law = 0; law < bound; ++law) {
            (recorded.*names).push_back("law " + std::to_string(law));
        }
        const std::string most = text_of(recorded);
        CPPL_CHECK(artifact::parse(most).has_value());
        const std::string more = "more than " + std::to_string(bound) + " laws are " + are;
        expect_refused(resealed(body_of(most) + key + " z\n"), more);
        (recorded.*names).emplace_back("z");
        CPPL_CHECK(!artifact::serialize(recorded).has_value());
    };
    check(&artifact::Interface::omitted, "omits", "left out", 65536);
    // As many as the claims that an interface records and the laws that it leaves
    // out.
    check(&artifact::Interface::own, "own", "of a source file", 16384 + 65536);

    // A law may have its name in both, and each list has its place.
    artifact::Interface recorded = sample();
    recorded.omitted = {"wide"};
    recorded.own = {"wide"};
    const std::string both = body_of(text_of(recorded));
    CPPL_CHECK(both.ends_with("\nomits wide\nown wide\n"));
    const auto read = artifact::parse(resealed(both));
    CPPL_CHECK(read.has_value() && read->omitted == recorded.omitted);
    CPPL_CHECK(read.has_value() && read->own == recorded.own);
    expect_refused(resealed(both + "omits z\n"), misplaced);
}

// A shared library's interface marks the records of the functions it does not
// export, after the object each is bound to; only a library's interface marks
// one so.
//
// SPEC: BIND-002
CPPL_TEST(only_a_library_interface_marks_a_record_unexported) {
    artifact::Interface recorded = sample();
    recorded.library = artifact::BoundFile{hash_bytes("the library"), "/work/build/libclamp.so"};
    recorded.entries.front().exported = false;
    const std::string text = text_of(recorded);
    const auto read = artifact::parse(text);
    CPPL_CHECK(read.has_value());
    for (const artifact::Entry& entry : read->entries) {
        CPPL_CHECK_EQ(entry.exported, entry.linkage != "_Z6clamp4j");
    }
    CPPL_CHECK_EQ(text_of(*read), text);

    const std::string body = body_of(text);
    const std::string bound = "linkage _Z6clamp4j\nobject " + hash_bytes("the object").to_hex() + "\n";
    CPPL_CHECK(body.find(bound + "unexported\n") != std::string::npos);
    // Whether a record is exported is not what it records.
    CPPL_CHECK(artifact::identify(recorded.entries.front()) == artifact::identify(sample().entries.front()));
    expect_refused(resealed(replaced(body, bound + "unexported\n", bound + "unexported yes\n")), "has 1 fields, not 0");
    const std::string library_line = "library " + hash_bytes("the library").to_hex() + " /work/build/libclamp.so\n";
    expect_refused(resealed(replaced(body, library_line, "")), "only a library's interface marks one so");

    recorded.library.reset();
    CPPL_CHECK(!artifact::serialize(recorded).has_value());
}
