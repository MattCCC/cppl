// What an interface records of the laws of several units and what it leaves
// out, up to the last byte of evidence that it has room for, and what a unit is
// told of a law that an interface leaves out (SPEC.md SCHEMA-100, LAW-007).
//
// The evidence here is text that no kernel accepts: which laws an interface
// records depends on nothing but their size, their statements and the claims
// that their certificates name.

#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/interface.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/law_exchange.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/testing/test.hpp"
#include "pipeline_diagnostics.hpp"

#include <algorithm>
#include <cstddef>
#include <string>
#include <utility>
#include <vector>

namespace {

namespace artifact = cppl::artifact;
namespace kernel = cppl::kernel;
namespace obligations = cppl::obligations;
using cppl::source::hash_bytes;
using Names = std::vector<std::string>;

constexpr std::size_t kRoom = artifact::kMaxLawEvidenceBytes;

artifact::LawRecord law(const std::string& name, std::size_t bytes) {
    return {hash_bytes(name), name, std::string(bytes, 'p')};
}

artifact::Interface unit(std::vector<artifact::LawRecord> laws, Names omitted = {}) {
    artifact::Interface recorded;
    recorded.laws = std::move(laws);
    recorded.omitted = std::move(omitted);
    return recorded;
}

// The claim of a mathematical law: `mark` makes its certificate its own, and it
// names `needed`, which stands at `place` in the unit.
artifact::LawRecord claim(const std::string& name, std::size_t mark, const artifact::LawRecord* needed = nullptr,
                          std::size_t place = 0) {
    artifact::SchemaNode certificate{"law", 0, {{"ref", mark}}};
    if (needed != nullptr) {
        certificate.parts.push_back({"forall_elim", place, {{"d" + needed->statement.to_hex()}}});
    }
    const std::string schema = artifact::encode_schema(certificate);
    CPPL_CHECK(!schema.empty());
    const cppl::source::Digest statement = hash_bytes(schema);
    artifact::EvidenceDocument document;
    document.obligations.push_back({artifact::schema_id(schema, statement.to_hex()),
                                    "law proposition",
                                    name,
                                    {},
                                    {},
                                    kernel::Proposition::falsity(),
                                    {},
                                    kernel::ProofTerm::hypothesis({0}),
                                    schema});
    return {statement, name, artifact::write_evidence(document)};
}

Names recorded(const obligations::ExportedLaws& laws) {
    Names names;
    for (const artifact::LawRecord& record : laws.recorded) {
        names.push_back(record.name);
    }
    return names;
}

Names left_out(const obligations::ExportedLaws& laws) {
    Names names;
    for (const obligations::LeftOutLaw& omitted : laws.omitted) {
        CPPL_CHECK(!omitted.own);
        names.push_back(omitted.name);
    }
    return names;
}

} // namespace

// The laws of the units are taken in turn until one more byte does not fit. A
// smaller law after it does.
CPPL_TEST(a_library_records_the_laws_of_its_units_up_to_the_last_byte) {
    const artifact::Interface first = unit({law("first", kRoom - 10)});
    const artifact::Interface fits = unit({law("second", 10)});
    const obligations::ExportedLaws full = obligations::joined_laws({&first, &fits});
    CPPL_CHECK(recorded(full) == Names({"first", "second"}));
    CPPL_CHECK(left_out(full).empty());

    const artifact::Interface over = unit({law("second", 11), law("third", 10)});
    const obligations::ExportedLaws past = obligations::joined_laws({&first, &over});
    CPPL_CHECK(recorded(past) == Names({"first", "third"}));
    CPPL_CHECK(left_out(past) == Names{"second"});

    const obligations::ExportedLaws turned = obligations::joined_laws({&over, &first});
    CPPL_CHECK(recorded(turned) == Names({"second", "third"}));
    CPPL_CHECK(left_out(turned) == Names{"first"});

    // A law that no interface has room for.
    const artifact::Interface wide = unit({law("wide", kRoom + 1), law("small", 1)});
    const obligations::ExportedLaws alone = obligations::joined_laws({&wide, &wide});
    CPPL_CHECK(recorded(alone) == Names{"small"});
    CPPL_CHECK(left_out(alone) == Names{"wide"});

    std::vector<artifact::LawRecord> many;
    many.reserve(artifact::kMaxLaws);
    for (std::size_t number = 0; number < artifact::kMaxLaws; ++number) {
        many.push_back(law("law " + std::to_string(number), 1));
    }
    const artifact::Interface most = unit(many);
    CPPL_CHECK(left_out(obligations::joined_laws({&most})).empty());
    CPPL_CHECK(left_out(obligations::joined_laws({&most, &fits})) == Names{"second"});
}

// Two units that include one header prove its laws, and one record of each is
// enough. A law that a unit leaves out is none that the library does where
// another unit records it.
CPPL_TEST(a_library_records_a_law_of_two_units_once) {
    const artifact::Interface first = unit({law("shared", 5), law("one", 5)}, {"wide", "other"});
    const artifact::Interface second = unit({law("shared", 5), law("wide", 7)}, {"far"});
    const obligations::ExportedLaws joined = obligations::joined_laws({&first, &second});
    CPPL_CHECK(recorded(joined) == Names({"shared", "one", "wide"}));
    CPPL_CHECK(left_out(joined) == Names({"other", "far"}));

    artifact::Interface library;
    obligations::record_exported(library, joined);
    CPPL_CHECK(library.laws == joined.recorded);
    CPPL_CHECK(library.omitted == Names({"other", "far"}));
}

// A mathematical law is recorded with every claim that its proof names or not
// at all, in whatever order the interface of its unit has them.
CPPL_TEST(a_library_records_a_mathematical_law_with_its_claims_or_leaves_it_out) {
    const artifact::LawRecord cited = claim("cited", 1);
    const artifact::LawRecord step = claim("whole", 2, &cited, 0);
    const artifact::LawRecord whole = claim("whole", 3, &step, 1);
    const artifact::LawRecord single = claim("single", 4);
    const std::size_t together = cited.evidence.size() + step.evidence.size() + whole.evidence.size();
    const artifact::Interface laws = unit({whole, single, step, cited});

    const artifact::Interface leaves = unit({law("filler", kRoom - together)});
    const obligations::ExportedLaws fits = obligations::joined_laws({&leaves, &laws});
    CPPL_CHECK(left_out(fits) == Names{"single"});
    Names names = recorded(fits);
    std::ranges::sort(names);
    CPPL_CHECK(names == Names({"cited", "filler", "whole", "whole"}));

    // One byte less is not enough for the three claims. Those that fit are
    // recorded where they are laws of their own.
    const artifact::Interface short_of = unit({law("filler", kRoom - together + 1)});
    const obligations::ExportedLaws past = obligations::joined_laws({&short_of, &laws});
    CPPL_CHECK(left_out(past) == Names{"whole"});
    CPPL_CHECK(recorded(past) == Names({"filler", "single", "cited"}));
}

// Laws whose certificates have the same text have one claim. It is recorded
// under the name of each, whichever unit states it.
CPPL_TEST(a_library_records_a_claim_under_the_name_of_each_of_its_laws) {
    const artifact::LawRecord one = claim("one", 1);
    const artifact::LawRecord two = claim("two", 1);
    CPPL_CHECK(one.statement == two.statement);
    artifact::LawRecord further = one;
    further.aliases = {"again"};
    const artifact::Interface first = unit({further});
    const artifact::Interface second = unit({two});
    const obligations::ExportedLaws joined = obligations::joined_laws({&first, &second});
    const artifact::LawRecord all{one.statement, "one", one.evidence, {"again", "two"}};
    CPPL_CHECK(joined.recorded == std::vector{all});
    CPPL_CHECK(left_out(joined).empty());

    // A step of the proofs of two laws has the names of both, whichever of them
    // a certificate that names it belongs to.
    artifact::LawRecord step = claim("near", 1);
    step.aliases = {"far"};
    const artifact::Interface steps = unit({step, claim("near", 2, &step, 0), claim("far", 3, &step, 0)});
    const obligations::ExportedLaws both = obligations::joined_laws({&steps});
    CPPL_CHECK(left_out(both).empty());
    CPPL_CHECK_EQ(both.recorded.size(), std::size_t{3});
    CPPL_CHECK(std::ranges::contains(both.recorded, step));
}

// A claim is a step of one law and the claim of another. Where there is no room
// for the first law, only that one is left out, and its name on the claim does
// not say that a library has it.
CPPL_TEST(a_step_of_a_law_that_is_left_out_is_recorded_for_the_law_that_it_proves) {
    artifact::LawRecord step = claim("whole", 1);
    step.aliases = {"other"};
    const artifact::LawRecord whole = claim("whole", 2, &step, 0);
    const artifact::Interface laws = unit({step, whole});
    CPPL_CHECK(left_out(obligations::joined_laws({&laws})).empty());

    const std::size_t together = step.evidence.size() + whole.evidence.size();
    const artifact::Interface filler = unit({law("filler", kRoom - together + 1)});
    const obligations::ExportedLaws past = obligations::joined_laws({&filler, &laws});
    CPPL_CHECK(left_out(past) == Names{"whole"});
    CPPL_CHECK(recorded(past) == Names({"filler", "whole"}));
    CPPL_CHECK(past.recorded.back().aliases == Names{"other"});

    artifact::Interface part;
    obligations::record_exported(part, past);
    CPPL_CHECK(left_out(obligations::joined_laws({&part})) == Names{"whole"});
    CPPL_CHECK(left_out(obligations::joined_laws({&part, &laws})) == Names{"whole"});
}

// What a report says of a law that an interface leaves out names the interface,
// the law, the bound and the rule. The name of the interface is a path of the
// build and is shown escaped.
CPPL_TEST(a_law_that_an_interface_leaves_out_is_told_by_name_and_rule) {
    obligations::Imports imports;
    imports.omitted = {{"near.cppli", "wide"}, {"far\n.cppli", "long"}, {"late.cppli", "wide"}};
    const std::string bound = "': an interface records at most 16384 claims of laws, with at most 16777216 bytes of "
                              "evidence in all (SPEC.md SCHEMA-100)";
    CPPL_CHECK_EQ(obligations::omitted_law(imports, "wide"), "'near.cppli' leaves out the law 'wide" + bound);
    CPPL_CHECK_EQ(obligations::untaken_claim(imports, "long"), "'far%0A.cppli' leaves out the law 'long" + bound);
    CPPL_CHECK(obligations::omitted_law(imports, "other").empty());
    CPPL_CHECK(obligations::untaken_claim(imports, "other").empty());

    // An interface that holds the claim of a mathematical law says so instead.
    imports.laws = {{"holds.cppli", claim("wide", 1)}};
    CPPL_CHECK(obligations::untaken_claim(imports, "wide").starts_with("'holds.cppli' holds a claim of a "));
    CPPL_CHECK(obligations::untaken_claim(imports, "again").empty());
    imports.laws.front().record.aliases = {"again"};
    CPPL_CHECK(obligations::untaken_claim(imports, "again")
                   .starts_with("'holds.cppli' holds a claim of a mathematical law 'again', but "));
}

// One warning names the first law of the unit's own file that its interface
// leaves out and counts the others. A law of a header brings none, since every
// unit that includes the header has it.
CPPL_TEST(a_unit_is_warned_of_its_own_laws_that_its_interface_leaves_out) {
    const auto warnings = [](const std::vector<obligations::LeftOutLaw>& omitted) {
        cppl::diagnostics::Engine engine;
        cppl::driver::detail::warn_omitted_laws(omitted, engine);
        CPPL_CHECK(!engine.has_errors());
        return engine.diagnostics();
    };
    const obligations::LeftOutLaw header{"far", {"header.hpp", 2, 5}, false};
    const obligations::LeftOutLaw near{"near", {"unit.cpp", 7, 5}, true};
    const obligations::LeftOutLaw next{"next", {"unit.cpp", 9, 5}, true};
    CPPL_CHECK(warnings({}).empty());
    CPPL_CHECK(warnings({header}).empty());

    const auto one = warnings({header, near});
    CPPL_CHECK_EQ(one.size(), std::size_t{1});
    CPPL_CHECK(one.front().location == near.location);
    CPPL_CHECK_EQ(one.front().message,
                  "the verification interface leaves out the law 'near': " + artifact::law_bounds());

    const auto more = warnings({near, header, next, next});
    CPPL_CHECK_EQ(more.size(), std::size_t{1});
    CPPL_CHECK(more.front().location == near.location);
    CPPL_CHECK_EQ(more.front().message,
                  "the verification interface leaves out the law 'near' and 2 more of this file: " +
                      artifact::law_bounds());
}
