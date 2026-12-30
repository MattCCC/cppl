// Deterministic malformed-source campaigns through the real lexer, recognizer,
// and projector. Successful recognition is not a verification result.
#include "../fuzz/frontend_properties.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdint>
#include <limits>
#include <string>
#include <string_view>
#include <vector>

namespace {
void exercise(const std::string& input) {
    if (const auto violation = cppl::testing::frontend_properties::examine(input))
        cppl::testing::fail(__FILE__, __LINE__, *violation);
}

const std::vector<std::string> seeds{
    "law l(unsigned x) expects (x == 1u) proves (x == 1u);",
    "proof p(unsigned x) proves (l(x)) { assume h : x == 1u; rewrite h; refl; }",
    "proof q() proves (l(1u)) { apply p(1u); exact p(1u); }",
    "verified unsigned f(unsigned x) ensures (result == x) { unsigned y = x; return y; }",
    "verified pure unsigned f() ensures (result == 0u) {return 0u;}law l() proves (f() == 0u);",
    "namespace N { pure unsigned f(unsigned x) {return x;} law l() proves (f(0u) == 0u); }",
    "struct law {}; law f(); int proof = 1; int verified = 2; int pure = 3;",
    "const char* s = R\"tag(law false() proves (0 == 1); proof p() { })tag\";",
    "// law false() proves (0 == 1);\n/* proof p() proves (q()) {refl;} */",
    "# 19 \"header.hpp\"\n  law l()\n proves (0u == 0u);",
    "#line 4294967295 \"same.cpp\"\r\nlaw l() ensures (0u == 0u);\r\n",
    "verified unsigned f(unsigned x) ensures (result == x) <% unsigned a<:2:> = <%x, x%>; return a<:0:>; %>",
    "verified auto f(unsigned x) -> decltype(x) ensures (result == x) { return x; }",
    "type P = int where (self > 0); verified int f(int x) ensures (result > 0) { return validate<P>(x}) ? x : 1; }",
    "verified int f() ensures (true) { contradiction p([); return 0; }",
};
} // namespace

// SPEC: CXX-001, ERASE-017, ERASE-018. Exercise the oracle itself. The
// second copied region starts at a different offset in each buffer.
CPPL_TEST(the_frontend_oracle_tracks_both_sides_of_a_growing_lowering) {
    using cppl::testing::frontend_properties::check_mapping;
    using cppl::testing::frontend_properties::check_runtime;
    constexpr std::string_view input = "a=R;\nb++";
    cppl::frontend::Projection projection;
    projection.runtime = "a=Replacement;\nb++";
    projection.runtime_lowerings.push_back({{2, 1}, "Replacement"});
    projection.analysis = "a=Probe;\nb++";
    projection.segments = {{0, 0, 2}, {3, 7, 5}};
    CPPL_CHECK(!check_runtime(input, projection));
    CPPL_CHECK(!check_mapping(input, projection));

    projection.runtime.back() = '-';
    CPPL_CHECK(check_runtime(input, projection));
    projection.runtime = "a=Replacement; b++";
    CPPL_CHECK(check_runtime(input, projection));
    projection.runtime = "a=Replacement;\nb+";
    CPPL_CHECK(check_runtime(input, projection));
    projection.analysis.back() = '-';
    CPPL_CHECK(check_mapping(input, projection));
    projection.analysis.back() = '+';
    projection.segments.back().length = std::numeric_limits<std::size_t>::max();
    CPPL_CHECK(check_mapping(input, projection));
}

// SPEC: WORD-004, CXXTYPE-004.
CPPL_TEST(the_frontend_oracle_allows_domain_spelling_only_in_proof_text) {
    using cppl::testing::frontend_properties::check_mapping;
    cppl::frontend::Projection projection;
    projection.segments = {{0, 0, 4}};
    projection.analysis = "$Seq";
    CPPL_CHECK(check_mapping("@Seq", projection));
    projection.proof_only = {{0, 4}};
    CPPL_CHECK(!check_mapping("@Seq", projection));
    projection.proof_only = {{0, 3}};
    CPPL_CHECK(check_mapping("@Seq", projection));
    projection.proof_only = {{0, 4}};
    projection.analysis = "$Tag";
    CPPL_CHECK(check_mapping("@Tag", projection));
}

CPPL_TEST(every_seed_prefix_and_single_byte_deletion_is_safe) {
    for (const auto& seed : seeds) {
        for (std::size_t size = 0; size <= seed.size(); ++size) {
            exercise(seed.substr(0, size));
            if (size < seed.size()) {
                auto deleted = seed;
                deleted.erase(size, 1);
                exercise(deleted);
            }
        }
    }
}

CPPL_TEST(deterministic_byte_mutations_preserve_frontend_boundaries) {
    std::uint64_t state = 0x71b8906ce14d352aULL;
    const auto next = [&]() {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        return state;
    };
    const std::string bytes = std::string("{}();:\"'/*\\\r\n\t#,_0a") + '\0' + '\xff';
    for (unsigned sample = 0; sample < 4000; ++sample) {
        auto input = seeds[next() % seeds.size()];
        for (unsigned mutation = 0; mutation < 1 + sample % 5; ++mutation) {
            const auto at = static_cast<std::size_t>(next() % (input.size() + 1));
            input.insert(at, 1, bytes[next() % bytes.size()]);
        }
        exercise(input);
    }
}

CPPL_TEST(long_tokens_and_deep_or_incomplete_source_do_not_crash) {
    const std::string name(32768, 'x');
    exercise("law " + name + "() ensures (0u == 0u);");
    exercise("proof " + name + "() proves (l()) { refl; }");
    exercise("law l() proves (" + std::string(2048, '(') + "0u == 0u" + std::string(2048, ')') + ");");
    exercise("proof p() proves (l()) { exact q(" + std::string(2048, '('));
    std::string repeated;
    for (unsigned i = 0; i < 300; ++i)
        repeated += "#line 1 \"same.cpp\"\nlaw l() ensures (0u == 0u);\n";
    exercise(repeated);
}
