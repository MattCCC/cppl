// SPEC: SCHEMA-007, SCHEMA-031, SCHEMA-032, SCHEMA-067.
#include "cppl/artifact/evidence.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <expected>
#include <limits>
#include <string>
#include <vector>

namespace {
using N = cppl::artifact::SchemaNode;

bool well_formed(const N& statement) {
    return cppl::artifact::reduce_schema(cppl::artifact::encode_schema(statement), {}).has_value();
}

const N count{"data", 0, {N{"name_Count"}, N{"variant", 0, {N{"name_Zero"}}}, N{"variant", 1, {N{"name_Succ"}}}}};
const N zero{"ctor", 0, {count}};
const N pattern{"match", 0, {zero, N{"step", 1, {N{"name_Succ"}, N{"ref", 0}}}, N{"arm", 0, {N{"name_Zero"}, zero}}}};

N statement(const N& expression) {
    return {"law", 0, {N{"context"}, N{"given"}, N{"eq", 0, {expression, zero}}, N{"direct"}}};
}
} // namespace

CPPL_TEST(typed_match_rejects_malformed_unselected_branches_before_reduction) {
    CPPL_CHECK(well_formed(statement(pattern)));
    auto check_field = [](const N& body) {
        auto expr = pattern;
        expr.parts[1].parts[1] = body;
        return well_formed(statement(expr));
    };
    CPPL_CHECK(!check_field(N{"ref", 1}));
    CPPL_CHECK(!check_field(N{"int_lit", 1}));
    CPPL_CHECK(!check_field(N{"ctor", 1, {count}}));
    CPPL_CHECK(!check_field(N{"ctor", 0, {count, zero}}));
    CPPL_CHECK(!check_field(N{"ctor", 1, {count, N{"nat_lit"}}}));
    CPPL_CHECK(!check_field(N{"ctor", std::numeric_limits<std::size_t>::max(), {count}}));
    auto expr = pattern;
    expr.parts[1].parts[0] = N{"name_Zero"};
    CPPL_CHECK(!well_formed(statement(expr)));
    expr = pattern;
    expr.parts[1] = expr.parts[2];
    CPPL_CHECK(!well_formed(statement(expr)));
    expr.parts.pop_back();
    CPPL_CHECK(!well_formed(statement(expr)));
    expr = pattern;
    expr.parts[1].tag = "arm";
    CPPL_CHECK(!well_formed(statement(expr)));
    expr = pattern;
    expr.parts[1].slot = std::numeric_limits<std::size_t>::max();
    CPPL_CHECK(!well_formed(statement(expr)));
}

CPPL_TEST(typed_nominals_reject_competing_declarations_and_non_free_chains) {
    const auto valid = [](const N& data) {
        auto law = statement(zero);
        law.parts[0].parts.push_back(data);
        return well_formed(law);
    };
    CPPL_CHECK(valid(count));
    auto altered = count;
    altered.parts[2].slot = 0;
    CPPL_CHECK(!valid(altered));
    altered = count;
    altered.parts[0] = N{"name_Shared"};
    CPPL_CHECK(!valid(altered));
    altered.parts[1].parts[0] = N{"name_First"};
    altered.parts[2].parts[0] = N{"name_Next"};
    CPPL_CHECK(valid(altered));
    altered.parts[1].slot = 1;
    CPPL_CHECK(!valid(altered));
    altered.parts[1].slot = 0;
    altered.parts[2].slot = 2;
    CPPL_CHECK(!valid(altered));
    altered.parts.resize(1);
    CPPL_CHECK(!valid(altered));
    for (std::size_t i = 0; i != 128; ++i)
        altered.parts.push_back({"variant", 0, {N{"name_V" + std::to_string(i)}}});
    CPPL_CHECK(valid(altered));
    altered.parts.push_back({"variant", 0, {N{"name_Excess"}}});
    CPPL_CHECK(!valid(altered));
}
