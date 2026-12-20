// SPEC: SCHEMA-001, SCHEMA-002, SCHEMA-003, SCHEMA-004, SCHEMA-005,
// SCHEMA-006, SCHEMA-007, SCHEMA-008
#include "../../compiler/driver/src/math_schema.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <string>
#include <string_view>

namespace {
namespace math = cppl::driver::math;
bool syntax_error(std::string_view text) {
    try {
        (void)math::parse(text);
    } catch (const math::Error& e) {
        return e.line != 0;
    }
    return false;
}
} // namespace
CPPL_TEST(math_preserves_each_binder_and_premise) {
    const auto unit = math::parse(R"(
law inspect(@Level u, @Type<u> T, @Fn<T,T> f, @Seq<T> xs, @N i)
    expects (h : i < size(xs), ok : true)
    proves (f(at(xs,i,h)) == at(xs,i,h));
@instantiate inspect(0,@Z,lambda (@Z value) {value}) as inspect_integer;
)");
    CPPL_CHECK_EQ(unit.parts.size(), std::size_t{2});
    CPPL_CHECK_EQ(unit[0][0].parts.size(), std::size_t{5});
    CPPL_CHECK_EQ(unit[0][1].parts.size(), std::size_t{2});
    CPPL_CHECK_EQ(unit[0][1][0].text, "h");
    CPPL_CHECK(unit[1][0][2].form == math::Form::Lambda);
}
CPPL_TEST(math_has_no_cpp_or_trusted_escape) {
    for (std::string_view input : {"trusted law x() proves (false);", "law f() proves ();",
                                   "law x() proves (true); #include", "law y(@N x) proves (x == x); int x;",
                                   "@def bad(@Z a) : @Z = a; /* x */", "@instantiate x(lambda (@N i){ i }) as ;",
                                   "law f() expects (h : true, ) proves (true);", "law y(@N x) proves (x == 01);"}) {
        CPPL_CHECK(syntax_error(input));
    }
    CPPL_CHECK(syntax_error("law deep() proves (" + std::string(512, '!') + "true);"));
    CPPL_CHECK(syntax_error("law deep() proves (" + std::string(50000, '(')));
    CPPL_CHECK(syntax_error(std::string(1048577, ' ')));
}
