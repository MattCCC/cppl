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
namespace {
std::string lower(std::string_view input) {
    return math::elaborate(math::parse(input));
}
bool refuses(std::string_view input) {
    try {
        (void)lower(input);
    } catch (const math::Error& e) {
        return e.line != 0;
    }
    return false;
}
} // namespace
CPPL_TEST(math_preserves_dictionary_and_lexical_parameters) {
    const auto law = lower(R"(
@structure Ops(@Type T) { @Fn<T,T,T> add; T zero; }
@def keep(@Type A, A n) : A = n;
law neutral(@Level u, @Type<u+1> U, U T, @Instance<Ops<T>> m, @Prop P, T x)
    expects (h : P, m.add(x,m.zero) == x)
    proves (keep(T,m.add(x,m.zero)) == x);
@instantiate neutral(0,@Type,@Z,Ops(lambda (@Z x,@Z z){ x + z }, @Z(0)), true) as neutral_int;
)");
    CPPL_CHECK(law.find("law neutral_int(@Z schemaV2) expects ((true) && (((schemaV2 + @Z(0)) == schemaV2)))") !=
               std::string::npos);
    const auto nested = lower(R"(
law p(@Fn<@N,@Prop> pred, @N x) proves (pred(x));
@instantiate p(lambda (@N y){ forall (@N x){ y == x } }) as distinct;
)");
    CPPL_CHECK(nested.find("(schemaV2 == schemaV3)") != std::string::npos);
}
CPPL_TEST(math_keeps_refinements_and_evidence) {
    const auto law = lower(R"(
law read(@Family<@N> F, @N n, F(n) xs, @N i)
expects (h : i < size(xs), at(xs,i,h) == @N(0)) proves (at(xs,i,h) == @N(0));
@instantiate read(family (@N k){ @Sized<@N,k> }) as read_n;
)");
    CPPL_CHECK(law.find("expects ((size(schemaV2) == schemaV1) && ((schemaV3 < size(schemaV2))) && ((at(schemaV2, "
                        "schemaV3) == @N(0))))") != std::string::npos);
    CPPL_CHECK(lower(R"(
law wrap(@Family<@Type> F, @Type T, F(T) xs) proves (size(xs) >= @N(0));
@instantiate wrap(family (@Type A){@Seq<A>},@Z) as wrap_z;
)")
                   .find("@Seq<@Z>") != std::string::npos);
}
CPPL_TEST(math_nominal_matches) {
    const auto law = lower(R"(
@inductive Color { Red; Blue; }
@inductive Count { Zero; Succ(Count); }
law roundtrip(Color c, Count n) proves
  (match (c){ Blue => Blue, Red => Red } == c &&
   match (n){ Zero => Zero, Succ(p) => Succ(p) } == n);
@instantiate roundtrip() as rt;
)");
    CPPL_CHECK(law.find("expects ((schemaV0 < @N(2)))") != std::string::npos);
    CPPL_CHECK(law.find("(schemaV1 - @N(1))") != std::string::npos);
}
CPPL_TEST(math_rejects_bad_specializations) {
    for (std::string_view input :
         {"law x() proves (false);", "law f(@Type T,T x) proves (x==x); @instantiate f(@Type) as bad;",
          "law f(@Level u,@Type<u+1> T) proves (true); @instantiate f(255,@Z) as bad;",
          "law f(@N x,@Type T) proves (true); @instantiate f(@Z) as bad;",
          "law f(@Fn<@N,@N> g) proves (true); @instantiate f(lambda (@N y){@Z(0)}) as bad;",
          "law f(@Family<@N> F) proves (true); @instantiate f(family (@N y){Unknown}) as bad;",
          "@structure M(@Type T){T x; T y;} law f(@Instance<M<@Z>> m) proves (true); @instantiate f(M(@Z(0))) as bad;",
          "law f(@N i,@N j,@Seq<@Z> s) expects(h:i<size(s)) proves (at(s,j,h)==@Z(1)); @instantiate f() as bad;",
          "law f(@N i,@Seq<@Z> s) expects(at(s,i,h)==@Z(1),h:i<size(s)) proves (true); @instantiate f() as bad;",
          "law f(@N i,@N i) proves (true); @instantiate f() as bad;",
          "@def d():@N=d(); law f() proves(d()==@N(0)); @instantiate f() as bad;",
          "law f() proves(d()==@N(0)); @def d():@N=@N(0); @instantiate f() as bad;",
          "@inductive A{X;Y;} law f(A x) proves(match(x){X=>X}==x); @instantiate f() as bad;",
          "@inductive A{X;Y;} law f(A x) proves(match(x){X=>X,X=>Y}==x); @instantiate f() as bad;",
          "@inductive A{X;} @inductive B{Y;} law f(A x) proves(x==Y); @instantiate f() as bad;",
          "@inductive A{X(A);} law f(A x) proves(x==x); @instantiate f() as bad;"})
        CPPL_CHECK(refuses(input));
}
