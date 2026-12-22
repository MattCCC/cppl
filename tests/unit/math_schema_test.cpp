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
// SPEC: SCHEMA-066, SCHEMA-068, SCHEMA-069
CPPL_TEST(math_general_observations_are_unique_ordered_and_typed) {
    const auto law = math::parse("law nested(@Type T,@Fn<T,T> f,@Fn<T,T> g,T x,T y) expects(x==y) "
                                 "proves(g(f(x))==g(f(y)) && f(x)==f(y));");
    const auto result = math::general_law(law[0]);
    CPPL_CHECK_EQ(result,
                  "law nested(@Map<@Z, @Z> schemaV0, @Map<@Z, @Z> schemaV1, @Z schemaV2, @Z schemaV3) "
                  "expects (contains(schemaV0, schemaV2) && contains(schemaV1, at(schemaV0, schemaV2)) && "
                  "contains(schemaV0, schemaV3) && contains(schemaV1, at(schemaV0, schemaV3)) && "
                  "((schemaV2 == schemaV3))) proves (((at(schemaV1, at(schemaV0, schemaV2)) == "
                  "at(schemaV1, at(schemaV0, schemaV3))) && (at(schemaV0, schemaV2) == at(schemaV0, schemaV3))));");
    CPPL_CHECK_EQ(result, math::general_law(law[0]));
}

CPPL_TEST(math_general_sort_checks_precede_first_order_representation) {
    for (const std::string_view input :
         {"law bad(@Type A,@Type B,A x,B y) proves(x==y);", "law bad(@Type A,@Fn<A,A> f,@Fn<A,A> g) proves(f==g);",
          "law bad(@Type A,@Type B,@Fn<A,A> f,B x) proves(f(x)==x);", "law bad(@Type A,A x) proves(x==@Z(0));",
          "law bad(@Type A,A x) proves(x<x);", "law bad(@Fn<@Z,@Z> f,@Z x) proves(f(x,x)==x);",
          "law bad(@Type A,@Fn<A,A> f,A x) proves(contains(f,x));",
          "law bad(@Type T,@Fn<T,T> f) proves(exists(T x){f(x)==x});", "law bad(@Prop P) proves(P || !P);"}) {
        const auto law = math::parse(input);
        bool rejected = false;
        try {
            (void)math::general_law(law[0]);
        } catch (const math::Error& e) {
            rejected = e.line == 1;
        }
        CPPL_CHECK(rejected);
    }
}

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
// SPEC: SCHEMA-015, SCHEMA-016. Keyword recognition is local to math syntax.
CPPL_TEST(math_keywords_and_unqualified_observations) {
    for (const std::string word :
         {"law", "as", "expects", "proves", "bool", "true", "false", "lambda", "family", "forall", "exists", "match"}) {
        CPPL_CHECK(syntax_error("law " + word + "() proves(true);"));
        CPPL_CHECK(syntax_error("law f(@N " + word + ") proves(true);"));
        CPPL_CHECK(syntax_error("law f() expects(" + word + " : true) proves(true);"));
        CPPL_CHECK(syntax_error("@structure R(@Type T) { T " + word + "; }"));
        CPPL_CHECK(syntax_error("law f() proves(match(x){C(" + word + ")=>true});"));
        CPPL_CHECK(!syntax_error("law " + word + "0(bool b) proves(true || false);"));
    }
    CPPL_CHECK(!syntax_error("law f(@Type T,T size,T at) proves(size==at);"));
}
// SPEC: COLLECTION-002. A literal is a collection type whose last part lists
// its elements, or that list alone, and takes postfix operators like a name.
CPPL_TEST(math_parses_collection_literals) {
    const auto subject = [](const std::string& text) {
        return math::parse("law f(@N k) proves(" + text + "==k);")[0][2][0];
    };
    const auto pair = subject("@Seq<@N>{k,k}");
    CPPL_CHECK(pair.form == math::Form::Type);
    CPPL_CHECK_EQ(pair.text, "@Seq");
    CPPL_CHECK_EQ(pair.parts.size(), std::size_t{2});
    CPPL_CHECK(pair[1].form == math::Form::List);
    CPPL_CHECK_EQ(pair[1].text, "{");
    CPPL_CHECK_EQ(pair[1].parts.size(), std::size_t{2});
    const auto map = subject("@Map<@N,@Z>{}");
    CPPL_CHECK_EQ(map.parts.size(), std::size_t{3});
    CPPL_CHECK_EQ(map[2].text, "{");
    CPPL_CHECK(map[2].parts.empty());
    const auto untyped = subject("{}");
    CPPL_CHECK(untyped.form == math::Form::List);
    CPPL_CHECK_EQ(untyped.text, "{");
    const auto read = subject("@Set<@Seq<@N>>{{}}[k]");
    CPPL_CHECK(read.form == math::Form::Index);
    CPPL_CHECK_EQ(read[0][1][0].text, "{");
    const auto size = subject("{}.size()");
    CPPL_CHECK(size.form == math::Form::Member);
    CPPL_CHECK(size[0].form == math::Form::List);

    const auto reason = [](std::string_view text) -> std::string {
        try {
            (void)math::general_law(math::parse(text)[0]);
        } catch (const math::Error& e) {
            return e.what();
        }
        return {};
    };
    CPPL_CHECK(reason("law f(@N k) proves({k}==k);").starts_with("a collection literal without its type is empty"));
    CPPL_CHECK(reason("law f(@N k) proves(@Map<@N,@Z>{k}==k);").starts_with("a map literal is empty"));
    // The expansion to a first-order Law reads no literal.
    CPPL_CHECK(reason("law f(@Z x) proves(@Seq<@Z>{x}==@Seq<@Z>{x});")
                   .starts_with("a collection literal is read only in a typed Law"));
    for (const std::string_view input :
         {"law f(@N k) proves(@Seq<@N>{k,}==k);", "law f(@N k) proves(@Seq<@N>{k k}==k);",
          "law f(@N k) proves(@Seq<@N>{k==k);", "law f(@N k) proves(@N{k}==k);", "law f(@N k) proves(@Fin<k>{k}==k);"})
        CPPL_CHECK(syntax_error(input));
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
// SPEC: SCHEMA-018. A bound value can share an intrinsic spelling. A
// call with that spelling would have two possible resolutions.
CPPL_TEST(math_resolves_observation_names_in_call_position) {
    CPPL_CHECK(!refuses("law f(@N size,@N at) proves(size==at); @instantiate f() as simple;"));
    CPPL_CHECK(refuses("law f(@Fn<@N,@N> size,@N a) proves(size(a)==a); "
                       "@instantiate f(lambda(@N x){x}) as shadow;"));
    CPPL_CHECK(refuses("law f(@Fn<@N,@N> at,@N a) proves(at(a)==a); "
                       "@instantiate f(lambda(@N x){x}) as shadow;"));
}
// SPEC: SCHEMA-019, SCHEMA-021, SCHEMA-022, SCHEMA-023, SCHEMA-052, SCHEMA-053
// Match the exact instance field, its level, the expanded operation and
// the ordered result of substitution beneath a binder with the same name.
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
// SPEC: SCHEMA-025, SCHEMA-026, SCHEMA-042, SCHEMA-050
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
// SPEC: SCHEMA-020, SCHEMA-024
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
// SPEC: SCHEMA-009, SCHEMA-010, SCHEMA-011, SCHEMA-012
// SPEC: SCHEMA-031
CPPL_TEST(math_checks_dependent_domains_at_each_application) {
    const auto result = lower(R"(
law paired(@Sigma(@N n){@Sized<@Z,n>} p, @Pi(@N k, @Sized<@Z,k> s){@N} f)
  proves (f(fst(p),snd(p)) == fst(p));
@instantiate paired(lambda (@N k,@Sized<@Z,k> xs){size(xs)}) as paired_size;
law positive(@Subtype(@Z x){x > @Z(0)} p) proves (value(p) > @Z(0));
@instantiate positive() as positive_int;
law index(@N n,@Fin<n> i) proves (value(i)<n);
@instantiate index() as bound;
law transportLength(@N n, @N m,@Sized<@Z,n> s) expects(h : n == m)
 proves (heq(down(up(transport(s,m,h),0,1),0,1),transport(s,m,h)));
@instantiate transportLength() as sized;
)");
    CPPL_CHECK(result.find("expects ((size(schemaV1) == schemaV0))") != std::string::npos);
    CPPL_CHECK(result.find("expects (((schemaV0 > @Z(0))))") != std::string::npos);
    CPPL_CHECK(result.find("expects ((schemaV1 < schemaV0))") != std::string::npos);
    CPPL_CHECK(result.find("(size(schemaV2) == schemaV0) && ((schemaV0 == schemaV1))") != std::string::npos);
}
CPPL_TEST(math_checks_quotient_obligations_separately) {
    const auto source = lower(R"(
@quotient Q(@Z x,@Z y) = x == y;
@lift plusOne(Q x) : @Z = x + @Z(1);
law f(Q x,Q y) expects (x==y) proves (plusOne(x)==plusOne(y));
@instantiate f() as congruent;
)");
    for (const std::string_view name : {"QReflexive", "QSymmetric", "QTransitive", "plusOneIndependent", "congruent"})
        CPPL_CHECK(source.find(name) != std::string::npos);
}
CPPL_TEST(math_forbids_stale_proofs_and_projection_confusion) {
    for (std::string_view input :
         {"law f(@N n,@N m,@Sized<@Z,n> xs) expects(h:m==n) proves(size(transport(xs,m,h))==m); @instantiate f() as x;",
          "law f(@N n,@N m,@Sized<@Z,n> xs) proves(size(transport(xs,m,z))==m); @instantiate f() as x;",
          "law f(@N n,@Z m) proves(heq(n,m)); @instantiate f() as x;",
          "law f(@N n) proves(down(up(n,0,1),0,2)==n); @instantiate f() as x;",
          "law f(@N n) proves(holds(decide(forall (@N x){x==n}))); @instantiate f() as x;",
          "law f(@Seq<@Z> s,@N i) proves(branch(i<size(s),h,@Z(0),at(s,i,h))==@Z(0)); @instantiate f() as x;",
          "law f(@Seq<@Z> s,@N i) proves(branch(i<size(s),h,at(s,i,h),@Z(0))==at(s,i,h)); @instantiate f() as x;",
          ("law f(@Pi(@N i,@Sized<@Z,i> xs){@N} g) proves(true); @instantiate f(lambda (@N i,@Seq<@Z> s){size(s)}) as "
           "x;"),
          "law f(@Sigma(@N i){@Sized<@Z,i>} p) proves(fst(p)==snd(p)); @instantiate f() as x;",
          "@quotient Q(@Z a,@Z b)=a==b; law f(Q x) proves(value(x)==@Z(1)); @instantiate f() as y;",
          "@quotient Q(@Z a,@N b)=true; law f(Q x) proves(x==x); @instantiate f() as y;",
          "@quotient Q(@Z a,@Z b)=true; @lift f(Q x):@Z=x; law t(@Z x) proves(f(x)==x); @instantiate t() as y;"})
        CPPL_CHECK(refuses(input));
}
// SPEC: SCHEMA-013 SCHEMA-014
CPPL_TEST(math_total_models_preserve_conditions) {
    auto law = lower(R"(
law residue(@Z a, @Z b) proves(euclidMod(a,b) == truncMod(a,b));
@instantiate residue() as model;
)");
    CPPL_CHECK(law.find("((schemaV1 == @Z(0)) ? schemaV0 : ") != std::string::npos);
    CPPL_CHECK(law.find("((schemaV0 < @Z(0)) && ((schemaV0 % schemaV1) != @Z(0)))") != std::string::npos);
    CPPL_CHECK(law.find("((schemaV1 > @Z(0)) ? schemaV1 : (-schemaV1))") != std::string::npos);
    CPPL_CHECK(law.find("expects") == std::string::npos);
    auto lookup = lower(R"(
law read(@Map<@N,@Z> m,@N k,@Set<@Z> s)
 expects(h:contains(m,k)) proves(contains(s,at(m,k,h)));
@instantiate read() as mapped;
)");
    CPPL_CHECK(lookup.find("expects ((contains(schemaV0, schemaV1)))") != std::string::npos);
    CPPL_CHECK(lookup.find("contains(schemaV2, at(schemaV0, schemaV1))") != std::string::npos);
}
// SPEC: SCHEMA-028
CPPL_TEST(math_decisions_include_only_scalar_models) {
    auto law = lower(R"(
law divides(@N d,@N n) proves(holds(decide(natMod(n,d)==@N(0))));
@instantiate divides() as dividesCase;
)");
    CPPL_CHECK(law.find("schemaV1 % schemaV0") != std::string::npos);
    auto observed = lower(R"(
law bound(@Subtype(@N n){@N(0)<n} p,@Seq<@Z> s)
 proves(holds(decide(value(p)<=size(s))));
@instantiate bound() as sizeOrder;
)");
    CPPL_CHECK(observed.find("expects (((@N(0) < schemaV0)))") != std::string::npos);
    CPPL_CHECK(observed.find("(schemaV0 <= size(schemaV1))") != std::string::npos);
    CPPL_CHECK(refuses("law f(@N n) proves(holds(decide(value(n)==n))); @instantiate f() as y;"));
    CPPL_CHECK(refuses("law f(@N n) proves(holds(decide(size(n)==n))); @instantiate f() as y;"));
    CPPL_CHECK(refuses("law f(@Set<@N> s, @N x) proves(holds(decide(contains(s,x)))); @instantiate f() as y;"));
    CPPL_CHECK(refuses("law f(@N x) proves(holds(decide(natSub(x,(forall (@N y){y==x} ? @N(1) : @N(0)))==x))); "
                       "@instantiate f() as y;"));
}
CPPL_TEST(math_rejects_mismatched_models) {
    for (auto input :
         {"law f(@N a) proves(truncDiv(a,a)==a); @instantiate f() as x;",
          "law f(@Z a) proves(natSub(a,a)==a); @instantiate f() as x;",
          "law f(@Z a) proves(euclidDiv(a)==a); @instantiate f() as x;",
          "law f(@Map<@Z,@Z> m,@Z a) proves(at(m,a,h)==a); @instantiate f() as x;",
          ("law f(@Map<@Z,@Z> m,@Map<@Z,@Z> n,@Z a) expects(h:contains(n,a)) proves(at(m,a,h)==a); @instantiate f() as "
           "x;"),
          "law f(@Map<@Z,@N> m,@Z a,@Z b) expects(h:contains(m,b)) proves(at(m,a,h)==@N(0)); @instantiate f() as x;",
          "law f(@Set<@N> s,@Z a) proves(contains(s,a)); @instantiate f() as x;",
          "law f(@Map<@N,@N> m) proves(size(m)==@N(1)); @instantiate f() as x;",
          "law f(@Set<@Seq<@N>> s) proves(s==s); @instantiate f() as x;",
          "law f(@Set<@Z> s,@Z a) expects(h:contains(s,a)) proves(at(s,a,h)==a); @instantiate f() as x;"})
        CPPL_CHECK(refuses(input));
}
