// SPEC: SCHEMA-029, SCHEMA-085, SCHEMA-094.
// The scalar observation reading requires, for an equality of reads or
// calls at a type without a scalar reading, the equality of their operands,
// and falsity when the collections or functions differ.
#include "cppl/artifact/evidence.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <expected>
#include <string>
#include <utility>
#include <vector>

namespace {
namespace a = cppl::artifact;
using N = a::SchemaNode;

const N natural{"natural"}, rigid{"rigid", 0}, sort{"sort"}, top{"top"}, bottom{"bottom"};

N ref(std::size_t slot) {
    return {"ref", slot};
}

N eq(N a, N b) {
    return {"eq", 0, {std::move(a), std::move(b)}};
}

N lt(N a, N b) {
    return {"lt", 0, {std::move(a), std::move(b)}};
}

N size(N s) {
    return {"size", 0, {std::move(s)}};
}

N read(N s, N i, std::size_t witness) {
    return {"at", 0, {std::move(s), std::move(i), N{"witness", witness}}};
}

N named(N p) {
    return {"named", 0, {std::move(p)}};
}

// The congruent scalar reading is the second bit of the slot.
std::expected<a::SchemaClaim, std::string> numeric(std::vector<N> context, std::vector<N> given, N goal,
                                                   std::size_t slot = 2) {
    const N law{"numeric",
                slot,
                {N{"context", 0, std::move(context)}, N{"given", 0, std::move(given)}, std::move(goal), N{"direct"}}};
    return a::reduce_schema(a::encode_schema(law), {});
}

// `s, t : seq<T>` at slots 1 and 2, `i, j : @N` at slots 3 and 4, each
// index below the size of `s` and of `t` by a named premise, and `i`
// below the size of `s` once more.
const std::vector<N> sequences{sort, N{"seq", 0, {rigid}}, N{"seq", 0, {rigid}}, natural, natural};
const std::vector<N> bounds{named(lt(ref(3), size(ref(1)))), named(lt(ref(4), size(ref(1)))),
                            named(lt(ref(3), size(ref(2)))), named(lt(ref(4), size(ref(2)))),
                            named(lt(ref(3), size(ref(1))))};
} // namespace

CPPL_TEST(an_equality_of_reads_of_one_sequence_requires_equal_indices) {
    const auto reads = numeric(sequences, bounds, eq(read(ref(1), ref(3), 0), read(ref(1), ref(4), 1)));
    const auto indices = numeric(sequences, bounds, eq(ref(3), ref(4)));
    CPPL_CHECK(reads && indices);
    CPPL_CHECK(reads->goal == indices->goal);
    // Two witnesses of one read give one value: nothing is required.
    const auto same = numeric(sequences, bounds, eq(read(ref(1), ref(3), 0), read(ref(1), ref(3), 4)));
    const auto truth = numeric(sequences, bounds, top);
    CPPL_CHECK(same && truth && same->goal == truth->goal);
}

CPPL_TEST(an_equality_of_reads_of_two_sequences_requires_falsity) {
    const auto reads = numeric(sequences, bounds, eq(read(ref(1), ref(3), 0), read(ref(2), ref(3), 2)));
    const auto falsity = numeric(sequences, bounds, bottom);
    CPPL_CHECK(reads && falsity);
    CPPL_CHECK(reads->goal == falsity->goal);
    // An equation between the sequences in force joins them.
    auto joined = bounds;
    joined.push_back(eq(ref(1), ref(2)));
    const auto related = numeric(sequences, joined, eq(read(ref(1), ref(3), 0), read(ref(2), ref(4), 3)));
    const auto indices = numeric(sequences, joined, eq(ref(3), ref(4)));
    CPPL_CHECK(related && indices && related->goal == indices->goal);
}

CPPL_TEST(an_equality_of_calls_of_one_function_requires_equal_arguments) {
    // `f : @Fn<@N, T>`, `g : @Fn<@N, T>`, `h : @Fn<T, T>`, `i, j : @N`.
    const std::vector<N> context{
        sort, N{"fn", 0, {natural, rigid}}, N{"fn", 0, {natural, rigid}}, N{"fn", 0, {rigid, rigid}}, natural, natural};
    const N fi{"call", 1, {ref(4)}}, fj{"call", 1, {ref(5)}}, gi{"call", 2, {ref(4)}};
    const auto calls = numeric(context, {}, eq(fi, fj));
    const auto arguments = numeric(context, {}, eq(ref(4), ref(5)));
    CPPL_CHECK(calls && arguments && calls->goal == arguments->goal);
    // Below another call: `h(f(i)) == h(f(j))` requires `i == j` as well.
    const auto nested = numeric(context, {}, eq(N{"call", 3, {fi}}, N{"call", 3, {fj}}));
    CPPL_CHECK(nested && nested->goal == arguments->goal);
    // Another function, or an argument of a type without a scalar reading
    // that no equation relates, requires falsity.
    const auto falsity = numeric(context, {}, bottom);
    const auto other = numeric(context, {}, eq(fi, gi));
    CPPL_CHECK(other && falsity && other->goal == falsity->goal);
    const auto opaque = numeric(context, {}, eq(N{"call", 3, {fi}}, N{"call", 3, {gi}}));
    CPPL_CHECK(opaque && opaque->goal == falsity->goal);
}

CPPL_TEST(an_equality_of_reads_that_is_decided_still_needs_a_path) {
    const N same_reads = eq(read(ref(1), ref(3), 0), read(ref(1), ref(4), 1));
    // Under `<==>` the equality is required and assumed at once: equal
    // indices would not follow from equal reads.
    const auto decided = numeric(sequences, bounds, N{"iff", 0, {same_reads, eq(ref(3), ref(4))}});
    CPPL_CHECK(!decided);
    CPPL_CHECK(decided.error() == "unproved non-scalar observation equality");
    // The plain scalar reading requires an equation in force.
    const auto plain = numeric(sequences, bounds, same_reads, 0);
    CPPL_CHECK(!plain);
    CPPL_CHECK(plain.error() == "unproved non-scalar observation equality");
    const auto mixed = numeric(sequences, bounds, same_reads, 1);
    CPPL_CHECK(!mixed);
    CPPL_CHECK(mixed.error() == "unproved non-scalar observation equality");
    CPPL_CHECK(numeric(sequences, bounds, same_reads, 3).has_value());
    CPPL_CHECK(!numeric(sequences, bounds, same_reads, 4));
}

CPPL_TEST(the_congruent_reading_splits_a_conjunction_only_to_reach_a_universal) {
    // `forall k < size(s). k == k && i == i`: one branch per side of the
    // outer conjunction, none inside the universal.
    const N k{"ref", 5};
    const N inner{"and", 0, {eq(k, k), eq(ref(3), ref(3))}};
    const N universal{"all", 0, {natural, N{"imp", 0, {lt(k, size(ref(1))), inner}}}};
    const N goal{"and", 0, {eq(ref(3), ref(3)), universal}};
    CPPL_CHECK(numeric(sequences, bounds, goal).has_value());
    // Seven nested conjunctions inside the universal would be eight
    // branches beyond the first split in the plain reading.
    N deep = inner;
    for (int i = 0; i < 7; ++i)
        deep = N{"and", 0, {deep, eq(ref(4), ref(4))}};
    const N wide{"and", 0, {eq(ref(3), ref(3)), N{"all", 0, {natural, N{"imp", 0, {lt(k, size(ref(1))), deep}}}}}};
    CPPL_CHECK(numeric(sequences, bounds, wide).has_value());
    const auto plain = numeric(sequences, bounds, wide, 0);
    CPPL_CHECK(!plain);
    CPPL_CHECK(plain.error() == "quantified branch limit");
}

CPPL_TEST(an_instance_of_a_universal_equation_in_force_relates_its_two_sides) {
    // `s : seq<T>`, `h, g : @Fn<T, T>`, `i : @N` below the size of `s`. No
    // elimination reaches a read, so only the instance at `s[i]` of
    // `forall x. h(x) == x` relates `h(s[i])` and `s[i]`.
    const std::vector<N> context{sort, N{"seq", 0, {rigid}}, N{"fn", 0, {rigid, rigid}}, N{"fn", 0, {rigid, rigid}},
                                 natural};
    const N x = ref(5);
    const N bound = named(lt(ref(4), size(ref(1))));
    const N element = read(ref(1), ref(4), 0);
    const N goal = eq(N{"call", 2, {element}}, element);
    const N identity{"all", 0, {rigid, eq(N{"call", 2, {x}}, x)}};
    const auto related = numeric(context, {bound, identity}, goal);
    const auto truth = numeric(context, {bound, identity}, top);
    CPPL_CHECK(related && truth && related->goal == truth->goal);
    // The plain scalar reading has no instance at a read.
    CPPL_CHECK(!numeric(context, {bound, identity}, goal, 0));
    // The equation of another function relates nothing: falsity.
    const N other{"all", 0, {rigid, eq(N{"call", 3, {x}}, x)}};
    const auto unrelated = numeric(context, {bound, other}, goal);
    const auto falsity = numeric(context, {bound, other}, bottom);
    CPPL_CHECK(unrelated && falsity && unrelated->goal == falsity->goal);
}

CPPL_TEST(a_term_from_under_a_binder_gives_no_instance_of_a_universal_equation) {
    // `G : @Fn<@Fn<@N, @N>, T>`, `H : @Fn<@N, T>`, `K : @Fn<@Fn<@N, @N>, @N>`
    // and `forall x. G(a => x) == H(x)` in force: `x` is slot 4 and `a` is
    // slot 5 there, and a binder of a term of the context is slot 4.
    const N unary{"fn", 0, {natural, natural}};
    const std::vector<N> context{sort, N{"fn", 0, {unary, rigid}}, N{"fn", 0, {natural, rigid}},
                                 N{"fn", 0, {unary, natural}}};
    const auto lambda = [](N body) {
        return N{"lambda", 0, {N{"params", 0, {natural}}, std::move(body)}};
    };
    const N constant{"all", 0, {natural, eq(N{"call", 1, {lambda(ref(4))}}, N{"call", 2, {ref(4)}})}};
    const auto truth = numeric(context, {constant}, top);
    const auto falsity = numeric(context, {constant}, bottom);
    CPPL_CHECK(truth && falsity);
    // `K(b => b)` in the context, and the same function under the binder
    // `a`, where its own binder `b` is slot 5.
    const N identity{"call", 3, {lambda(ref(4))}}, below{"call", 3, {lambda(ref(5))}};
    const N right{"call", 2, {identity}};
    // The instance at `K(b => b)` is `G(a => K(b => b)) == H(K(b => b))`.
    const auto instance = numeric(context, {constant}, eq(N{"call", 1, {lambda(below)}}, right));
    CPPL_CHECK(instance && instance->goal == truth->goal);
    // `G(a => K(b => a))` holds, where the equation holds `x`, the nodes
    // of `K(b => b)`. They read `a` there: it is no instance.
    const auto capture = numeric(context, {constant}, eq(N{"call", 1, {lambda(identity)}}, right));
    CPPL_CHECK(capture && capture->goal == falsity->goal);
}

CPPL_TEST(the_search_for_a_sufficient_condition_is_bounded_for_the_sequent) {
    // `s, t : seq<T>`, `i : @N` below both sizes, and `count` functions
    // `g : @Fn<T, T>` with `forall x. x == g(x)` in force: every term is
    // one side of an instance of every equation.
    const auto reads = [](std::size_t count) {
        std::vector<N> context{sort, N{"seq", 0, {rigid}}, N{"seq", 0, {rigid}}, natural};
        std::vector<N> given{named(lt(ref(3), size(ref(1)))), named(lt(ref(3), size(ref(2))))};
        for (std::size_t g = 0; g < count; ++g)
            context.push_back(N{"fn", 0, {rigid, rigid}});
        const N x = ref(context.size());
        for (std::size_t g = 0; g < count; ++g)
            given.push_back(N{"all", 0, {rigid, eq(x, N{"call", 4 + g, {x}})}});
        auto falsity = numeric(context, given, bottom);
        auto claim = numeric(context, given, eq(read(ref(1), ref(3), 0), read(ref(2), ref(3), 1)));
        return std::pair{std::move(claim), std::move(falsity)};
    };
    // One equation relates the reads of two sequences to nothing.
    const auto [one, falsity] = reads(1);
    CPPL_CHECK(one && falsity && one->goal == falsity->goal);
    // Eight equations offer 17 instances at each of four depths.
    const auto [eight, unused] = reads(8);
    CPPL_CHECK(unused.has_value());
    CPPL_CHECK(!eight);
}
