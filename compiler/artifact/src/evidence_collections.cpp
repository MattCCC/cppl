// SPEC: SCHEMA-005, SCHEMA-014, SCHEMA-028, SCHEMA-031, SCHEMA-066.
// Interpret comparisons before any scalar lowering. No branch decision
// or value of an arbitrary rigid type is manufactured by this pass.
#include "cppl/artifact/evidence.hpp"
#include "evidence_definitions.hpp"
#include "evidence_quantifiers.hpp"

#include <cstddef>
#include <optional>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {
namespace {
using N = SchemaNode;

bool form(const N& n, std::string_view tag, std::size_t arity) {
    return n.tag == tag && !n.slot && n.parts.size() == arity;
}

const N& strip_zero(const N& term) {
    const auto* t = &term;
    while (form(*t, "add", 2)) {
        if (t->parts[0] == N{"nat_lit"})
            t = &t->parts[1];
        else if (t->parts[1] == N{"nat_lit"})
            t = &t->parts[0];
        else
            break;
    }
    return *t;
}

struct Count {
    N condition;
    N amount;
};

N positive(const Count& c) {
    if (c.amount.tag != "nat_lit")
        return {"and", 0, {c.condition, N{"lt", 0, {N{"nat_lit"}, c.amount}}}};
    return c.amount.slot ? c.condition : N{"bottom"};
}

// At every positive threshold k, P and k <= m imply Q and k <= n
// precisely when the implication holds at the largest threshold m.
N included(const Count& left, const Count& right) {
    if (left.amount == N{"nat_lit"})
        return {"top"};
    if (right.amount == N{"nat_lit"})
        return {"imp", 0, {positive(left), N{"bottom"}}};
    auto result = right.condition;
    if (left.amount != right.amount)
        result = N{"and", 0, {result, N{"le", 0, {left.amount, right.amount}}}};
    return {"imp", 0, {positive(left), result}};
}
} // namespace

// Called only for a checked, unconditional premise in the original
// telescope. Both arguments must range independently over the same T.
void TypedDefinitions::reflection(const N& premise, const Telescope& context) {
    if (!form(premise, "all", 2) || premise.parts[0].tag != "rigid")
        return;
    const auto& type = premise.parts[0];
    const auto& inner = premise.parts[1];
    if (!form(inner, "all", 2) || inner.parts[0] != type || !form(inner.parts[1], "iff", 2))
        return;
    const auto& sides = inner.parts[1].parts;
    if (!form(sides[0], "holds", 1))
        return;
    const auto& d = sides[0].parts[0];
    const Telescope args{N{"ref", context.size()}, N{"ref", context.size() + 1}};
    if (d.tag == "call" && d.parts == args && sides[1] == N{"eq", 0, args} && d.slot < context.size() &&
        context[d.slot] == N{"fn", 0, {type, type, N{"boolean"}}})
        decisions_.try_emplace(type.slot, d.slot);
}

// SCHEMA-028, SCHEMA-031. Membership of a rigid element in a set is a
// proposition. Deciding it, and observing a key of a map, needs the
// reflected equality of the element type.
void TypedDefinitions::decision(N& n, const Telescope& context, bool guard) const {
    if (form(n, "contains", 2)) {
        const auto key = infer_type(n.parts[1], context);
        if (key.tag == "rigid" && !decisions_.contains(key.slot) &&
            (guard || infer_type(n.parts[0], context).tag == "map"))
            throw Invalid{"missing reflected key equality"};
        return;
    }
    if (form(n, "and", 2) || form(n, "or", 2) || form(n, "imp", 2) || form(n, "iff", 2)) {
        for (auto& side : n.parts)
            decision(side, context, guard);
        return;
    }
    if (decisions_.empty() || !form(n, "eq", 2))
        return;
    const auto t = infer_type(n.parts[0], context);
    if (t.tag == "rigid" && decisions_.contains(t.slot)) {
        if (infer_type(n.parts[1], context) != t)
            throw Invalid{"different reflected equality argument types"};
        n = N{"holds", 0, {N{"call", decisions_.at(t.slot), n.parts}}};
    }
}

bool TypedDefinitions::multiplicity(N& n, const Telescope& context) {
    if (!form(n, "eq", 2) && !form(n, "le", 2) && !(form(n, "lt", 2) && n.parts[0] == N{"nat_lit"}))
        return false;
    const auto guarded = [&](const N& term) -> bool {
        const auto& t = strip_zero(term);
        if (!form(t, "choice", 3) || t.parts[2] != N{"nat_lit"} || !form(t.parts[0], "eq", 2))
            return false;
        const auto& x = t.parts[0].parts[0];
        if (x.tag == "use")
            return false;
        return infer_type(x, context).tag == "rigid";
    };
    if (!guarded(n.parts[0]) && !guarded(n.parts[1]))
        return false;
    const auto count = [&](const N& term) -> Count {
        const auto& t = strip_zero(term);
        Count c{N{"top"}, t};
        if (guarded(t)) {
            c = {t.parts[0], t.parts[1]};
            expand(c.condition, context);
            if (infer_type(c.condition, context).tag != "prop")
                throw Invalid{"invalid multiplicity equality"};
        }
        expand(c.amount, context);
        if (infer_type(c.amount, context).tag != "natural")
            throw Invalid{"expected a natural multiplicity"};
        return c;
    };
    const auto a = count(n.parts[0]);
    const auto b = count(n.parts[1]);
    if (n.tag == "lt")
        n = positive(b);
    else if (n.tag == "le")
        n = included(a, b);
    else
        n = N{"and", 0, {included(a, b), included(b, a)}};
    charge(n, 0);
    return true;
}
namespace {
// SCHEMA-005, SCHEMA-011. The original source has already passed
// type and witness checking. Forget a transported length only at an
// observation of the very same carrier, never at an arbitrary call.
void observe_transport(N& n, const Telescope& context) {
    if ((n.tag == "size" || n.tag == "at") && n.parts[0].tag == "transport") {
        auto original = std::move(n.parts[0].parts[0]);
        n.parts[0] = std::move(original);
    }
    if (n.tag == "eq" && n.parts[0].tag == "transport" && n.parts[1].tag == "transport") {
        const auto& a = n.parts[0].parts[0];
        const auto& b = n.parts[1].parts[0];
        if (infer_type(a, context) == infer_type(b, context))
            n = N{"eq", 0, {a, b}};
    }
}

// Recognize the graph of a bounded read, optionally followed by
// a unary function on its element. Both the sequence and the function
// must be in the outer environment, independent of the two locals.
struct Image {
    N sequence;
    N read;
    std::optional<std::size_t> function;
};
std::optional<Image> image(const N& member, std::size_t outer) {
    if (!form(member, "some", 2) || member.parts[0] != N{"natural"} || !form(member.parts[1], "and", 2))
        return {};
    const auto& test = member.parts[1].parts[0];
    const auto& edge = member.parts[1].parts[1];
    const N index{"ref", outer + 1};
    const N element{"ref", outer};
    if (!form(test, "lt", 2) || test.parts[0] != index || !form(test.parts[1], "size", 1) || !form(edge, "eq", 2) ||
        edge.parts[1] != element || !form(edge.parts[0], "choice", 3))
        return {};
    const auto& seq = test.parts[1].parts[0];
    const auto& pick = edge.parts[0].parts;
    if (seq.tag != "ref" || seq.slot >= outer || pick[0] != test || pick[2] != element)
        return {};
    const N read{"at", 0, {seq, index, test}};
    if (pick[1] == read)
        return Image{seq, read, {}};
    if (pick[1].tag == "call" && pick[1].slot < outer && pick[1].parts == Telescope{read})
        return Image{seq, read, pick[1].slot};
    return {};
}

// CXXTYPE-015, SCHEMA-014. CollectionTerms.covered_reads converts the
// finite domain of a set or map into bounded reads, without deciding
// equality on its keys. The subject must be independent of all three
// locals. Match the entire proposition after checking its read witness.
bool covered_reads(const N& q, const Telescope& context) {
    if (!form(q, "some", 2) || !form(q.parts[0], "seq", 1) || !form(q.parts[1], "all", 2))
        return false;
    const auto& all = q.parts[1].parts;
    if (all[0] != q.parts[0].parts[0] || !form(all[1], "imp", 2) || !form(all[1].parts[0], "contains", 2))
        return false;
    const auto& present = all[1].parts[0].parts;
    const auto outer = context.size();
    const N sequence{"ref", outer};
    const N key{"ref", outer + 1};
    const N index{"ref", outer + 2};
    if (present[0].tag != "ref" || !present[0].parts.empty() || present[0].slot >= outer || present[1] != key)
        return false;
    const auto& subject = context[present[0].slot];
    if ((!form(subject, "set", 1) && !form(subject, "map", 2)) || subject.parts[0] != all[0])
        return false;
    const N bound{"lt", 0, {index, N{"size", 0, {sequence}}}};
    const N read{"at", 0, {sequence, index, bound}};
    const auto found = [&](const N& a, const N& b) {
        return N{"some", 0, {N{"natural"}, N{"and", 0, {bound, N{"eq", 0, {a, b}}}}}};
    };
    const auto& body = all[1].parts[1];
    return body == found(read, key) || body == found(key, read);
}

void image_quantifier(N& q, const Telescope& context) {
    const bool some = q.tag == "some";
    const auto& body = q.parts[1];
    if (!some && !form(body, "imp", 2))
        return;
    const auto& member = some ? body : body.parts[0];
    const auto outer = context.size();
    const auto view = image(member, outer);
    if (!view)
        return;
    const auto& type = context[view->sequence.slot];
    if (some || body.parts[1].tag == "bottom") {
        const N length = type.tag == "sized" ? type.parts[1] : N{"size", 0, {view->sequence}};
        q = some ? N{"lt", 0, {N{"nat_lit"}, length}} : N{"eq", 0, {length, N{"nat_lit"}}};
        return;
    }
    const auto& result = body.parts[1];
    const N x{"ref", outer};
    if (form(result, "imp", 2) && result.parts[1].tag == "bottom" && form(result.parts[0], "eq", 2)) {
        const auto& pair = result.parts[0].parts;
        for (std::size_t j = 0; j < 2; ++j) {
            const auto& other = pair[1 - j];
            if (pair[j] == x && other.tag == "ref" && other.slot < outer) {
                q = N{"imp", 0, {rebase(member, outer, outer, &other), N{"bottom"}}};
                return;
            }
        }
    }
    if (view->function) {
        // Quantifying over the image with P is equivalent to
        // quantifying over the source with P composed with the map.
        auto source = member;
        source.parts[1].parts[1].parts[0].parts[1] = view->read;
        const N application{"call", *view->function, {x}};
        auto mapped = rebase(result, outer, outer + 1, &application);
        q = N{"all", 0, {type.parts[0], N{"imp", 0, {std::move(source), std::move(mapped)}}}};
    }
}
} // namespace

void collection_observations(N& formula, Telescope& context) {
    if (formula.tag == "some" || formula.tag == "all") {
        context.push_back(formula.parts[0]);
        collection_observations(formula.parts[1], context);
        context.pop_back();
        if (covered_reads(formula, context)) {
            formula = N{"top"};
            return;
        }
        image_quantifier(formula, context);
        return;
    }
    if (formula.tag == "match" || formula.tag == "lambda")
        return;
    for (auto& child : formula.parts)
        collection_observations(child, context);
    observe_transport(formula, context);
}

} // namespace cppl::artifact::detail
