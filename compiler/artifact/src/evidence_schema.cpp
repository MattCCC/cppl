// SPEC: SCHEMA-001 to SCHEMA-005, SCHEMA-009 to SCHEMA-011, SCHEMA-025 to SCHEMA-031,
// SCHEMA-066 through SCHEMA-068.
// This reduction consumes typed slots, never source names, solver results
// or a producer's account of which arguments happened to be equal.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/source/digest.hpp"
#include "evidence_definitions.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_schema_reader.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <map>
#include <ranges>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact {
namespace {
using N = SchemaNode;
using P = kernel::Proposition;
using detail::field_type;
using detail::Invalid;
using detail::kDepth;
using detail::kNodes;
using detail::kSlots;
using detail::ordinary;
using detail::same_structure;
using detail::value_level;
using detail::Witnesses;

void require(bool ok, const char* message = "invalid typed Law certificate") {
    if (!ok)
        throw Invalid{message};
}

bool shape(const N& n, std::string_view tag, std::size_t size) {
    return n.tag == tag && n.slot == 0 && n.parts.size() == size;
}
bool slot(const N& n, std::string_view tag, std::size_t size) {
    return n.tag == tag && n.parts.empty() && n.slot < size;
}

const N& lookup(const std::vector<N>& context, std::size_t index) {
    require(index < context.size(), "out of scope typed slot");
    return context[index];
}

bool scalar(const N& t) {
    return shape(t, "integer", 0) || shape(t, "natural", 0) || shape(t, "boolean", 0);
}

void charge_domain(const N& n, std::size_t& remaining, std::size_t depth) {
    require(remaining && depth <= 2 * kDepth, "domain expansion limit");
    --remaining;
    for (const auto& child : n.parts)
        charge_domain(child, remaining, depth + 1);
}

// Local domain parameters are distinct from telescope slots. In particular
// no untrusted ref may address the temporary value used to check the body.
N open_domain(const N& n, const std::vector<N>& parameters, std::size_t scope, std::size_t& remaining,
              std::size_t depth) {
    if (n.tag == "local") {
        require(slot(n, "local", parameters.size()), "unbound domain parameter");
        charge_domain(parameters[n.slot], remaining, depth);
        return parameters[n.slot];
    }
    require(remaining && depth <= 2 * kDepth, "domain expansion limit");
    --remaining;
    if (n.tag == "ref" || n.tag == "call" || n.tag == "member" || n.tag == "invoke" || n.tag == "rigid" ||
        n.tag == "fiber")
        require(n.slot < scope, "escaped domain parameter");
    require(n.tag != "lambda" && n.tag != "all" && n.tag != "some", "nested binding inside domain");
    N out{n.tag, n.slot};
    for (const auto& part : n.parts)
        out.parts.push_back(open_domain(part, parameters, scope, remaining, depth + 1));
    return out;
}

N open_domain(const N& n, const std::vector<N>& parameters, std::size_t scope) {
    std::size_t remaining = kNodes * 4;
    return open_domain(n, parameters, scope, remaining, 0);
}

N infer(const N& term, const std::vector<N>& context);
void proposition(const N& p, std::vector<N>& context);

void type(const N& t, const std::vector<N>& context, bool binder) {
    if (t.tag == "data")
        return detail::check_inductive(t);
    if (binder && shape(t, "family", 1)) {
        const auto& domain = t.parts.front();
        require(domain.tag == "sort" || domain.tag == "natural", "invalid family index type");
        type(domain, context, true);
        return;
    }
    if (binder && shape(t, "family", 2)) {
        detail::check_telescope(t.parts[0]);
        require(t.parts[1].tag == "sort", "expected family result universe");
        type(t.parts[1], t.parts[0].parts, true);
        return;
    }
    if (t.tag == "fiber")
        return detail::check_fiber(t, lookup(context, t.slot), context);
    if (binder && t.tag == "pi") {
        require(!t.slot && t.parts.size() >= 2 && context.size() + t.parts.size() <= kSlots + 1,
                "dependent function arity");
        std::vector<N> locals;
        auto inner = context;
        for (const auto& part : t.parts) {
            auto opened = open_domain(part, locals, context.size());
            type(opened, inner, false);
            require(ordinary(opened) || (&part == &t.parts.back() && opened.tag == "prop"),
                    "invalid dependent function type");
            locals.push_back({"ref", inner.size()});
            inner.push_back(std::move(opened));
        }
        return;
    }
    if (slot(t, "rigid", context.size())) {
        require(context[t.slot].tag == "sort", "expected an earlier type slot");
        return;
    }
    if (binder && t.tag == "dict")
        return detail::check_structure(t, context);
    if (binder && shape(t, "level", 0))
        return;
    if (binder && t.tag == "sort") {
        require(t.slot <= 255 && t.parts.size() <= 1, "invalid universe level");
        if (!t.parts.empty()) {
            const auto& base = t.parts.front();
            require(slot(base, "base", context.size()) && context[base.slot].tag == "level",
                    "expected an earlier level parameter");
        }
        return;
    }
    if (shape(t, "prop", 0) || scalar(t))
        return;
    if (shape(t, "seq", 1) || shape(t, "sized", 2) || shape(t, "set", 1) || shape(t, "map", 2)) {
        const auto& element = t.parts.front();
        type(element, context, false);
        require(scalar(element) ||
                    ((t.tag == "seq" || t.tag == "sized") && (element.tag == "seq" || element.tag == "rigid")) ||
                    (t.tag == "map" && element.tag == "rigid" && t.parts[1] == N{"natural"}),
                "invalid collection element");
        if (t.tag == "map")
            require(scalar(t.parts.back()), "invalid map value");
        if (t.tag == "sized")
            require(infer(t.parts.back(), context).tag == "natural", "expected natural length index");
        return;
    }
    if (shape(t, "fin", 1)) {
        require(infer(t.parts.front(), context).tag == "natural", "expected natural finite bound");
        return;
    }
    if (binder && (shape(t, "subtype", 2) || shape(t, "sigma", 2))) {
        require(context.size() < kSlots);
        type(t.parts.front(), context, false);
        auto body = open_domain(t.parts.back(), {N{"ref", context.size()}}, context.size());
        auto inner = context;
        inner.push_back(t.parts.front());
        if (t.tag == "subtype") {
            require(scalar(t.parts.front()), "expected scalar subtype");
            proposition(body, inner);
        } else {
            type(body, inner, false);
            require(ordinary(t.parts.front()) && ordinary(body), "invalid pair component");
        }
        return;
    }
    require(t.tag == "fn" && t.slot == 0 && t.parts.size() >= 2, "invalid typed signature");
    for (const auto& child : t.parts)
        type(child, context, false);
}

N infer(const N& term, const std::vector<N>& context) {
    if (term.tag == "ctor")
        return detail::constructor_type(term, context);
    if (term.tag == "match")
        return detail::match_type(term, context);
    if (shape(term, "decide", 1))
        return detail::decision_type(term.parts[0], context);
    if (const auto domain = detail::model_domain(term.tag); !domain.empty()) {
        require(!term.slot && term.parts.size() == 2, "model operation arity mismatch");
        const auto operand = infer(term.parts[0], context);
        require(operand.tag == domain && operand == infer(term.parts[1], context), "wrong model operand type");
        return operand;
    }
    if (shape(term, "add", 2) || shape(term, "sub", 2) || shape(term, "mul", 2)) {
        const auto operand = infer(term.parts[0], context);
        require((operand.tag == "integer" || (operand.tag == "natural" && term.tag != "sub")) &&
                    operand == infer(term.parts[1], context),
                "expected equal numeric operands");
        return operand;
    }
    if (shape(term, "toInt", 1)) {
        require(infer(term.parts[0], context).tag == "natural", "expected natural");
        return {"integer"};
    }
    if (shape(term, "choice", 3))
        return detail::choice_type(term, context);
    const auto& args = term.parts;
    if (args.empty() && (term.tag == "nat_lit" || term.tag == "int_lit"))
        return {term.tag == "nat_lit" ? "natural" : "integer"};
    if (shape(term, "value", 1)) {
        const auto t = infer(args[0], context);
        require(t.tag == "fin" || t.tag == "subtype", "expected finite index or subtype");
        return t.tag == "fin" ? N{"natural"} : t.parts[0];
    }
    if (shape(term, "fst", 1) || shape(term, "snd", 1)) {
        const auto t = infer(args[0], context);
        require(t.tag == "sigma", "expected dependent pair");
        if (term.tag == "fst")
            return t.parts[0];
        return open_domain(t.parts[1], {N{"fst", 0, {args[0]}}}, context.size());
    }
    if (shape(term, "up", 3) || shape(term, "down", 3)) {
        const auto t = infer(args[0], context);
        require(shape(args[1], "numeral", 0) && slot(args[2], "numeral", 256) && args[2].slot > 0,
                "invalid lift levels");
        if (term.tag == "down") {
            require(shape(args[0], "up", 3) && t.tag == "lift" && t.slot == args[2].slot, "mismatched lift");
            return t.parts.front();
        }
        require(ordinary(t) && shape(value_level(t, context), "sort", 0), "expected level-zero value");
        return {"lift", args[2].slot, {t}};
    }
    if (shape(term, "size", 1) || shape(term, "at", 3) || shape(term, "transport", 3)) {
        const auto t = infer(args[0], context);
        if (t.tag == "map" && term.tag == "at") {
            require(infer(args[1], context) == t.parts[0], "map key type mismatch");
            require(args[2] == N{"contains", 0, {args[0], args[1]}}, "missing or mismatched membership proof");
            return t.parts[1];
        }
        require(t.tag == "seq" || t.tag == "sized", "expected sequence");
        if (term.tag == "size")
            return {"natural"};
        require(infer(args[1], context).tag == "natural", "expected natural sequence index");
        if (term.tag == "transport") {
            require(t.tag == "sized" && args[2] == N{"eq", 0, {t.parts[1], args[1]}}, "mismatched transport proof");
            return {"sized", 0, {t.parts[0], args[1]}};
        }
        require(args[2] == N{"lt", 0, {args[1], N{"size", 0, {args[0]}}}}, "missing or mismatched index proof");
        return t.parts[0];
    }
    if (shape(term, "lambda", 2)) {
        const auto& params = term.parts.front();
        require(params.tag == "params" && params.slot == 0 && !params.parts.empty() && params.parts.size() < kSlots &&
                    params.parts.size() + context.size() <= kSlots,
                "invalid lambda parameters");
        auto inner = context;
        for (const auto& param : params.parts) {
            type(param, inner, false);
            inner.push_back(param);
        }
        N signature{"fn", 0, params.parts};
        signature.parts.push_back(infer(term.parts.back(), inner));
        return signature;
    }
    if (term.tag == "member" || term.tag == "invoke") {
        const auto& dict = lookup(context, term.slot);
        require(dict.tag == "dict" && !term.parts.empty() &&
                    slot(term.parts.front(), "field_at", dict.parts.size() - 2),
                "invalid dictionary projection");
        const auto i = term.parts.front().slot;
        auto signature = field_type(dict.parts[2 + i].parts[1], dict.parts[1]);
        if (term.tag == "member") {
            require(term.parts.size() == 1, "unexpected field arguments");
            return signature;
        }
        require(signature.tag == "fn" && signature.parts.size() == term.parts.size(),
                "field application arity mismatch");
        for (std::size_t j = 1; j < term.parts.size(); ++j)
            require(infer(term.parts[j], context) == signature.parts[j - 1], "field argument has a different type");
        return signature.parts.back();
    }
    if (term.tag != "ref" && term.tag != "call") {
        auto local = context;
        proposition(term, local);
        return {"prop"};
    }
    const auto& t = lookup(context, term.slot);
    if (slot(term, "ref", context.size())) {
        require(t.tag != "sort" && t.tag != "level" && t.tag != "dict" && t.tag != "family" && t.tag != "pi",
                "static parameter used as a term");
        return t;
    }
    if (term.tag == "call" && t.tag == "pi") {
        require(t.parts.size() == args.size() + 1, "dependent call arity mismatch");
        std::vector<N> actuals;
        for (const auto& arg : args) {
            const auto expected = open_domain(t.parts[actuals.size()], actuals, term.slot);
            require(infer(arg, context) == expected, "dependent call domain mismatch");
            actuals.push_back(arg);
        }
        return open_domain(t.parts.back(), actuals, term.slot);
    }
    require(term.tag == "call" && t.tag == "fn" && t.parts.size() == term.parts.size() + 1,
            "function application arity mismatch");
    for (std::size_t i = 0; i < term.parts.size(); ++i)
        require(infer(term.parts[i], context) == t.parts[i], "argument has a different type");
    return t.parts.back();
}

void proposition(const N& p, std::vector<N>& context) {
    if (shape(p, "bottom", 0) || shape(p, "top", 0))
        return;
    if (shape(p, "all", 2) || shape(p, "some", 2)) {
        require(context.size() < kSlots);
        type(p.parts[0], context, false);
        require(ordinary(p.parts[0]), "expected ordinary quantified value");
        context.push_back(p.parts[0]);
        proposition(p.parts[1], context);
        context.pop_back();
        return;
    }
    if (shape(p, "imp", 2) || shape(p, "and", 2) || shape(p, "or", 2) || shape(p, "iff", 2)) {
        for (const auto& part : p.parts)
            proposition(part, context);
        return;
    }
    if (shape(p, "holds", 1)) {
        require(infer(p.parts[0], context).tag == "boolean", "expected a Boolean value");
        return;
    }
    if (shape(p, "lt", 2) || shape(p, "le", 2)) {
        const auto left = infer(p.parts[0], context);
        require((left.tag == "natural" || left.tag == "integer") && left == infer(p.parts[1], context),
                "expected equal numeric domains");
        return;
    }
    if (shape(p, "contains", 2)) {
        const auto t = infer(p.parts[0], context);
        require((t.tag == "map" || t.tag == "set") && t.parts[0] == infer(p.parts[1], context),
                "membership type mismatch");
        return;
    }
    if (shape(p, "eq", 2) || shape(p, "heq", 2)) {
        const auto& left = infer(p.parts[0], context);
        require(left == infer(p.parts[1], context), "equality operands have different types");
        require(left.tag != "fn" && left.tag != "prop", "function or proposition comparison");
        require(ordinary(left) && left.tag != "fin", "compare projected values only");
        return;
    }
    require((p.tag == "ref" || p.tag == "call" || p.tag == "invoke") && infer(p, context).tag == "prop",
            "expected a formal proposition");
}

// Uniform matching accumulates substitutions only from checked occurrences
// in the corresponding parameter types. No desired result participates.
struct Substitution {
    const std::vector<N>& formal;
    const std::vector<N>& actual;
    std::map<std::size_t, N> sorts;
    std::map<std::size_t, N> values;
    std::map<std::size_t, N> levels;
    std::size_t fuel{kNodes * 4};

    N universe(const N& sort) const {
        if (sort.parts.empty())
            return sort;
        const auto i = sort.parts.front().slot;
        require(levels.contains(i), "unresolved universe level");
        auto level = levels.at(i);
        require(level.slot <= 255 - sort.slot, "universe level overflow");
        level.slot += sort.slot;
        return level;
    }

    void bind_sort(std::size_t index, const N& to) {
        N level{"sort"};
        if (to.tag == "sort") {
            type(to, actual, true);
            require(to.slot < 255, "universe successor overflow");
            level = to;
            ++level.slot;
        } else {
            require(ordinary(to), "expected a type argument");
            type(to, actual, false);
            level = value_level(to, actual);
        }
        require(universe(lookup(formal, index)) == level && sorts.emplace(index, to).first->second == to,
                "incompatible parametric Law application");
    }

    // Infer only at type positions. A local index in a Pi or Sigma
    // cannot be the value of an outer type parameter. Check candidates
    // in the caller's telescope, then compare the entire substitution.
    void infer_component(const N& from, const N& to) {
        if (from.tag == "rigid") {
            bind_sort(from.slot, open_domain(to, {}, actual.size()));
            return;
        }
        if (from.tag == "fiber" && to.tag == "fiber" && values.contains(from.slot) &&
            values.at(from.slot) == N{"ref", to.slot} && from.parts.size() == to.parts.size())
            for (std::size_t i = 0; i < from.parts.size(); ++i)
                if (from.parts[i].tag == "rigid")
                    bind_sort(from.parts[i].slot, open_domain(to.parts[i], {}, actual.size()));
    }

    void infer_components(const N& from, const N& signature) {
        require(signature.parts.size() == from.parts.size(), "dependent signature arity mismatch");
        for (std::size_t i = 0; i < from.parts.size(); ++i)
            infer_component(from.parts[i], signature.parts[i]);
    }

    void match(const N& from, const N& to) {
        if (from.tag == "sigma" && to.tag == "sigma")
            infer_components(from, to);
        if (from.tag == "sized" && to.tag == "sized")
            infer_component(from.parts[0], to.parts[0]);
        if (from.tag == "fiber")
            infer_component(from, to);
        if (from.tag == "sized" || from.tag == "fin" || from.tag == "subtype" || from.tag == "sigma" ||
            from.tag == "fiber") {
            require(apply(from) == to, "dependent argument index or domain mismatch");
            return;
        }
        if (from.tag == "rigid") {
            require(to.tag != "sort" && to.tag != "level", "expected a value argument");
            bind_sort(from.slot, to);
            return;
        }
        require(from.tag == to.tag && from.slot == to.slot && from.parts.size() == to.parts.size(),
                "incompatible parametric Law application");
        for (std::size_t i = 0; i < from.parts.size(); ++i)
            match(from.parts[i], to.parts[i]);
    }

    // Replace slots [keep, source) simultaneously. Slots before keep
    // are the captured lexical environment. Those after source are
    // bound inside the expression and move by target - source.
    struct Frame {
        std::size_t keep, source, target;
        const std::map<std::size_t, N>* terms;
    };

    N rewrite(const N& n, Frame frame, std::size_t bound, std::size_t depth) {
        require(fuel != 0 && depth <= 2 * kDepth && frame.target + bound <= kSlots, "typed substitution budget");
        --fuel;
        if (frame.terms == &values && n.tag == "ref" && levels.contains(n.slot)) {
            const auto& level = levels.at(n.slot);
            return level.parts.empty() ? N{"numeral", level.slot} : N{"ref", level.parts[0].slot};
        }
        if (frame.terms == &values && n.tag == "sort")
            return universe(n);
        if (n.tag == "rigid" && frame.terms == &values) {
            require(sorts.contains(n.slot), "unresolved type parameter");
            return sorts.at(n.slot);
        }
        N out{n.tag, n.slot};
        for (std::size_t i = 0; i < n.parts.size(); ++i) {
            auto inner = bound;
            if (i == 1 && (n.tag == "all" || n.tag == "some" || n.tag == "step"))
                ++inner;
            if (i == 1 && n.tag == "lambda")
                inner += n.parts.front().parts.size();
            if (n.tag == "params")
                inner += i;
            out.parts.push_back(rewrite(n.parts[i], frame, inner, depth + 1));
        }
        if (n.tag == "fiber" && frame.terms == &values) {
            require(values.contains(n.slot), "unresolved type family");
            const auto& family = values.at(n.slot);
            if (family.tag == "ref") {
                out.slot = family.slot;
                return out;
            }
            require(shape(family, "family_body", 2), "missing family body");
            if (family.parts[0].tag == "telescope") {
                require(family.parts[0].parts.size() == out.parts.size(), "family arity mismatch");
                auto result = detail::specialized(family.parts[1], out.parts);
                charge_domain(result, fuel, depth);
                return result;
            }
            require(out.parts.size() == 1, "missing family index");
            return open_domain(family.parts.back(), out.parts, actual.size(), fuel, depth);
        }
        const bool projection = n.tag == "member" || n.tag == "invoke";
        if ((!projection && n.tag != "ref" && n.tag != "call") || n.slot < frame.keep)
            return out;
        if (n.slot >= frame.source) {
            require(n.slot - frame.source < bound, "escaped binder");
            out.slot = frame.target + (n.slot - frame.source);
            return out;
        }
        require(frame.terms && frame.terms->contains(n.slot), "unresolved value parameter");
        const auto here = frame.target + bound;
        auto v = rewrite(frame.terms->at(n.slot), {frame.target, frame.target, here, nullptr}, 0, depth + 1);
        if (n.tag == "ref")
            return v;
        if (projection && v.tag == "record") {
            const auto field = out.parts.front().slot;
            require(field < v.parts.size() - 1, "missing dictionary field");
            N selected = std::move(v.parts[1 + field]);
            if (n.tag == "member")
                return selected;
            v = std::move(selected);
            out.tag = "call";
            out.parts.erase(out.parts.begin());
        }
        if (v.tag == "ref") {
            out.slot = v.slot;
            return out;
        }
        if (v.tag == "member" && out.tag == "call") {
            out.tag = "invoke";
            out.slot = v.slot;
            out.parts.insert(out.parts.begin(), v.parts.front());
            return out;
        }
        require(shape(v, "lambda", 2) && v.parts.front().parts.size() == out.parts.size() &&
                    here + out.parts.size() <= kSlots,
                "lambda application arity mismatch");
        std::map<std::size_t, N> arguments;
        for (std::size_t i = 0; i < out.parts.size(); ++i)
            arguments.emplace(here + i, std::move(out.parts[i]));
        return rewrite(v.parts.back(), {here, here + out.parts.size(), here, &arguments}, 0, depth + 1);
    }

    N apply(const N& n) {
        return rewrite(n, {0, formal.size(), actual.size(), &values}, 0, 0);
    }

    void family(const N& from, const N& arg) const {
        auto index = from.parts.front();
        if (index.tag == "telescope") {
            if (slot(arg, "ref", actual.size())) {
                require(actual[arg.slot] == from, "different family telescope");
                return;
            }
            require(shape(arg, "family_body", 2), "missing family literal");
            auto body = arg.parts[1];
            if (arg.parts[0].tag != "telescope" && index.parts.size() == 1 && arg.parts[0] == index.parts[0]) {
                body = open_domain(body, {N{arg.parts[0].tag == "sort" ? "rigid" : "ref", 0}}, 0);
            } else
                require(arg.parts[0] == index, "family argument telescope mismatch");
            type(body, index.parts, false);
            require(ordinary(body) && value_level(body, index.parts) == from.parts.back(),
                    "family result universe mismatch");
            return;
        }
        if (index.tag == "sort")
            index = universe(index);
        if (slot(arg, "ref", actual.size())) {
            require(actual[arg.slot] == N{"family", 0, {index}}, "different family index type");
            return;
        }
        require(shape(arg, "family_body", 2) && arg.parts[0] == index && actual.size() < kSlots,
                "family argument domain mismatch");
        auto inner = actual;
        inner.push_back(index);
        auto body = open_domain(arg.parts[1], {N{index.tag == "sort" ? "rigid" : "ref", actual.size()}}, 0);
        type(body, inner, false);
        require(ordinary(body), "expected a family of value types");
    }

    void dependent(const N& from, const N& arg) {
        if (slot(arg, "ref", actual.size())) {
            require(actual[arg.slot].tag == "pi", "dependent function signature mismatch");
            infer_components(from, actual[arg.slot]);
            const auto expected = apply(from);
            require(expected == actual[arg.slot], "dependent function signature mismatch");
            return;
        }
        require(shape(arg, "lambda", 2), "expected dependent lambda");
        const auto signature = infer(arg, actual);
        infer_components(from, signature);
        const auto expected = apply(from);
        std::vector<N> locals;
        for (const auto& part : signature.parts) {
            const auto domain = open_domain(expected.parts[locals.size()], locals, actual.size());
            require(part == domain, "dependent lambda type mismatch");
            locals.push_back({"ref", actual.size() + locals.size()});
        }
    }
};

Substitution arguments(const std::vector<N>& formals, const std::vector<N>& actuals, const N& edge,
                       std::size_t argument) {
    Substitution substitution{formals, actuals, {}, {}, {}};
    const bool explicit_types = edge.parts.size() == formals.size() + argument;
    require(argument || explicit_types, "definition arity mismatch");
    for (std::size_t i = 0; i < formals.size(); ++i) {
        if (formals[i].tag == "sort" && !explicit_types)
            continue;
        require(argument < edge.parts.size(), "incompatible parametric Law application");
        const auto& arg = edge.parts[argument++];
        const auto position = arg.slot;
        if (formals[i].tag == "level") {
            if (slot(arg, "numeral", 256))
                substitution.levels.emplace(i, N{"sort", position});
            else {
                require(slot(arg, "ref", actuals.size()) && actuals[position].tag == "level",
                        "expected a level argument");
                substitution.levels.emplace(i, N{"sort", 0, {N{"base", position}}});
            }
            continue;
        }
        if (formals[i].tag == "sort") {
            if (slot(arg, "ref", actuals.size()))
                substitution.bind_sort(i, N{"rigid", position});
            else
                substitution.bind_sort(i, arg);
            continue;
        }
        if (formals[i].tag == "family")
            substitution.family(formals[i], arg);
        else if (formals[i].tag == "pi")
            substitution.dependent(formals[i], arg);
        else if (formals[i].tag == "dict") {
            const auto& dict = formals[i].parts;
            if (slot(arg, "ref", actuals.size())) {
                const auto& other = actuals[position];
                require(other.tag == "dict" && same_structure(formals[i], other), "different structure declaration");
                if (dict[1].tag == "parameters") {
                    const auto& inputs = dict[1].parts[1];
                    const auto& outputs = other.parts[1].parts[1];
                    substitution.infer_components(inputs, outputs);
                    require(substitution.apply(inputs) == outputs, "different ordered structure arguments");
                } else
                    substitution.match(dict[1], other.parts[1]);
            } else {
                require(arg.tag == "record" && arg.slot == 0 && arg.parts.size() + 1 == dict.size() &&
                            arg.parts[0] == dict[0],
                        "incompatible dictionary argument");
                for (std::size_t j = 2; j < dict.size(); ++j)
                    substitution.match(field_type(dict[j].parts[1], dict[1]), infer(arg.parts[j - 1], actuals));
            }
        } else if (formals[i].tag == "fn" && edge.tag == "use") {
            try {
                substitution.match(formals[i], infer(arg, actuals));
            } catch (const Invalid&) {
                throw Invalid{"incompatible function argument"};
            }
        } else
            substitution.match(formals[i], infer(arg, actuals));
        substitution.values.emplace(i, arg);
    }
    require(argument == edge.parts.size() &&
                substitution.sorts.size() + substitution.levels.size() + substitution.values.size() == formals.size(),
            "incompatible parametric Law application");
    return substitution;
}

N instantiate(const N& law, const N& edge, const std::vector<SchemaClaim>& prefix) {
    require(edge.tag == "forall_elim" && edge.slot < prefix.size() && !edge.parts.empty(),
            "missing or cyclic typed Law dependency");
    const auto& earlier = prefix[edge.slot];
    require(shape(earlier.statement, "law", 4) && earlier.identity.size() == 64);
    require(shape(edge.parts[0], "d" + earlier.identity, 0), "typed Law dependency identity mismatch");
    const auto& prior = earlier.statement.parts;
    const auto& formals = prior[0].parts;
    const auto& actuals = law.parts[0].parts;
    auto substitution = arguments(formals, actuals, edge, 1);
    detail::TypedDefinitions conversions;
    const auto apply = [&](const N& term) {
        auto value = substitution.apply(term);
        conversions.expand(value, actuals);
        return value;
    };
    N result{"top"};
    auto context = actuals;
    // SCHEMA-028,067. Rebuild the declaration's reflection environment
    // in order, at the actual carrier and operation. Every fact used for
    // typing remains a separate proof obligation at this application.
    for (const auto& premise : prior[1].parts) {
        auto fact = apply(premise);
        proposition(fact, context);
        conversions.reflection(fact, context);
        result = N{"and", 0, {std::move(result), std::move(fact)}};
    }
    require(apply(prior[2]) == law.parts[2], "instantiated result differs from the requested goal");
    return result;
}

void domain(std::vector<N>& guards, const N& t, const N& v) {
    if (t.tag == "fin")
        guards.push_back({"lt", 0, {N{"value", 0, {v}}, t.parts.front()}});
    if (t.tag == "sized")
        guards.push_back({"eq", 0, {N{"size", 0, {v}}, t.parts.back()}});
    if (t.tag == "subtype")
        guards.push_back(open_domain(t.parts.back(), {N{"value", 0, {v}}}, v.slot));
    if (t.tag == "sigma") {
        N first{"fst", 0, {v}};
        domain(guards, t.parts.front(), first);
        domain(guards, open_domain(t.parts.back(), {first}, v.slot), N{"snd", 0, {v}});
    }
}

// Interpret the structural proof uniformly at every valuation. An atom
// is an opaque equality token. No decision or equality rule may inspect it.
struct Reduction {
    std::map<std::string, std::uint32_t> atoms;
    detail::Relations relations;
    std::vector<N> context;
    std::size_t fuel{kNodes * 4};
    bool decisions{};
    static kernel::Type token() {
        return kernel::Type::value("cppl:typed-law-atom");
    }
    static P truth() {
        return P::implication(P::falsity(), P::falsity());
    }

    P atom(const N& n) {
        const auto key = encode_schema(n);
        require(!key.empty());
        const auto [it, inserted] = atoms.emplace(key, static_cast<std::uint32_t>(atoms.size() + 1));
        require(!inserted || atoms.size() <= kSlots, "typed atom limit");
        return P::equality(token(), kernel::Term::variable({it->second}), kernel::Term::variable({0}));
    }

    P equality(const N& a, const N& b, bool positive) {
        if (a == b)
            return truth();
        if (positive) {
            if (auto path = relations.path(a, b))
                return formula(*path, false);
            if (auto facts = relations.extensional(a, b, context))
                return formula(*facts, false);
            // Both arms have already been checked with their own
            // lexical witnesses. Each equality stays under its guard.
            if (decisions && a.tag == "choice") {
                const auto decision = relations.reflection(a.parts[0]);
                auto guard = formula(decision ? decision->parts[1] : a.parts[0], false);
                auto yes = P::implication(guard, equality(a.parts[1], b, true));
                auto no = P::implication(P::implication(std::move(guard), P::falsity()), equality(a.parts[2], b, true));
                auto arms = P::conjunction(std::move(yes), std::move(no));
                return decision ? P::conjunction(formula(*decision, false), std::move(arms)) : std::move(arms);
            }
            if (decisions && b.tag == "choice")
                return equality(b, a, true);
        }
        if (a.tag == "ctor" && b.tag == "ctor") {
            if (a.slot != b.slot)
                return P::falsity();
            if (a.parts.size() == 2 && b.parts.size() == 2)
                return equality(a.parts.back(), b.parts.back(), positive);
        }
        if (a.tag == "down")
            return equality(a.parts[0].parts[0], b, positive);
        if (b.tag == "down")
            return equality(a, b.parts[0].parts[0], positive);
        if (positive && a.tag == "size") {
            const auto t = infer(a.parts.front(), context);
            if (t.tag == "sized" && t.parts.back() == b)
                return truth();
        }
        if (positive && b.tag == "size") {
            const auto t = infer(b.parts.front(), context);
            if (t.tag == "sized" && t.parts.back() == a)
                return truth();
        }
        // Sufficient in positive position only. Congruence has no converse.
        if (positive && (a.tag == "size" || a.tag == "at") && a.tag == b.tag &&
            infer(a.parts[0], context) == infer(b.parts[0], context)) {
            auto carrier = equality(a.parts[0], b.parts[0], true);
            if (a.tag == "size")
                return carrier;
            return P::conjunction(std::move(carrier), equality(a.parts[1], b.parts[1], true));
        }
        if (positive && a.tag == "invoke" && b.tag == "invoke" && a.slot == b.slot &&
            a.parts.front() == b.parts.front()) {
            require(a.parts.size() == b.parts.size() && a.parts.size() > 1);
            auto out = equality(a.parts[1], b.parts[1], true);
            for (std::size_t j = 2; j < a.parts.size(); ++j)
                if (a.parts[j] != b.parts[j])
                    out = P::conjunction(std::move(out), equality(a.parts[j], b.parts[j], true));
            return out;
        }
        if (positive && a.tag == "call" && b.tag == "call" && a.slot == b.slot) {
            require(!a.parts.empty() && a.parts.size() == b.parts.size());
            auto out = equality(a.parts[0], b.parts[0], true);
            for (std::size_t i = 1; i < a.parts.size(); ++i)
                if (a.parts[i] != b.parts[i])
                    out = P::conjunction(std::move(out), equality(a.parts[i], b.parts[i], true));
            return out;
        }
        // Equality symmetry is constructive. No ordering of the source
        // values is involved in this choice of a canonical direction.
        return encode_schema(a) < encode_schema(b) ? atom(N{"eq", 0, {a, b}}) : atom(N{"eq", 0, {b, a}});
    }

    P formula(const N& n, bool positive) {
        require(fuel != 0, "typed formula reduction limit");
        --fuel;
        if (n.tag == "top")
            return truth();
        if (n.tag == "bottom")
            return P::falsity();
        if (n.tag == "holds" && n.parts[0].tag == "decide")
            return formula(n.parts[0].parts[0], positive);
        if (positive && n.tag == "contains")
            if (auto facts = relations.membership(n))
                return formula(*facts, false);
        if (decisions && positive && n.tag == "or")
            if (auto reflection = relations.decision(n))
                return formula(*reflection, false);
        if (positive && (n.tag == "call" || n.tag == "invoke" || n.tag == "holds"))
            if (auto facts = relations.predicate(n))
                return formula(*facts, false);
        if (n.tag == "eq" || n.tag == "heq")
            return equality(n.parts[0], n.parts[1], positive);
        if (positive && detail::finite_bound(n, context))
            return truth();
        if (n.tag == "lt" && shape(n.parts[1], "nat_lit", 0))
            return P::falsity();
        if (n.tag == "iff") {
            auto a = formula(n.parts[0], false);
            auto b = formula(n.parts[1], false);
            auto ab = P::implication(std::move(a), formula(n.parts[1], positive));
            auto ba = P::implication(std::move(b), formula(n.parts[0], positive));
            return P::conjunction(std::move(ab), std::move(ba));
        }
        if (n.tag == "imp") {
            auto left = formula(n.parts[0], false);
            return P::implication(std::move(left), formula(n.parts[1], positive));
        }
        if (n.tag == "and" || n.tag == "or") {
            auto left = formula(n.parts[0], positive);
            auto right = formula(n.parts[1], positive);
            return n.tag == "and" ? P::conjunction(std::move(left), std::move(right))
                                  : P::disjunction(std::move(left), std::move(right));
        }
        return atom(n);
    }
};

} // namespace

void detail::check_type(const SchemaNode& t, const Telescope& context, bool binder) {
    type(t, context, binder);
}
SchemaNode detail::infer_type(const SchemaNode& n, const Telescope& context) {
    return infer(n, context);
}
SchemaNode detail::apply_definition(const SchemaNode& d, const SchemaNode& call, const Telescope& context) {
    auto substitution = arguments(d.parts[1].parts, context, call, 0);
    const auto expected = substitution.apply(d.parts[2]);
    type(expected, context, false);
    auto result = substitution.apply(d.parts[3]);
    require(infer(result, context) == expected, "instantiated definition type mismatch");
    return result;
}

SchemaNode detail::rebase(const SchemaNode& expression, std::size_t prefix, std::size_t target,
                          const SchemaNode* argument) {
    const std::vector<N> empty;
    Substitution substitution{empty, empty, {}, {}, {}};
    std::map<std::size_t, N> binding;
    if (argument)
        binding.emplace(prefix, *argument);
    return substitution.rewrite(expression, {prefix, prefix + binding.size(), target, &binding}, 0, 0);
}

SchemaNode detail::remove_unused_binder(const SchemaNode& body, std::size_t slot) {
    const std::vector<N> empty;
    Substitution substitution{empty, empty, {}, {}, {}};
    return substitution.rewrite(body, {slot, slot + 1, slot, nullptr}, 0, 0);
}

std::expected<SchemaClaim, std::string> reduce_schema(std::string_view certificate,
                                                      const std::vector<SchemaClaim>& prefix) {
    try {
        auto law = detail::read_schema(certificate);
        detail::complete_group(prefix, &law);
        if (law.tag == "scalar") {
            auto goal = detail::scalar_goal(law, prefix);
            source::Hasher identity;
            identity.update_field(kernel::kKernelVersion);
            identity.update_field(kernel::kFormalCoreVersion);
            identity.update_field(certificate);
            return SchemaClaim{std::move(law), identity.finish().to_hex(), std::move(goal)};
        }
        const bool numeric = law.tag == "numeric";
        const bool mixed = numeric && law.slot == 1;
        const bool decisions = law.tag == "law" && law.slot == 1;
        if (mixed || decisions)
            law.slot = 0;
        if (numeric)
            law.tag = "law";
        require(shape(law, "law", 4) || shape(law, "law", 5));
        detail::check_nominals(law);
        detail::TypedDefinitions definitions;
        if (law.parts.size() == 5) {
            Witnesses{}.resolve(law.parts.back());
            for (const auto& decl : law.parts.back().parts)
                require(!decl.parts.empty() && detail::identifier(decl.parts[0]), "invalid definition name");
            definitions.read(law.parts.back());
            law.parts.pop_back();
        }
        auto& ctx = law.parts[0];
        auto& given = law.parts[1];
        require(ctx.tag == "context" && !ctx.slot && given.tag == "given" && !given.slot &&
                given.parts.size() <= kDepth);
        Reduction reduction;
        reduction.decisions = decisions;
        auto& context = reduction.context;
        Witnesses witnesses;
        witnesses.resolve(ctx);
        std::vector<N> guards;
        bool value = false;
        for (const auto& binder : ctx.parts) {
            type(binder, context, true);
            const bool fixed = binder.tag == "sort" || binder.tag == "level" || binder.tag == "prop" ||
                               binder.tag == "dict" || binder.tag == "family";
            require(!value || !fixed || binder.tag == "sort", "static binder after value");
            value |= !fixed && binder.tag != "fn" && binder.tag != "pi";
            domain(guards, binder, N{"ref", context.size()});
            context.push_back(binder);
        }
        for (std::size_t i = 0; i < given.parts.size(); ++i) {
            auto& premise = given.parts[i];
            witnesses.resolve(premise);
            definitions.expand(premise, context);
            const bool named = shape(premise, "named", 1);
            if (named) {
                auto body = std::move(premise.parts.front());
                premise = std::move(body);
            }
            proposition(premise, context);
            definitions.reflection(premise, context);
            if (named)
                witnesses.known.emplace(i, premise);
        }
        const auto plan = detail::unwrap_projection(law.parts[3], !numeric && !decisions);
        const auto projection = plan.mode;
        witnesses.resolve(law.parts[2]);
        witnesses.resolve(law.parts[3]);
        definitions.expand(law.parts[2], context);
        for (auto& argument : law.parts[3].parts)
            definitions.expand(argument, context);
        definitions.finish();
        proposition(law.parts[2], context);
        const auto& edge = law.parts[3];
        const bool split = detail::split_requested(edge, numeric);
        const bool product = !numeric && edge.tag == "factors";
        const bool reuse = !numeric && edge.tag == "forall_elim" && edge.slot < prefix.size() &&
                           prefix[edge.slot].statement.tag == "law" && prefix[edge.slot].statement.parts.size() == 4 &&
                           prefix[edge.slot].statement.parts[3].tag == "factors";
        auto body = product ? detail::product_goal(context, given.parts, law.parts[2], edge)
                            : (split || shape(edge, "direct", 0) ? law.parts[2] : instantiate(law, edge, prefix));
        auto hypotheses = given.parts;
        if (!numeric) {
            detail::collection_observations(body, context);
            for (auto& h : hypotheses)
                detail::collection_observations(h, context);
        }
        if (projection == detail::Projection::Finite || projection == detail::Projection::Unit)
            detail::project_finite(context.size(), hypotheses, body, projection == detail::Projection::Unit);
        if (!product && !reuse)
            detail::quantify(context, hypotheses, body, numeric, plan);
        else
            require(projection == detail::Projection::None || projection == detail::Projection::Finite ||
                    projection == detail::Projection::Unit);
        if (split)
            detail::constructor_cases(context, hypotheses, body);
        for (std::size_t i = ctx.parts.size(); i < context.size(); ++i)
            domain(guards, context[i], N{"ref", i});
        proposition(body, context);
        for (const auto& hypothesis : hypotheses)
            proposition(hypothesis, context);
        source::Hasher identity;
        identity.update_field(kernel::kKernelVersion);
        identity.update_field(kernel::kFormalCoreVersion);
        identity.update_field(certificate);
        if (numeric) {
            auto goal = detail::observed_goal(context, guards, hypotheses, body, mixed);
            return SchemaClaim{std::move(law), identity.finish().to_hex(), std::move(goal)};
        }
        for (const auto& assumption : guards)
            reduction.relations.collect(assumption);
        for (const auto& assumption : hypotheses)
            reduction.relations.collect(assumption);
        auto goal = reduction.formula(body, true);
        for (const auto& hypothesis : std::views::reverse(hypotheses))
            goal = P::implication(reduction.formula(hypothesis, false), std::move(goal));
        for (const auto& guard : std::views::reverse(guards))
            goal = P::implication(reduction.formula(guard, false), std::move(goal));
        for (std::size_t i = 0; !reduction.atoms.empty() && i <= reduction.atoms.size(); ++i)
            goal = P::for_all(Reduction::token(), std::move(goal));
        return SchemaClaim{std::move(law), identity.finish().to_hex(), std::move(goal)};
    } catch (const Invalid& error) {
        return std::unexpected(std::string(error.message));
    }
}

} // namespace cppl::artifact
