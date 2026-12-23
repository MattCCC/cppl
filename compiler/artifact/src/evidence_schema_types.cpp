// SPEC: SCHEMA-001 to SCHEMA-005, SCHEMA-009 to SCHEMA-011, SCHEMA-025 to SCHEMA-031.
// The typing judgments of a typed Law statement: types, terms and propositions
// over typed slots.
#include "evidence_schema_types.hpp"

#include "cppl/artifact/evidence.hpp"
#include "evidence_collection_terms.hpp"
#include "evidence_definitions.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_schema_reader.hpp"

#include <cstddef>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact {
namespace {
using N = SchemaNode;
using detail::charge_domain;
using detail::field_type;
using detail::kDepth;
using detail::kNodes;
using detail::kSlots;
using detail::lookup;
using detail::open_domain;
using detail::ordinary;
using detail::require;
using detail::same_structure;
using detail::shape;
using detail::slot;
using detail::value_level;

bool scalar(const N& t) {
    return shape(t, "integer", 0) || shape(t, "natural", 0) || shape(t, "boolean", 0);
}
} // namespace

void detail::charge_domain(const N& n, std::size_t& remaining, std::size_t depth) {
    require(remaining && depth <= 2 * kDepth, "domain expansion limit");
    --remaining;
    for (const auto& child : n.parts)
        charge_domain(child, remaining, depth + 1);
}

// Local domain parameters are distinct from telescope slots. In particular
// no untrusted ref may address the temporary value used to check the body.
N detail::open_domain(const N& n, const std::vector<N>& parameters, std::size_t scope, std::size_t& remaining,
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

N detail::open_domain(const N& n, const std::vector<N>& parameters, std::size_t scope) {
    std::size_t remaining = kNodes * 4;
    return open_domain(n, parameters, scope, remaining, 0);
}

namespace {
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
            require(ordinary(opened) || opened.tag == "fn" || (&part == &t.parts.back() && opened.tag == "prop"),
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
        // SCHEMA-031. A row of a matrix is a sequence, ordinary or sized.
        const bool row = element.tag == "seq" || element.tag == "sized";
        require(scalar(element) || ((t.tag == "seq" || t.tag == "sized") && (row || element.tag == "rigid")) ||
                    ((t.tag == "set" || (t.tag == "map" && t.parts[1] == N{"natural"})) && element.tag == "rigid"),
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
            require(ordinary(t.parts.front()), "expected an ordinary subtype carrier");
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
    if (term.tag == "result_call" && !term.parts.empty())
        return detail::application_type(term, infer(term.parts.front(), context), 1, context);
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
    if (shape(term, "pair", 2))
        return detail::pair_type(term, context);
    // RFC 0068, COLLTERM-001 to COLLTERM-003.
    if (detail::is_collection_term(term))
        return detail::collection_term_type(term, context);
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
    require(term.tag == "call");
    return detail::application_type(term, t, 0, context);
}

void proposition(const N& p, std::vector<N>& context) {
    if (shape(p, "bottom", 0) || shape(p, "top", 0))
        return;
    if (shape(p, "all", 2) || shape(p, "some", 2)) {
        require(context.size() < kSlots);
        detail::check_quantified(p.parts[0], context);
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
    require((p.tag == "ref" || p.tag == "call" || p.tag == "invoke" || p.tag == "result_call") &&
                infer(p, context).tag == "prop",
            "expected a formal proposition");
}
} // namespace

void detail::check_type(const SchemaNode& t, const Telescope& context, bool binder) {
    type(t, context, binder);
}
void detail::check_quantified(const SchemaNode& t, const Telescope& context) {
    require(ordinary(t), "a quantifier binds an ordinary value; a pair, a subtype, a function and a quotient over one "
                         "of them are bound only by a parameter (SCHEMA-031)");
    type(t, context, false);
}
SchemaNode detail::infer_type(const SchemaNode& n, const Telescope& context) {
    return infer(n, context);
}
void detail::check_proposition(const SchemaNode& p, std::vector<SchemaNode>& context) {
    proposition(p, context);
}
} // namespace cppl::artifact
