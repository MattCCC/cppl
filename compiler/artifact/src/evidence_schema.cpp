// SPEC: SCHEMA-001, SCHEMA-002, SCHEMA-004, SCHEMA-066 through SCHEMA-068.
// This reduction consumes typed slots, never source names, solver results
// or a producer's account of which arguments happened to be equal.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/source/digest.hpp"

#include <algorithm>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::artifact {
namespace {
using N = SchemaNode;
using P = kernel::Proposition;
constexpr std::size_t kSlots = 64;
constexpr std::size_t kNodes = 1024;
constexpr std::size_t kDepth = 32;

struct Invalid {
    const char* message;
};
void require(bool ok, const char* message = "invalid typed Law certificate") {
    if (!ok)
        throw Invalid{message};
}

void emit(std::string& out, const N& node, std::size_t depth) {
    require(depth <= kDepth && node.tag.size() <= 65 && node.parts.size() <= kSlots);
    out += " (" + node.tag + " " + std::to_string(node.slot);
    for (const auto& child : node.parts)
        emit(out, child, depth + 1);
    require(out.size() < kMaxEvidenceText);
    out.push_back(')');
}

struct Cursor {
    std::string_view text;
    std::size_t remaining{kNodes};

    N read(std::size_t depth) {
        require(depth <= kDepth && remaining && text.starts_with(" ("), "malformed or excessive typed Law");
        --remaining;
        text.remove_prefix(2);
        const auto end = text.find(' ');
        require(end && end <= 65);
        N node{std::string(text.substr(0, end))};
        text.remove_prefix(end + 1);
        const auto [last, error] = std::from_chars(text.data(), text.data() + text.size(), node.slot);
        require(error == std::errc{});
        text.remove_prefix(static_cast<std::size_t>(last - text.data()));
        while (text.starts_with(" (")) {
            require(node.parts.size() < kSlots);
            node.parts.push_back(read(depth + 1));
        }
        require(text.starts_with(')'));
        text.remove_prefix(1);
        return node;
    }
};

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

bool name(const N& n) {
    if (!n.tag.starts_with("name_") || n.tag.size() <= 5 || n.slot || !n.parts.empty())
        return false;
    for (std::size_t i = 5; i < n.tag.size(); ++i) {
        const auto c = n.tag[i];
        if (!(('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z') || (i > 5 && (('0' <= c && c <= '9') || c == '_'))))
            return false;
    }
    return true;
}

bool same_structure(const N& a, const N& b) {
    if (a.parts.size() != b.parts.size() || a.parts.front() != b.parts.front())
        return false;
    for (std::size_t i = 2; i < a.parts.size(); ++i)
        if (a.parts[i] != b.parts[i])
            return false;
    return true;
}

// Field signatures are abstracted over exactly slot zero, even when
// the actual carrier happens to coincide with another concrete field.
N field_type(const N& t, const N& carrier) {
    if (t.tag == "rigid")
        return carrier;
    N result{t.tag, t.slot};
    for (const auto& child : t.parts)
        result.parts.push_back(field_type(child, carrier));
    return result;
}

void type(const N& t, const std::vector<N>& context, bool binder) {
    if (slot(t, "rigid", context.size())) {
        require(context[t.slot].tag == "sort", "expected an earlier type slot");
        return;
    }
    if (binder && t.tag == "dict") {
        require(t.slot == 0 && t.parts.size() >= 3 && name(t.parts[0]), "invalid structure declaration");
        const auto& carrier = t.parts[1];
        type(carrier, context, false);
        require((carrier.tag == "rigid" && shape(context[carrier.slot], "sort", 0)) || carrier.tag == "natural" ||
                    carrier.tag == "integer" || carrier.tag == "boolean",
                "expected a level-zero structure carrier");
        std::set<std::string> fields;
        for (std::size_t i = 2; i < t.parts.size(); ++i) {
            const auto& field = t.parts[i];
            require(shape(field, "field", 2) && name(field.parts[0]) && fields.insert(field.parts[0].tag).second &&
                        field.parts[1].tag != "prop",
                    "invalid or duplicate structure field");
            type(field.parts[1], {N{"sort"}}, false);
        }
        for (const auto& prior : context)
            if (prior.tag == "dict" && prior.parts.front() == t.parts.front())
                require(same_structure(prior, t), "inconsistent structure declaration");
        return;
    }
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
    if (shape(t, "prop", 0) || shape(t, "integer", 0) || shape(t, "natural", 0) || shape(t, "boolean", 0))
        return;
    require(t.tag == "fn" && t.slot == 0 && t.parts.size() >= 2, "invalid typed signature");
    for (const auto& child : t.parts)
        type(child, context, false);
}

void proposition(const N& p, std::vector<N>& context);

N infer(const N& term, const std::vector<N>& context) {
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
        const auto signature = field_type(dict.parts[2 + i].parts[1], dict.parts[1]);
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
        require(t.tag != "sort" && t.tag != "level" && t.tag != "dict", "static parameter used as a term");
        return t;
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
        context.push_back(p.parts[0]);
        proposition(p.parts[1], context);
        context.pop_back();
        return;
    }
    if (shape(p, "imp", 2) || shape(p, "and", 2) || shape(p, "or", 2)) {
        for (const auto& part : p.parts)
            proposition(part, context);
        return;
    }
    if (shape(p, "eq", 2)) {
        const auto& left = infer(p.parts[0], context);
        require(left == infer(p.parts[1], context), "equality operands have different types");
        require(left.tag != "fn" && left.tag != "prop", "function or proposition comparison");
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
        if (to.tag == "rigid") {
            type(to, actual, false);
            level = actual[to.slot];
        } else if (to.tag == "sort") {
            type(to, actual, true);
            require(to.slot < 255, "universe successor overflow");
            level = to;
            ++level.slot;
        } else {
            require(shape(to, "integer", 0) || shape(to, "natural", 0) || shape(to, "boolean", 0),
                    "expected a type argument");
        }
        require(universe(lookup(formal, index)) == level && sorts.emplace(index, to).first->second == to,
                "incompatible parametric Law application");
    }

    void match(const N& from, const N& to) {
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
        if (n.tag == "rigid" && frame.terms == &values) {
            require(sorts.contains(n.slot), "unresolved type parameter");
            return sorts.at(n.slot);
        }
        N out{n.tag, n.slot};
        for (std::size_t i = 0; i < n.parts.size(); ++i) {
            auto inner = bound;
            if (i == 1 && (n.tag == "all" || n.tag == "some"))
                ++inner;
            if (i == 1 && n.tag == "lambda")
                inner += n.parts.front().parts.size();
            out.parts.push_back(rewrite(n.parts[i], frame, inner, depth + 1));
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
};

N instantiate(const N& law, const N& edge, const std::vector<SchemaClaim>& prefix) {
    require(edge.tag == "forall_elim" && edge.slot < prefix.size() && !edge.parts.empty(),
            "missing or cyclic typed Law dependency");
    const auto& earlier = prefix[edge.slot];
    require(shape(earlier.statement, "law", 4) && earlier.identity.size() == 64);
    require(shape(edge.parts[0], "d" + earlier.identity, 0), "typed Law dependency identity mismatch");
    const auto& prior = earlier.statement.parts;
    const auto& formals = prior[0].parts;
    const auto& actuals = law.parts[0].parts;
    Substitution substitution{formals, actuals, {}, {}, {}};
    const bool explicit_types = edge.parts.size() == formals.size() + 1;
    std::size_t argument = 1;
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
        if (formals[i].tag == "dict") {
            const auto& dict = formals[i].parts;
            if (slot(arg, "ref", actuals.size())) {
                const auto& other = actuals[position];
                require(other.tag == "dict" && same_structure(formals[i], other), "different structure declaration");
                substitution.match(dict[1], other.parts[1]);
            } else {
                require(arg.tag == "record" && arg.slot == 0 && arg.parts.size() + 1 == dict.size() &&
                            arg.parts[0] == dict[0],
                        "incompatible dictionary argument");
                for (std::size_t j = 2; j < dict.size(); ++j)
                    substitution.match(field_type(dict[j].parts[1], dict[1]), infer(arg.parts[j - 1], actuals));
            }
        } else
            substitution.match(formals[i], infer(arg, actuals));
        substitution.values.emplace(i, arg);
    }
    require(argument == edge.parts.size() &&
                substitution.sorts.size() + substitution.levels.size() + substitution.values.size() == formals.size(),
            "incompatible parametric Law application");
    require(substitution.apply(prior[2]) == law.parts[2], "instantiated result differs from the requested goal");
    N result{"top"};
    auto context = actuals;
    for (const auto& premise : prior[1].parts)
        result = N{"and", 0, {std::move(result), substitution.apply(premise)}};
    proposition(result, context);
    return result;
}

// Interpret the structural proof uniformly at every valuation. An atom
// is an opaque equality token. No decision or equality rule may inspect it.
struct Reduction {
    std::map<std::string, std::uint32_t> atoms;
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
        // Sufficient in positive position only. Congruence has no converse.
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
        if (n.tag == "top")
            return truth();
        if (n.tag == "bottom")
            return P::falsity();
        if (n.tag == "eq")
            return equality(n.parts[0], n.parts[1], positive);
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

bool structural(const kernel::ProofTerm& proof, std::size_t depth) {
    if (depth > 128)
        return false;
    const auto& node = proof.node;
    if (std::holds_alternative<kernel::Hypothesis>(node))
        return true;
    if (const auto* intro = std::get_if<kernel::ImplicationIntroduction>(&node))
        return structural(*intro->body, depth + 1);
    if (const auto* elim = std::get_if<kernel::ImplicationElimination>(&node))
        return structural(*elim->evidence, depth + 1) && structural(*elim->premise, depth + 1);
    if (const auto* intro = std::get_if<kernel::ConjunctionIntroduction>(&node))
        return structural(*intro->left, depth + 1) && structural(*intro->right, depth + 1);
    if (const auto* elim = std::get_if<kernel::ConjunctionElimination>(&node))
        return structural(*elim->evidence, depth + 1);
    if (const auto* intro = std::get_if<kernel::DisjunctionIntroduction>(&node))
        return structural(*intro->evidence, depth + 1);
    if (const auto* elim = std::get_if<kernel::FalsityElimination>(&node))
        return structural(*elim->evidence, depth + 1);
    return false;
}
} // namespace

std::string encode_schema(const SchemaNode& statement) {
    std::string out = "schema1";
    try {
        emit(out, statement, 0);
    } catch (const Invalid&) {
        return {};
    }
    return out;
}

std::expected<SchemaClaim, std::string> reduce_schema(std::string_view certificate,
                                                      const std::vector<SchemaClaim>& prefix) {
    try {
        require(certificate.size() <= kMaxEvidenceText && certificate.starts_with("schema1 "),
                "typed Law version or size");
        Cursor cursor{certificate.substr(7)};
        auto law = cursor.read(0);
        require(cursor.text.empty() && shape(law, "law", 4) && encode_schema(law) == certificate);
        const auto& ctx = law.parts[0];
        const auto& given = law.parts[1];
        require(ctx.tag == "context" && !ctx.slot && given.tag == "given" && !given.slot &&
                given.parts.size() <= kDepth);
        std::vector<N> context;
        bool value = false;
        for (const auto& binder : ctx.parts) {
            type(binder, context, true);
            const bool fixed =
                binder.tag == "sort" || binder.tag == "level" || binder.tag == "prop" || binder.tag == "dict";
            require(!value || !fixed, "static binder after value");
            value |= !fixed && binder.tag != "fn";
            context.push_back(binder);
        }
        for (const auto& premise : given.parts)
            proposition(premise, context);
        proposition(law.parts[2], context);
        const auto& edge = law.parts[3];
        Reduction reduction;
        const auto* body = &law.parts[2];
        while (body->tag == "all")
            body = &body->parts[1];
        auto goal = shape(edge, "direct", 0) ? reduction.formula(*body, true)
                                             : reduction.formula(instantiate(law, edge, prefix), true);
        for (auto it = given.parts.rbegin(); it != given.parts.rend(); ++it)
            goal = P::implication(reduction.formula(*it, false), std::move(goal));
        if (!reduction.atoms.empty())
            for (std::size_t i = 0; i <= reduction.atoms.size(); ++i)
                goal = P::for_all(Reduction::token(), std::move(goal));
        source::Hasher identity;
        identity.update_field(kernel::kKernelVersion);
        identity.update_field(kernel::kFormalCoreVersion);
        identity.update_field(certificate);
        return SchemaClaim{std::move(law), identity.finish().to_hex(), std::move(goal)};
    } catch (const Invalid& error) {
        return std::unexpected(std::string(error.message));
    }
}

bool uniform_schema_proof(const kernel::Proposition& goal, const kernel::ProofTerm& proof) {
    auto* p = &proof;
    auto* g = &goal;
    while (const auto* q = std::get_if<kernel::Forall>(&g->node)) {
        const auto* intro = std::get_if<kernel::ForallIntroduction>(&p->node);
        if (!intro)
            return false;
        g = &*q->body;
        p = &*intro->body;
    }
    return structural(*p, 0);
}
std::expected<void, std::string> validate_reductions(const EvidenceDocument& document) {
    std::vector<SchemaClaim> schemas;
    std::size_t remaining = 16 * 1024 * 1024;
    for (const auto& entry : document.obligations) {
        if (entry.schema.empty()) {
            if (entry.id.starts_with("typed:"))
                return std::unexpected("missing typed Law certificate");
            continue;
        }
        if (entry.schema.size() > remaining)
            return std::unexpected("typed Law reduction limit");
        remaining -= entry.schema.size();
        auto claim = reduce_schema(entry.schema, schemas);
        if (!claim)
            return std::unexpected(claim.error());
        if (!entry.proof || !entry.premises.empty() || entry.origin != "law proposition" || entry.subject.empty() ||
            entry.id != "typed:" + claim->identity || claim->goal != entry.goal ||
            !uniform_schema_proof(claim->goal, *entry.proof))
            return std::unexpected("typed Law goal, proof or identity mismatch");
        schemas.push_back(std::move(*claim));
    }
    return {};
}
} // namespace cppl::artifact
