// SPEC: SCHEMA-003, SCHEMA-019 through SCHEMA-024, SCHEMA-067.
// A signature is closed. Every index in it denotes an earlier slot of
// the declaration, never an ambient slot in the application.
#include "cppl/artifact/evidence.hpp"
#include "evidence_definitions.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_schema_reader.hpp"

#include <cstddef>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {
namespace {
using N = SchemaNode;

bool form(const N& n, std::string_view tag, std::size_t arity) {
    return n.tag == tag && !n.slot && n.parts.size() == arity;
}

struct Images {
    const Telescope& args;
    std::size_t remaining{kNodes * 4};

    void charge(const N& node, std::size_t depth) {
        if (!remaining || depth > 2 * kDepth)
            throw Invalid{"telescope substitution limit"};
        --remaining;
        for (const auto& child : node.parts)
            charge(child, depth + 1);
    }

    const N& image(std::size_t slot) const {
        if (slot >= args.size())
            throw Invalid{"unbound telescope index"};
        return args[slot];
    }

    N replace(const N& n, std::size_t depth = 0) {
        if (!remaining || depth > 2 * kDepth)
            throw Invalid{"telescope substitution limit"};
        --remaining;
        if (n.tag == "rigid" || n.tag == "ref") {
            const auto& actual = image(n.slot);
            charge(actual, depth);
            return actual;
        }
        if (n.tag == "sort" && !n.parts.empty()) {
            const auto& actual = image(n.parts.front().slot);
            if (actual.tag == "numeral") {
                if (actual.slot > 255 || n.slot > 255 - actual.slot)
                    throw Invalid{"telescope universe overflow"};
                return {"sort", n.slot + actual.slot};
            }
            if (actual.tag != "ref")
                throw Invalid{"expected level argument"};
            return {"sort", n.slot, {N{"base", actual.slot}}};
        }
        // Nested declarations own independent scopes. Only their
        // actual arguments live inside this enclosing telescope.
        if (n.tag == "dict") {
            auto out = n;
            auto& carrier = out.parts[1];
            if (carrier.tag == "parameters")
                carrier.parts[1] = replace(carrier.parts[1], depth + 1);
            else
                carrier = replace(carrier, depth + 1);
            charge(out, depth);
            return out;
        }
        if (n.tag == "lambda" || n.tag == "all" || n.tag == "some" || n.tag == "step")
            throw Invalid{"nested value binder in telescope index"};
        N out{n.tag, n.slot};
        if (n.tag == "member" || n.tag == "invoke" || n.tag == "call") {
            const auto& actual = image(n.slot);
            if (actual.tag != "ref")
                throw Invalid{"expected a named telescope argument"};
            out.slot = actual.slot;
        }
        for (const auto& child : n.parts)
            out.parts.push_back(replace(child, depth + 1));
        return out;
    }
};
} // namespace

SchemaNode specialized(const SchemaNode& expression, const Telescope& args) {
    return Images{args}.replace(expression);
}

SchemaNode value_level(const N& t, const Telescope& context) {
    if (t.tag == "rigid")
        return context.at(t.slot);
    if (t.tag == "seq" || t.tag == "sized" || t.tag == "set" || t.tag == "map")
        return value_level(t.parts.front(), context);
    if (t.tag == "fiber" && context.at(t.slot).parts.size() == 2)
        return specialized(context[t.slot].parts[1], t.parts);
    return {"sort"};
}

void check_telescope(const N& signature) {
    if (signature.tag != "telescope" || signature.slot || signature.parts.empty() || signature.parts.size() > kSlots)
        throw Invalid{"invalid parameter telescope"};
    Telescope prefix;
    bool seen_value = false;
    for (const auto& formal : signature.parts) {
        check_type(formal, prefix, true);
        const bool fixed = formal.tag == "level" || formal.tag == "dict" || formal.tag == "sort";
        if ((!fixed && !ordinary(formal)) || (seen_value && fixed && formal.tag != "sort"))
            throw Invalid{"invalid ordered parameter kind"};
        seen_value |= !fixed;
        prefix.push_back(formal);
    }
}

void check_indices(const N& signature, const Telescope& args, const Telescope& context) {
    if (signature.parts.size() != args.size())
        throw Invalid{"ordered application arity"};
    Images images{args};
    for (std::size_t i = 0; i < args.size(); ++i) {
        const auto& actual = args[i];
        const auto expected = images.replace(signature.parts[i]);
        const bool named = actual.tag == "ref" && actual.parts.empty() && actual.slot < context.size();
        if (expected.tag == "level") {
            const bool literal = actual.tag == "numeral" && actual.parts.empty() && actual.slot <= 255;
            const bool variable = named && context[actual.slot].tag == "level";
            if (!literal && !variable)
                throw Invalid{"expected ordered level argument"};
        } else if (expected.tag == "sort") {
            check_type(actual, context, actual.tag == "sort");
            auto level = value_level(actual, context);
            if (actual.tag == "sort") {
                if (actual.slot >= 255)
                    throw Invalid{"ordered universe successor overflow"};
                level = actual;
                ++level.slot;
            } else if (!ordinary(actual))
                throw Invalid{"expected ordered type argument"};
            if (level != expected)
                throw Invalid{"ordered type argument universe mismatch"};
        } else if (expected.tag == "dict") {
            if (!named || context[actual.slot] != expected)
                throw Invalid{"different ordered instance parameter"};
        } else if (infer_type(actual, context) != expected)
            throw Invalid{"ordered value argument type mismatch"};
    }
}

bool same_structure(const N& a, const N& b) {
    if (a.parts.size() != b.parts.size() || a.parts.front() != b.parts.front())
        return false;
    const auto& ac = a.parts[1];
    const auto& bc = b.parts[1];
    if (ac.tag == "parameters" || bc.tag == "parameters") {
        if (!form(ac, "parameters", 2) || !form(bc, "parameters", 2) || ac.parts[0] != bc.parts[0])
            return false;
    }
    for (std::size_t field = 2; field < a.parts.size(); ++field)
        if (a.parts[field] != b.parts[field])
            return false;
    return true;
}

SchemaNode field_type(const N& t, const N& carrier) {
    if (carrier.tag == "parameters")
        return specialized(t, carrier.parts[1].parts);
    return specialized(t, {carrier});
}
void check_structure(const N& t, const Telescope& context) {
    if (t.slot || t.parts.size() < 3 || !identifier(t.parts[0]))
        throw Invalid{"invalid structure declaration"};
    const auto& carrier = t.parts[1];
    Telescope locals{N{"sort"}};
    if (form(carrier, "parameters", 2)) {
        const auto& signature = carrier.parts[0];
        const auto& actual = carrier.parts[1];
        check_telescope(signature);
        if (!form(actual, "actuals", signature.parts.size()))
            throw Invalid{"invalid structure parameter list"};
        check_indices(signature, actual.parts, context);
        locals = signature.parts;
    } else {
        check_type(carrier, context, false);
        if (!((carrier.tag == "rigid" && form(context[carrier.slot], "sort", 0)) || carrier.tag == "natural" ||
              carrier.tag == "integer" || carrier.tag == "boolean" || carrier.tag == "fin"))
            throw Invalid{"expected a level-zero structure carrier"};
    }
    std::set<std::string> fields;
    for (std::size_t i = 2; i < t.parts.size(); ++i) {
        const auto& field = t.parts[i];
        if (!form(field, "field", 2) || !identifier(field.parts[0]) || !fields.insert(field.parts[0].tag).second ||
            field.parts[1].tag == "prop")
            throw Invalid{"invalid or duplicate structure field"};
        check_type(field.parts[1], locals, false);
        check_type(field_type(field.parts[1], carrier), context, false);
    }
    for (const auto& prior : context)
        if (prior.tag == "dict" && prior.parts.front() == t.parts.front() && !same_structure(prior, t))
            throw Invalid{"inconsistent structure declaration"};
}

void check_fiber(const N& t, const N& family, const Telescope& context) {
    if (family.tag != "family")
        throw Invalid{"expected a type family"};
    const auto& domain = family.parts.front();
    if (family.parts.size() == 2) {
        check_indices(domain, t.parts, context);
        (void)value_level(t, context);
        return;
    }
    if (t.parts.size() != 1)
        throw Invalid{"family application arity"};
    const auto& index = t.parts.front();
    if (domain.tag == "natural") {
        if (infer_type(index, context) != domain)
            throw Invalid{"different family index type"};
        return;
    }
    check_type(index, context, index.tag == "sort");
    auto level = value_level(index, context);
    if (index.tag == "sort") {
        if (index.slot >= 255)
            throw Invalid{"family universe successor overflow"};
        level = index;
        level.slot = index.slot + 1;
    } else if (!ordinary(index))
        throw Invalid{"invalid family type argument"};
    if (domain != level)
        throw Invalid{"different family universe"};
}

} // namespace cppl::artifact::detail
