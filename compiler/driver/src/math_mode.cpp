// SPEC: LAW-001, SCHEMA-008, SCHEMA-015, SCHEMA-066. Select declarations
// from the existing C++L recognizer, never from filenames or text searches.
#include "math_mode.hpp"

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "math_schema.hpp"

#include <algorithm>
#include <cstddef>
#include <map>
#include <memory>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver::math {
namespace {
bool mathematical_parameters(const frontend::TokenStream& stream, source::ByteSpan params) {
    const auto& tokens = stream.tokens();
    auto it = std::lower_bound(tokens.begin(), tokens.end(), params.offset,
                               [](const frontend::Token& t, std::size_t offset) { return t.span.offset < offset; });
    for (; it != tokens.end() && it->span.offset < params.end(); ++it) {
        if (!it->is_punctuator("@") || it + 1 == tokens.end())
            continue;
        const auto& name = *(it + 1);
        if (it->span.end() != name.span.offset || name.span.end() > params.end())
            continue;
        if (name.text == "Type" || name.text == "Fn" || name.text == "Level" || name.text == "Prop" ||
            name.text == "Family" || name.text == "Instance" || name.text == "Sized" || name.text == "Fin" ||
            name.text == "Subtype" || name.text == "Sigma" || name.text == "Pi")
            return true;
    }
    return false;
}
// SCHEMA-067. Infer a uniform substitution for each rigid sort in an
// earlier telescope. Equality of integer representations cannot justify
// assigning two different types to one sort. The ordinary proof pipeline
// still checks the exact proposition, premises, and evidence reference.
struct Signature {
    std::set<std::string> sorts;
    std::vector<Node> values;
    std::map<std::string, std::size_t> slots;
    explicit Signature(const Node& law) {
        for (const auto& binder : law[0].parts) {
            if (binder[0].text == "@Type")
                sorts.insert(binder.text);
            else {
                slots.emplace(binder.text, values.size());
                values.push_back(binder[0]);
            }
        }
    }

    bool accepts(const Signature& actual, const std::vector<std::size_t>& positions) const {
        if (values.size() != positions.size())
            return false;
        std::map<std::string, std::string> substitution;
        const auto match = [&](const auto& self, const Node& type, const Node& argument) -> bool {
            if (sorts.contains(type.text)) {
                if (!actual.sorts.contains(argument.text) && argument.text != "@Z")
                    return false;
                return substitution.emplace(type.text, argument.text).first->second == argument.text;
            }
            if (type.text != argument.text || type.parts.size() != argument.parts.size())
                return false;
            for (std::size_t i = 0; i < type.parts.size(); ++i)
                if (!self(self, type[i], argument[i]))
                    return false;
            return true;
        };
        for (std::size_t i = 0; i < values.size(); ++i)
            if (!match(match, values[i], actual.values.at(positions[i])))
                return false;
        return substitution.size() == sorts.size();
    }
};
} // namespace

std::unique_ptr<const std::string> lower_general(const frontend::TokenStream& stream, const frontend::Syntax& syntax,
                                                 diagnostics::Engine& engine) {
    constexpr std::size_t expansion_limit = 16 * 1024 * 1024;
    std::string result;
    std::size_t cursor = 0, expanded = 0;
    std::map<std::size_t, const frontend::ProofDeclaration*> bodies;
    for (const auto& proof : syntax.proofs)
        if (proof.inline_law)
            bodies.emplace(*proof.inline_law, &proof);
    std::map<std::string, Signature> signatures;
    for (std::size_t i = 0; i < syntax.laws.size(); ++i) {
        const auto& decl = syntax.laws[i];
        if (!mathematical_parameters(stream, decl.parameters))
            continue;
        try {
            auto span = decl.range.span;
            if (decl.trusted || decl.owner || span.offset < cursor || span.end() > stream.text().size())
                throw Error(1, "expected a non-trusted namespace-scope parametric Law");
            auto written = stream.spelling(span);
            // Do not swallow line markers, pragmas, or parts of other declarations.
            if (written.contains('#'))
                throw Error(1, "directive inside a parametric Law");
            const auto body = bodies.find(i);
            const auto unit = body == bodies.end() ? parse(written) : parse(std::string(written) + ";");
            if (unit.parts.size() != 1 || unit[0].form != Form::Schema || unit[0].text != decl.name)
                throw Error(1, "expected exactly one matching parametric Law");
            auto law = general_law(unit[0]);
            Signature signature(unit[0]);
            if (body != bodies.end()) {
                const auto& steps = body->second->statements;
                if (steps.size() != 1 || steps.front().kind != frontend::ProofStatementKind::Exact ||
                    !steps.front().evidence_scope.empty())
                    throw Error(1, "expected exact with an earlier parametric Law");
                const auto& step = steps.front();
                const auto prior = signatures.find(step.reference);
                std::vector<std::size_t> positions;
                if (step.arguments.empty()) {
                    for (std::size_t slot = 0; slot < signature.values.size(); ++slot)
                        positions.push_back(slot);
                } else {
                    for (const auto& argument : step.arguments) {
                        const auto found = signature.slots.find(std::string(stream.spelling(argument.span)));
                        if (found == signature.slots.end())
                            throw Error(1, "expected a bound parametric argument");
                        positions.push_back(found->second);
                    }
                }
                if (prior == signatures.end() || !prior->second.accepts(signature, positions))
                    throw Error(1, "incompatible parametric Law application");
                law.back() = ' ';
                if (!step.arguments.empty()) {
                    // Only these binders correspond one-to-one to ordinary
                    // parameters. A Sigma, for example, has two components.
                    for (const auto& value : signature.values)
                        if (!signature.sorts.contains(value.text) && value.text != "@Z" && value.text != "@N" &&
                            value.text != "bool" && value.text != "@Fn")
                            throw Error(1, "unsupported explicit argument carrier");
                    const auto proof = body->second->body;
                    if (proof.offset != span.end() || proof.end() > stream.text().size())
                        throw Error(1, "parametric proof span mismatch");
                    span.length += proof.length;
                    written = stream.spelling(span);
                    if (written.contains('#'))
                        throw Error(1, "directive inside a parametric proof");
                    law += "{ exact " + step.reference + "(";
                    for (std::size_t j = 0; j < positions.size(); ++j)
                        law += (j ? ", schemaV" : "schemaV") + std::to_string(positions[j]);
                    law += "); }";
                }
            }
            if (!signatures.emplace(decl.name, std::move(signature)).second)
                throw Error(1, "ambiguous parametric Law name");
            if (law.size() > expansion_limit - expanded)
                throw Error(1, "parametric Law expansion limit");
            expanded += law.size();
            result.append(stream.text().substr(cursor, span.offset - cursor));
            result += law;
            result.append(static_cast<std::size_t>(std::ranges::count(written, '\n')), '\n');
            cursor = span.end();
        } catch (const Error& error) {
            diagnostics::Diagnostic issue;
            issue.severity = diagnostics::Severity::Error;
            issue.category = diagnostics::Category::CpplSyntax;
            issue.location = decl.keyword_location;
            issue.message = "parametric Law '" + decl.name + "': " + error.what();
            engine.report(std::move(issue));
            return {};
        }
    }
    if (cursor == 0)
        return {};
    result.append(stream.text().substr(cursor));
    return std::make_unique<const std::string>(std::move(result));
}
} // namespace cppl::driver::math
