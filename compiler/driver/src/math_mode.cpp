// SPEC: LAW-001, SCHEMA-008, SCHEMA-015, SCHEMA-066. Select declarations
// from the existing CPPL recognizer, never from filenames or text searches.
#include "math_mode.hpp"

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "math_elaboration.hpp"
#include "math_encode.hpp"
#include "math_schema.hpp"
#include "math_typed.hpp"
#include "math_typed_quotient.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <functional>
#include <iterator>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver::math {
namespace {
struct Source {
    source::ByteSpan span;
    source::SourceLocation location;
    const frontend::ProofDeclaration* proof{};
    const frontend::LawDeclaration* law{};
};

struct Auxiliary {
    Source source;
    Node node;
};

// Map a failure only to an actual source token. Synthetic terminators and
// errors without a token retain the enclosing declaration's location.
void place(const frontend::TokenStream& stream, source::ByteSpan span, const Error& error,
           source::SourceLocation& location) {
    if (error.offset >= span.length)
        return;
    const auto offset = span.offset + error.offset;
    const auto& tokens = stream.tokens();
    // The mathematical lexer splits some C++ tokens: an error inside one
    // is reported at its own column of that token's line.
    const auto after =
        std::ranges::upper_bound(tokens, offset, std::less<>{}, [](const frontend::Token& t) { return t.span.offset; });
    if (after != tokens.begin() && offset < std::prev(after)->span.end()) {
        location = stream.location_of(*std::prev(after));
        location.column += static_cast<std::uint32_t>(offset - std::prev(after)->span.offset);
    }
}

Node parse_source(const frontend::TokenStream& stream, source::ByteSpan span, source::SourceLocation& location,
                  bool inline_proof = false) {
    const auto written = stream.spelling(span);
    try {
        return inline_proof ? parse(std::string(written) + ";") : parse(written);
    } catch (const Error& error) {
        place(stream, span, error, location);
        throw;
    }
}

// Only stand-alone declarations at namespace scope enter this pass, those of a
// namespace like those of the file (SCOPE-002). Grouping keeps a nested match
// body inside its definition. parse() independently checks all tokens,
// including the end of the proposed replacement. A declaration whose end is
// found is refused on its own through `refuse`, and the next one is still read;
// one whose end is not found stops here.
std::vector<Auxiliary> auxiliaries(const frontend::TokenStream& stream, source::SourceLocation& location,
                                   std::string& subject, const std::function<void(const Error&)>& refuse) {
    std::vector<Auxiliary> found;
    const auto& tokens = stream.tokens();
    // The brackets open around a token, without the braces of namespaces.
    std::size_t depth = 0;
    for (std::size_t i = 0; i + 1 < tokens.size(); ++i) {
        const auto& token = tokens[i];
        if (token.is_punctuator("(") || token.is_punctuator("[") ||
            (token.is_punctuator("{") && (depth || !frontend::keeps_namespace_scope(tokens, i))))
            ++depth;
        if (depth && (token.is_punctuator(")") || token.is_punctuator("]") || token.is_punctuator("}")))
            --depth;
        if (depth || !token.is_punctuator("@") || token.span.end() != tokens[i + 1].span.offset ||
            !frontend::mathematical_declaration(tokens[i + 1].text))
            continue;
        location = stream.location_of(token);
        subject.clear();
        if (i + 2 < tokens.size() && tokens[i + 2].is(frontend::TokenKind::Identifier))
            subject = std::string(tokens[i + 2].text);
        const bool alone = !i || tokens[i - 1].is_punctuator(";") || tokens[i - 1].is_punctuator("}") ||
                           tokens[i - 1].is_punctuator("{");
        const auto stop = [&](const char* reason) {
            return Error(1, alone ? reason : "expected a stand-alone mathematical declaration");
        };
        const bool block = tokens[i + 1].text == "inductive" || tokens[i + 1].text == "structure";
        std::size_t braces = 0;
        std::size_t end = i + 2;
        for (; end < tokens.size(); ++end) {
            if (tokens[end].is_punctuator("{"))
                ++braces;
            if (tokens[end].is_punctuator("}")) {
                if (!braces)
                    throw stop("unexpected closing brace in mathematical declaration");
                if (--braces == 0 && block)
                    break;
            }
            if (!block && !braces && tokens[end].is_punctuator(";"))
                break;
        }
        if (end == tokens.size())
            throw stop("unterminated mathematical declaration");
        const source::ByteSpan span{token.span.offset, tokens[end].span.end() - token.span.offset};
        try {
            if (!alone)
                throw Error(1, "expected a stand-alone mathematical declaration");
            const auto written = stream.spelling(span);
            if (written.contains('#'))
                throw Error(1, "directive inside a mathematical declaration");
            auto unit = parse_source(stream, span, location);
            if (unit.parts.size() != 1 || unit[0].form == Form::Schema || unit[0].form == Form::Instantiate)
                throw Error(1, "expected a single mathematical declaration");
            found.push_back({{span, location}, std::move(unit.parts.front())});
        } catch (const Error& error) {
            refuse(error);
        }
        i = end;
    }
    return found;
}

using Path = std::vector<frontend::NamespaceStep>;

// A name of an auxiliary declaration or of a constructor, and the namespace of
// that declaration.
struct Declared {
    std::string name;
    Path path;
    bool type{};
};

// SCOPE-001. The declared names that a namespace sees, those of types among
// them, and the names that it does not see.
struct Visible {
    Names names{};
    Names types{};
    Names hidden{};
};

Visible visible(const std::vector<Declared>& declared, const Path& here) {
    Visible result;
    for (const auto& entry : declared) {
        const bool seen = frontend::sees(here, entry.path);
        (seen ? result.names : result.hidden).insert(entry.name);
        if (seen && entry.type)
            result.types.insert(entry.name);
    }
    std::erase_if(result.hidden, [&](const auto& name) { return result.names.contains(name); });
    return result;
}

// Takes the names that a proof gives to its own terms out of `names`. No
// expression names evidence.
void drop_own(const std::vector<frontend::ProofStatement>& statements, Names& names) {
    for (const auto& statement : statements) {
        if (statement.kind == frontend::ProofStatementKind::Let)
            names.erase(statement.reference);
        drop_own(statement.body, names);
        for (const auto& arm : statement.arms) {
            for (const auto& binder : arm.binders)
                names.erase(binder);
            drop_own(arm.statements, names);
        }
    }
}

// Whether a Law stands in the same namespace as the mathematical declaration at
// `offset`, which is a member of no class.
bool beside(const frontend::Syntax& syntax, const frontend::LawDeclaration& law, std::size_t offset) {
    return !law.owner &&
           frontend::namespace_path(syntax, law.range.span.offset) == frontend::namespace_path(syntax, offset);
}

// A bool-only Law has no @-binder to distinguish a schema intrinsic
// from an ordinary C++ call. Leave a possible prior C++ binding to Clang.
// Scan each prefix at most once, excluding earlier proof-only Laws.
struct BooleanCalls {
    std::size_t next{};
    std::size_t law{};
    std::size_t proof{};
    bool holds{};
    bool decide{};

    bool available(const frontend::TokenStream& stream, const frontend::Syntax& syntax, std::size_t before,
                   std::string_view name) {
        const auto& tokens = stream.tokens();
        while (next < tokens.size() && tokens[next].span.offset < before) {
            const auto& t = tokens[next++];
            while (law < syntax.laws.size() && syntax.laws[law].range.span.end() <= t.span.offset)
                ++law;
            if (law < syntax.laws.size() && syntax.laws[law].range.span.offset <= t.span.offset)
                continue;
            while (proof < syntax.proofs.size() && syntax.proofs[proof].body.end() <= t.span.offset)
                ++proof;
            if (proof < syntax.proofs.size() && syntax.proofs[proof].body.offset <= t.span.offset)
                continue;
            holds |= t.is_identifier("holds");
            decide |= t.is_identifier("decide");
        }
        return name == "holds" ? !holds : !decide;
    }
};

// GRAMMAR 3.1. A comma at the top level of an `expects` clause separates
// ordered premises. Read as C++, it would be the comma operator, which keeps
// only its right operand and so drops a premise without a diagnostic.
bool listed_premises(const frontend::TokenStream& stream, const frontend::LawDeclaration& decl) {
    const auto& tokens = stream.tokens();
    for (const auto& clause : decl.clauses) {
        if (clause.kind != frontend::ClauseKind::Expects)
            continue;
        const auto span = clause.expression;
        auto it = std::ranges::lower_bound(tokens, span.offset, std::less<>{},
                                           [](const frontend::Token& t) { return t.span.offset; });
        std::size_t depth = 0;
        for (; it != tokens.end() && it->span.offset < span.end(); ++it) {
            if (it->is_punctuator("(") || it->is_punctuator("[") || it->is_punctuator("{"))
                ++depth;
            else if (depth && (it->is_punctuator(")") || it->is_punctuator("]") || it->is_punctuator("}")))
                --depth;
            else if (!depth && it->is_punctuator(","))
                return true;
        }
    }
    return false;
}

// SCHEMA-008. The Law a written proof names of which every declaration the name
// can mean is `claimed`: a Law proven as a mathematical one, which the C++
// reading of the unit does not hold. A name the proof itself binds is not one.
std::string claimed_evidence(const frontend::Syntax& syntax, const frontend::LawDeclaration& decl,
                             const frontend::ProofDeclaration& proof, const std::function<bool(std::size_t)>& claimed) {
    using Kind = frontend::ProofStatementKind;
    std::set<std::string_view> bound;
    std::vector<frontend::ProofStatement> uses;
    const auto read = [&](const auto& self, const std::vector<frontend::ProofStatement>& steps) -> void {
        for (const auto& step : steps) {
            if (step.kind == Kind::Let || step.kind == Kind::Assume)
                bound.insert(step.reference);
            if (step.kind == Kind::Let || frontend::names_evidence(step.kind)) {
                frontend::ProofStatement use;
                use.reference = step.kind == Kind::Let ? step.evidence : step.reference;
                use.reference_span = step.kind == Kind::Let ? step.evidence_span : step.reference_span;
                use.evidence_scope = step.evidence_scope;
                uses.push_back(std::move(use));
            }
            self(self, step.body);
            for (const auto& arm : step.arms)
                self(self, arm.statements);
        }
    };
    read(read, proof.statements);
    for (const auto& use : uses) {
        if (use.reference.empty() || !use.evidence_scope.empty() || bound.contains(use.reference))
            continue;
        const auto visible = frontend::evidence_candidates(syntax, use, decl.owner);
        const auto body = [&](std::size_t index) {
            const auto& law = syntax.proofs[index].inline_law;
            return law && claimed(*law);
        };
        if (!(visible.laws.empty() && visible.proofs.empty()) && std::ranges::all_of(visible.laws, claimed) &&
            std::ranges::all_of(visible.proofs, body))
            return use.reference;
    }
    return {};
}

bool mathematical(const frontend::TokenStream& stream, const frontend::Syntax& syntax,
                  const frontend::LawDeclaration& decl, const Names& names, const Names& types, BooleanCalls& calls,
                  const frontend::ProofDeclaration* application) {
    const auto& tokens = stream.tokens();
    const auto params = decl.parameters;
    auto it = std::lower_bound(tokens.begin(), tokens.end(), params.offset,
                               [](const frontend::Token& t, std::size_t offset) { return t.span.offset < offset; });
    bool domain = false, collection = false;
    bool booleans = !decl.owner && !decl.trusted;
    std::size_t position = 0;
    bool intrinsic = false;
    std::set<std::string_view> collection_parameters;
    // Whether each open '<' of the body follows a collection type name.
    std::vector<bool> angles;
    const auto end = application ? application->body.end() : decl.range.span.end();
    for (; it != tokens.end() && it->span.offset < end; ++it) {
        if (it + 1 == tokens.end())
            break;
        const auto& next = *(it + 1);
        if (it->span.offset < params.end()) {
            if (position == 0)
                booleans &= it->is_identifier("bool");
            else if (position == 1)
                booleans &= it->is(frontend::TokenKind::Identifier);
            else
                booleans &= it->is_punctuator(",");
            position = (position + 1) % 3;
            if (next.is(frontend::TokenKind::Identifier) && names.contains(it->text))
                return true;
            // A mathematical type inside another, as in `@Seq<Rational>`.
            if (types.contains(it->text) &&
                ((it - 1)->is_punctuator("<") || next.is_punctuator(">") || next.is_punctuator(">>")))
                return true;
            if (collection && it->is(frontend::TokenKind::Identifier) && it != tokens.begin() &&
                ((it - 1)->is_punctuator(">") || (it - 1)->is_punctuator(">>"))) {
                collection_parameters.insert(it->text);
                collection = false;
            }
            if (it->is_punctuator("@") && it->span.end() == next.span.offset && next.span.end() <= params.end()) {
                if (frontend::mathematical_binder(next.text))
                    return true;
                domain |= frontend::domain_name(next.text);
                collection |= next.text == "Seq" || next.text == "Set" || next.text == "Map";
            }
            continue;
        }
        if (it->is_punctuator("@") && it->span.end() == next.span.offset && next.is_identifier("Fin"))
            return true;
        // COLLECTION-005. A collection literal with its type, `@Seq<T>{...}`,
        // exists only in a typed Law, whatever the parameters are. One pass
        // pairs each '<' of the body with its '>': the literal is the '<'
        // after `@Seq`, `@Set` or `@Map` whose '>' stands before '{'.
        if (it->is_punctuator("<")) {
            const bool named =
                it - tokens.begin() >= 2 && (it - 2)->is_punctuator("@") && (it - 2)->span.offset >= params.end() &&
                (it - 2)->span.end() == (it - 1)->span.offset &&
                ((it - 1)->is_identifier("Seq") || (it - 1)->is_identifier("Set") || (it - 1)->is_identifier("Map"));
            angles.push_back(named);
        } else if (it->is_punctuator(">") || it->is_punctuator(">>")) {
            for (int closing = it->is_punctuator(">") ? 1 : 2; closing > 0 && !angles.empty(); --closing) {
                const bool literal = angles.back() && closing == 1 && next.is_punctuator("{");
                angles.pop_back();
                if (literal)
                    return true;
            }
        }
        if ((domain || next.is_punctuator("(")) && names.contains(it->text))
            return true;
        if (!domain && (!booleans || position == 1))
            continue;
        // A comparison of actual collection binders needs the formal
        // extensional relation. Scalar observations keep ordinary typing.
        if (collection_parameters.contains(it->text) && (next.is_punctuator("==") || next.is_punctuator("!=")))
            return true;
        // A named premise starts after '(' or ','. Do not intercept the
        // colon of a conditional or ordinary two-argument at and contains.
        if (it->is(frontend::TokenKind::Identifier) && next.is_punctuator(":") && it != tokens.begin() &&
            ((it - 1)->is_punctuator("(") || (it - 1)->is_punctuator(","))) {
            if (domain)
                return true;
            intrinsic = true;
        }
        if (!domain) {
            if ((it->is_identifier("holds") || it->is_identifier("decide")) && next.is_punctuator("(") &&
                it != tokens.begin() && !(it - 1)->is_punctuator("::") && !(it - 1)->is_punctuator(".") &&
                !(it - 1)->is_punctuator("->")) {
                if (!calls.available(stream, syntax, decl.range.span.offset, it->text)) {
                    if (application)
                        throw Error(1, "ambiguous Boolean intrinsic in a mathematical application");
                    return false;
                }
                intrinsic = true;
            }
            continue;
        }
        if (next.is_punctuator("(") &&
            (it->text == "match" || it->text == "toInt" || it->text == "holds" || it->text == "decide" ||
             it->text == "heq" || it->text == "branch" || it->text == "transport" ||
             (it->text != "contains" && detail::model_operation(std::string(it->text)))))
            return true;
        // SCHEMA-085. A collection construction exists only in a typed Law.
        if (next.is_punctuator("(") && construction_name(it->text) && !names.contains(it->text) &&
            !(it - 1)->is_punctuator("::") && !(it - 1)->is_punctuator(".") && !(it - 1)->is_punctuator("->"))
            return true;
        // COLLECTION-005. So does the empty literal `{}` where an operand
        // stands: after '(', ',', '==', '!=', '?' or ':'.
        if (it->is_punctuator("{") && next.is_punctuator("}") &&
            ((it - 1)->is_punctuator("(") || (it - 1)->is_punctuator(",") || (it - 1)->is_punctuator("==") ||
             (it - 1)->is_punctuator("!=") || (it - 1)->is_punctuator("?") || (it - 1)->is_punctuator(":")))
            return true;
    }
    return intrinsic || application || ((domain || (booleans && position != 1)) && listed_premises(stream, decl));
}

// The statement of a Law that is read with the grammar of mathematical Laws.
Node read_law(const frontend::TokenStream& stream, const frontend::LawDeclaration& decl, bool inline_proof,
              source::SourceLocation& location) {
    const auto span = decl.range.span;
    if (decl.trusted || decl.owner || span.end() > stream.text().size())
        throw Error(1, "expected a non-trusted namespace-scope parametric Law");
    if (stream.spelling(span).contains('#'))
        throw Error(1, "directive inside a parametric Law");
    auto parsed = parse_source(stream, span, location, inline_proof);
    if (parsed.parts.size() != 1 || parsed[0].form != Form::Schema || parsed[0].text != decl.name)
        throw Error(1, "expected exactly one matching parametric Law");
    return std::move(parsed.parts.front());
}

// SCHEMA-008, SCHEMA-098. Why a Law that is read as C++ is not read as a
// mathematical one, as far as its declaration says so.
std::string uncited(const frontend::TokenStream& stream, const frontend::LawDeclaration& decl) {
    if (decl.trusted)
        return "it is trusted, and a mathematical Law is proven without assumptions";
    if (decl.owner)
        return "it is a member of the class '" + decl.owner->name + "'";
    const auto& tokens = stream.tokens();
    auto it = std::ranges::lower_bound(tokens, decl.parameters.offset, std::less<>{},
                                       [](const frontend::Token& t) { return t.span.offset; });
    std::ptrdiff_t depth = 0;
    bool type = true;
    for (; it != tokens.end() && it->span.offset < decl.parameters.end(); ++it) {
        if (type && !it->is_punctuator("@") && !it->is_identifier("bool"))
            return "it has a parameter of a C++ type, which begins with '" + std::string(it->text) +
                   "', and a mathematical Law is stated over mathematical domains";
        type = depth == 0 && it->is_punctuator(",");
        if (it->is_punctuator("<") || it->is_punctuator("("))
            ++depth;
        else if (it->is_punctuator(">") || it->is_punctuator(")"))
            --depth;
        else if (it->is_punctuator(">>"))
            depth -= 2;
    }
    return {};
}

Error misread(const std::string& named, const std::string& reason) {
    return {1, "its proof names '" + named +
                   "', which is proven as a mathematical Law, so it is read as one itself, but " + reason +
                   " (SCHEMA-008)"};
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
void application(const frontend::TokenStream& stream, Source& source, const Node& node, std::string& law,
                 std::map<std::string, Signature>& signatures) {
    auto& span = source.span;
    Signature signature(node);
    if (source.proof) {
        const auto& steps = source.proof->statements;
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
            const auto proof = source.proof->body;
            if (proof.offset != span.end() || proof.end() > stream.text().size())
                throw Error(1, "parametric proof span mismatch");
            span.length += proof.length;
            const auto written = stream.spelling(span);
            if (written.contains('#'))
                throw Error(1, "directive inside a parametric proof");
            law += "{ exact " + step.reference + "(";
            for (std::size_t j = 0; j < positions.size(); ++j)
                law += (j ? ", schemaV" : "schemaV") + std::to_string(positions[j]);
            law += "); }";
        }
    }
    if (!signatures.emplace(node.text, std::move(signature)).second)
        throw Error(1, "ambiguous parametric Law name");
}
} // namespace

std::unique_ptr<const LoweredUnit> lower_general(const frontend::TokenStream& stream, const frontend::Syntax& syntax,
                                                 diagnostics::Engine& engine,
                                                 std::vector<obligations::Obligation>& typed,
                                                 const obligations::Imports* imports) {
    source::SourceLocation location;
    std::string subject;
    const auto report = [&](const std::exception& error, diagnostics::Category category) {
        diagnostics::Diagnostic issue;
        issue.severity = diagnostics::Severity::Error;
        issue.category = category;
        issue.location = location;
        issue.message = "mathematical declaration '" + subject + "': " + error.what();
        engine.report(std::move(issue));
    };
    // GRAMMAR 3.1. Each malformed declaration is refused once, at its own
    // position, and the next one is still read. The unit stays refused, and
    // nothing is checked that could read a refused declaration.
    std::size_t refused = 0;
    // The declaration being checked, whose nodes a refusal may name.
    std::optional<source::ByteSpan> placed;
    const auto refuse = [&](const Error& error) {
        report(error, diagnostics::Category::CpplSyntax);
        ++refused;
    };
    try {
        auto helpers = auxiliaries(stream, location, subject, refuse);
        std::vector<Declared> declared;
        for (const auto& helper : helpers) {
            const auto path = frontend::namespace_path(syntax, helper.source.span.offset);
            declared.push_back({helper.node.text, path,
                                helper.node.form == Form::Inductive || helper.node.form == Form::Quotient ||
                                    helper.node.form == Form::Structure});
            if (helper.node.form == Form::Inductive)
                for (const auto& ctor : helper.node.parts)
                    declared.push_back({ctor.text, path});
        }
        // What the declaration at an offset sees. All of a namespace see the same.
        std::map<std::string, Visible> views;
        const auto around = [&](std::size_t offset) -> const Visible& {
            const auto path = frontend::namespace_path(syntax, offset);
            std::string spelled;
            for (const auto& step : path)
                spelled += step.name + "::";
            const auto known = views.find(spelled);
            return known != views.end() ? known->second
                                        : views.emplace(std::move(spelled), visible(declared, path)).first->second;
        };
        std::map<std::size_t, const frontend::ProofDeclaration*> bodies;
        for (const auto& proof : syntax.proofs)
            if (proof.inline_law)
                bodies.emplace(*proof.inline_law, &proof);
        Node unit{Form::List, "", 1};
        std::vector<Source> sources;
        auto helper = helpers.begin();
        auto append_before = [&](std::size_t offset) {
            while (helper != helpers.end() && helper->source.span.offset < offset) {
                sources.push_back(helper->source);
                unit.add(std::move(helper->node));
                ++helper;
            }
        };
        std::set<std::string> selected;
        std::multimap<std::string, TypedLaws::Untyped, std::less<>> ordinary;
        const auto concrete = [&](const frontend::LawDeclaration& decl, const frontend::ProofDeclaration* proof) {
            return std::pair{decl.name, TypedLaws::Untyped{decl.name_location, decl.range.span, proof, nullptr,
                                                           uncited(stream, decl)}};
        };
        // The place in the unit of each Law that is read as a mathematical one
        // here, or below because of what its proof names.
        std::map<std::size_t, std::size_t> places;
        BooleanCalls calls;
        for (std::size_t i = 0; i < syntax.laws.size(); ++i) {
            const auto& decl = syntax.laws[i];
            const auto span = decl.range.span;
            append_before(span.offset);
            const auto body = bodies.find(i);
            const auto* proof = body == bodies.end() ? nullptr : body->second;
            const bool uses_general =
                proof && proof->statements.size() == 1 && selected.contains(proof->statements.front().reference);
            location = decl.keyword_location;
            subject = decl.name;
            try {
                Node read{Form::List, "", 1};
                const auto& seen = around(span.offset);
                if (mathematical(stream, syntax, decl, seen.names, seen.types, calls, uses_general ? proof : nullptr)) {
                    read = read_law(stream, decl, proof != nullptr, location);
                    selected.insert(decl.name);
                } else if (!proof || claimed_evidence(syntax, decl, *proof, [&](std::size_t law) {
                                         return places.contains(law);
                                     }).empty()) {
                    ordinary.insert(concrete(decl, proof));
                    continue;
                }
                places.emplace(i, sources.size());
                sources.push_back({span, decl.name_location, proof, &decl});
                unit.add(std::move(read));
            } catch (const Error& error) {
                refuse(error);
            }
        }
        append_before(stream.text().size());
        if (refused != 0)
            return {};
        if (sources.empty())
            return {};
        TypedLaws checked(syntax, imports);
        checked.untyped = std::move(ordinary);
        std::set<std::size_t> indices;
        for (std::size_t i = 0; i < sources.size(); ++i) {
            auto& current = sources[i];
            placed = current.span;
            checked.horizon = current.span.offset;
            const auto& seen = around(current.span.offset);
            // SCHEMA-008. The proof of a Law that is a mathematical one because
            // of what it names: which Laws are claims is known here.
            if (unit[i].form == Form::List) {
                const auto named = claimed_evidence(syntax, *current.law, *current.proof, [&](std::size_t law) {
                    const auto place = places.find(law);
                    return place != places.end() && indices.contains(place->second);
                });
                if (named.empty()) {
                    checked.untyped.insert(concrete(*current.law, current.proof));
                    continue;
                }
                location = current.law->keyword_location;
                subject = current.law->name;
                if (const auto reason = uncited(stream, *current.law); !reason.empty())
                    throw misread(named, reason);
                BooleanCalls prefix;
                mathematical(stream, syntax, *current.law, seen.names, seen.types, prefix, current.proof);
                unit.parts[i] = read_law(stream, *current.law, true, location);
            }
            location = current.location;
            subject = unit[i].text;
            for (const auto& part : unit[i].parts)
                detail::check_scope(part, seen.hidden);
            checked.hidden = seen.hidden;
            if (current.proof)
                drop_own(current.proof->statements, checked.hidden);
            // SCHEMA-098. A Law that is no typed claim, for the body that cites it.
            const auto ordinarily = [&] {
                if (unit[i].form == Form::Schema)
                    checked.untyped.emplace(
                        unit[i].text, TypedLaws::Untyped{current.location, current.span, current.proof, &unit[i]});
            };
            // SCHEMA-100. A Law without a proof is one where an interface holds
            // the claim of its proof.
            const auto taken = [&] {
                if (unit[i].form != Form::Schema || current.proof)
                    return false;
                location = current.location;
                subject = unit[i].text;
                return checked.take(stream, unit[i], location, current.span, typed) && indices.insert(i).second;
            };
            if (checked.scalar_declaration(unit[i], current.proof)) {
                if (taken())
                    continue;
                location = current.location;
                subject = unit[i].text;
                checked.add_scalar(i, stream, unit[i], current.proof, location, current.span, typed);
                if (unit[i].form == Form::Schema)
                    indices.insert(i);
                ordinarily();
                continue;
            }
            if (typed_quotient_unit(checked, unit[i])) {
                location = current.location;
                subject = unit[i].text;
                add_typed_quotient_unit(checked, i, stream, unit[i], current.proof, location, current.span, typed);
                indices.insert(i);
                continue;
            }
            if (unit[i].form == Form::Structure)
                checked.structures.emplace(unit[i].text, &unit[i]);
            if (unit[i].form == Form::Inductive) {
                checked.inductives.emplace(unit[i].text, std::pair{i, &unit[i]});
                for (std::size_t j = 0; j < unit[i].parts.size(); ++j)
                    checked.constructors.emplace(unit[i][j].text, std::pair{&unit[i], j});
            }
            const auto uses_helper = [&](const auto& self, const Node& n) -> bool {
                if (n.form == Form::Type && n.text == "@Instance" && checked.structures.contains(n[0].text))
                    return std::ranges::any_of(n.parts.begin() + 1, n.parts.end(),
                                               [&](const Node& arg) { return self(self, arg); });
                if ((n.form == Form::Apply || n.form == Form::Name) && seen.names.contains(n.text) &&
                    !checked.definitions.contains(n.text) && !checked.inductives.contains(n.text) &&
                    !checked.constructors.contains(n.text))
                    return true;
                return std::ranges::any_of(n.parts, [&](const Node& child) { return self(self, child); });
            };
            if (unit[i].form == Form::Definition && !uses_helper(uses_helper, unit[i]))
                checked.remember_definition(i, unit[i]);
            if (checked.accepts(unit[i], current.proof) && !uses_helper(uses_helper, unit[i])) {
                location = current.location;
                subject = unit[i].text;
                checked.add(stream, unit[i], current.proof, location, current.span, typed);
                indices.insert(i);
            } else if (!taken())
                ordinarily();
        }
        placed.reset();
        // SCHEMA-040. A claim of a quotient or lift is a Law of the unit, so
        // no Law beside it takes its name, whichever way that Law is checked.
        for (const auto& decl : syntax.laws)
            if (const auto claim = checked.claimed.find(decl.name);
                claim != checked.claimed.end() && beside(syntax, decl, claim->second)) {
                location = decl.name_location;
                subject = decl.name;
                throw Error(1, "a quotient, definition or lift of the unit states a claim under this name "
                               "(SCHEMA-040)");
            }
        indices.insert(checked.used_definitions.begin(), checked.used_definitions.end());
        std::vector<std::string> fragments;
        try {
            detail::Elaborator{}.run(unit, &fragments, indices, !checked.untyped.empty());
        } catch (const Error&) {
            const auto index = fragments.empty() ? 0 : fragments.size() - 1;
            location = sources.at(index).location;
            subject = unit[index].text;
            placed = sources.at(index).span;
            throw;
        }
        std::string result;
        std::size_t cursor = 0;
        std::map<std::string, Signature> signatures;
        std::vector<Replacement> replaced;
        for (std::size_t i = 0; i < sources.size(); ++i) {
            if (unit[i].form == Form::List)
                continue;
            auto& current = sources[i];
            location = current.location;
            subject = unit[i].text;
            auto& fragment = fragments.at(i);
            if (unit[i].form == Form::Schema && !indices.contains(i))
                application(stream, current, unit[i], fragment, signatures);
            const auto span = current.span;
            if (span.offset < cursor || span.end() > stream.text().size())
                throw Error(1, "overlapping mathematical declarations");
            result.append(stream.text().substr(cursor, span.offset - cursor));
            // Preserve all physical line boundaries, even when a quotient
            // creates several obligations or a definition erases entirely.
            std::ranges::replace(fragment, '\n', ' ');
            result += fragment.empty() ? " " : fragment;
            result.append(static_cast<std::size_t>(std::ranges::count(stream.spelling(span), '\n')), '\n');
            replaced.push_back({span, fragment});
            cursor = span.end();
        }
        result.append(stream.text().substr(cursor));
        return std::make_unique<const LoweredUnit>(LoweredUnit{std::move(result), std::move(replaced)});
    } catch (const ProofFailure& error) {
        report(error, diagnostics::Category::KernelRejection);
        return {};
    } catch (const Error& error) {
        // A refusal of the checked declaration at one of its nodes stands at
        // that node's token.
        if (placed)
            place(stream, *placed, error, location);
        report(error, diagnostics::Category::CpplSyntax);
        return {};
    }
}
} // namespace cppl::driver::math
