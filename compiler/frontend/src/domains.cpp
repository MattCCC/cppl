// The proof-only mathematical integers `@Z` and `@N` in the analysis text
// (SPEC.md 19.1, WORD-004).
//
// `@Z` and `@N` are C++L tokens, not C++, so Clang cannot resolve them as
// written. Each is written into the analysis text as `$Z` or `$N`, the same
// number of bytes, so no offset and no column the projection records moves:
// a scoped enumeration the projector declares there, with the operators a
// domain has and nothing else. A scoped enumeration converts implicitly to
// nothing and nothing converts implicitly to it, which is the domain's rule
// (SPEC.md 19.1); the bridge reads each operator back as the exact operation it
// names (clang/src/domains.cpp). The runtime text keeps none of it: a domain is
// legal only where the program run has no text, and is refused anywhere else
// (SPEC.md CXXTYPE-004, CXXTYPE-013).

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "objective_c.hpp"
#include "projector.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <iterator>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend {

bool domain_name(std::string_view name) {
    constexpr auto kDomains = std::to_array<std::string_view>({"Z", "N", "Seq", "Set", "Map"});
    return std::ranges::contains(kDomains, name);
}

bool writes_mathematics(const TokenStream& stream) {
    const auto& tokens = stream.tokens();
    return std::ranges::adjacent_find(tokens, [](const Token& at, const Token& word) {
               return at.is_punctuator("@") && at.span.end() == word.span.offset && word.is(TokenKind::Identifier) &&
                      mathematical_declaration(word.text);
           }) != tokens.end();
}

} // namespace cppl::frontend

namespace cppl::frontend::detail::projector {

namespace {

bool adjacent(const Token& first, const Token& second) {
    return first.span.end() == second.span.offset;
}

// The domain `@` and the identifier after it write, when they write one.
bool is_domain(const Token& at, const Token& name) {
    return at.is_punctuator("@") && adjacent(at, name) && name.is(TokenKind::Identifier) && domain_name(name.text);
}

void refuse(std::vector<diagnostics::Diagnostic>& diagnostics, diagnostics::Category category,
            source::SourceLocation location, std::string message, std::string note = {}) {
    diagnostics::Diagnostic diagnostic;
    diagnostic.severity = diagnostics::Severity::Error;
    diagnostic.category = category;
    diagnostic.location = std::move(location);
    diagnostic.message = std::move(message);
    if (!note.empty()) {
        diagnostic.notes.push_back(diagnostics::Note{std::move(note), diagnostic.location});
    }
    diagnostics.push_back(std::move(diagnostic));
}

} // namespace

bool written_domains(const TokenStream& stream, std::vector<diagnostics::Diagnostic>& diagnostics) {
    const std::vector<Token>& tokens = stream.tokens();
    bool written = false;
    for (std::size_t index = 0; index + 1 < tokens.size(); ++index) {
        const Token& first = tokens[index];
        const Token& name = tokens[index + 1];
        if (!adjacent(first, name) || !name.is(TokenKind::Identifier)) {
            continue;
        }
        // The analysis-only domain names cannot be supplied by the program.
        if (first.is_punctuator("$") && (domain_name(name.text) || name.text == "math")) {
            refuse(diagnostics, diagnostics::Category::CpplSyntax, stream.location_of(first),
                   "'$" + std::string(name.text) + "' is how C++L writes @" + std::string(name.text) +
                       " for Clang, so a program cannot name it",
                   "rename it");
            continue;
        }
        // So is `$ol` what it names a postcondition's `old(...)`
        // (entry_values.cpp).
        if (first.is_punctuator("$") && name.text == "ol") {
            refuse(diagnostics, diagnostics::Category::CpplSyntax, stream.location_of(first),
                   "'$ol' is how C++L writes a postcondition's old(...) for Clang, so a program cannot name it",
                   "rename it");
            continue;
        }
        // Objective-C's own `@` in an Objective-C++ unit (RFC 0032 CLI-007).
        if (!first.is_punctuator("@") || detail::objective_c_word(stream.dialect(), first, name)) {
            continue;
        }
        if (is_domain(first, name)) {
            written = true;
        } else if (mathematical_binder(name.text)) {
            refuse(diagnostics, diagnostics::Category::CpplSyntax, stream.location_of(first),
                   "'@" + std::string(name.text) + "' stands only in a mathematical declaration",
                   "a mathematical type is written in the parameters, binders and types of a mathematical Law or "
                   "declaration at namespace scope (GRAMMAR.md 3.1)");
        } else if (mathematical_declaration(name.text)) {
            refuse(diagnostics, diagnostics::Category::CpplSyntax, stream.location_of(first),
                   "'@" + std::string(name.text) + "' begins a mathematical declaration only at namespace scope",
                   "write the declaration on its own, in no brackets but the braces of a namespace or of a linkage "
                   "specification (GRAMMAR.md 3.1)");
        } else if (name.text == "instantiate") {
            refuse(diagnostics, diagnostics::Category::CpplSyntax, stream.location_of(first),
                   "a C++L unit has no '@instantiate': a mathematical Law is proven generally",
                   "use the Law in a proof with 'exact' at the arguments it needs (GRAMMAR.md 3.1, 5.2)");
        } else {
            refuse(diagnostics, diagnostics::Category::CpplSyntax, stream.location_of(first),
                   "'@" + std::string(name.text) +
                       "' is not a C++L mathematical domain: the domains are @N, @Z, @Seq, @Set and @Map (SPEC.md "
                       "CXXTYPE-005)",
                   "write the complete mathematical domain name immediately after '@'");
        }
    }
    return written;
}

std::string domain_prelude() {
    // Every declaration on one line, so the text that follows keeps its line.
    std::string prelude = "namespace $math { enum class $Z : long long {}; enum class $N : long long {};";
    for (const std::string_view domain : {"$Z", "$N"}) {
        const std::string type(domain);
        const auto declare = [&](std::string_view result, std::string_view op) {
            const std::string head = std::string(result) + " operator" + std::string(op) + "(";
            prelude.append(" ").append(head).append(type).append(", ").append(type).append(");");
            prelude.append(" ").append(head).append(type).append(", long long);");
            prelude.append(" ").append(head).append("long long, ").append(type).append(");");
        };
        for (const std::string_view op : {"+", "-", "*", "/", "%"}) {
            declare(type, op);
        }
        for (const std::string_view op : {"<", "<=", ">", ">=", "==", "!="}) {
            declare("bool", op);
        }
    }
    prelude += " $Z operator-($Z);";
    // These are analysis-only type and overload-resolution witnesses. No body,
    // runtime storage, construction, or collection library is introduced.
    // The bridge reads the resolved declaration and emits a logical operation.
    // The members name the same observations as the free functions below.
    prelude += " template<class T> struct $Seq { $N size() const; T operator[]($N) const;"
               " T operator[](long long) const; T at($N) const; T at(long long) const; };"
               " template<class T, class F, class... A> T $indexed(T*, F, A...);"
               " template<class K> struct $Set { bool contains(const K&) const; bool contains(long long) const; };"
               " template<class K, class V> struct $Map { bool contains(const K&) const;"
               " bool contains(long long) const; V operator[](const K&) const; V operator[](long long) const;"
               " V at(const K&) const; V at(long long) const; };"
               " template<class T> $N size(const $Seq<T>&);"
               " template<class T> T at(const $Seq<T>&, $N);"
               " template<class T> T at(const $Seq<T>&, long long);"
               " template<class K> bool contains(const $Set<K>&, const K&);"
               " template<class K, class V> bool contains(const $Map<K,V>&, const K&);"
               " template<class K, class V> V at(const $Map<K,V>&, const K&);"
               " bool contains(const $Set<$N>&, long long);"
               " bool contains(const $Set<$Z>&, long long);"
               " template<class V> bool contains(const $Map<$N,V>&, long long);"
               " template<class V> bool contains(const $Map<$Z,V>&, long long);"
               " template<class V> V at(const $Map<$N,V>&, long long);"
               " template<class V> V at(const $Map<$Z,V>&, long long); }"
               " using $math::$Z; using $math::$N; using $math::$Seq; using $math::$Set; using $math::$Map;";
    return prelude;
}

void substitute_domains(const TokenStream& stream, Projection& projection) {
    const TokenStream analysis = lex(projection.analysis, {});
    const std::vector<Token>& tokens = analysis.tokens();
    for (std::size_t index = 0; index + 1 < tokens.size(); ++index) {
        if (!is_domain(tokens[index], tokens[index + 1])) {
            continue;
        }
        const std::size_t offset = tokens[index].span.offset;
        const auto proof_only = std::ranges::upper_bound(projection.proof_only, offset, {}, &source::ByteSpan::offset);
        if (proof_only != projection.proof_only.begin() && std::prev(proof_only)->end() > offset) {
            projection.analysis[offset] = '$';
            continue;
        }
        // Text the program run has: a segment copied from the scanned text.
        source::SourceLocation location;
        for (const Projection::Segment& segment : projection.segments) {
            if (offset >= segment.analysis && offset < segment.analysis + segment.length) {
                const std::size_t original = segment.original + (offset - segment.analysis);
                const auto written = std::ranges::lower_bound(stream.tokens(), original, {},
                                                              [](const Token& token) { return token.span.offset; });
                if (written != stream.tokens().end()) {
                    location = stream.location_of(*written);
                }
            }
        }
        refuse(projection.diagnostics, diagnostics::Category::UnsupportedSemantics, location,
               "@" + std::string(tokens[index + 1].text) +
                   " is a mathematical domain, which has no runtime representation: it is written only where a "
                   "specification is, such as a Law or proof parameter, a quantifier binder or a contract "
                   "(SPEC.md CXXTYPE-004)");
    }
}

} // namespace cppl::frontend::detail::projector

namespace cppl::frontend {

bool writes_domain_tokens(const TokenStream& stream) {
    const std::vector<Token>& tokens = stream.tokens();
    for (std::size_t index = 0; index + 1 < tokens.size(); ++index) {
        if (tokens[index].is_punctuator("@") && tokens[index + 1].is(TokenKind::Identifier) &&
            detail::projector::adjacent(tokens[index], tokens[index + 1]) &&
            !detail::objective_c_word(stream.dialect(), tokens[index], tokens[index + 1])) {
            return true;
        }
    }
    return false;
}

} // namespace cppl::frontend
