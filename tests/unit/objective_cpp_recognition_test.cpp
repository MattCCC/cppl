// Recognition in an Objective-C++ unit (RFC 0032 CLI-004, CLI-006, CLI-007).
//
// Objective-C writes `@` before its own keywords and literals, which C++ has no
// syntax for and C++L reads as a mathematical domain. In an Objective-C++ unit
// those are Objective-C's and never C++L; a domain keeps its meaning there, and
// a C++ unit reads every `@` exactly as before. Objective-C's containers end
// where a declaration may begin, so a verified function after `@end` is
// recognized as one after `;` is.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <string>
#include <string_view>

using cppl::frontend::Dialect;

namespace {

struct Recognized {
    cppl::diagnostics::Engine engine;
    cppl::frontend::Syntax syntax;
    cppl::frontend::Projection projection;
    bool writes_domains = false;
};

void recognize(const std::string& text, Dialect dialect, Recognized& out) {
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(text, "unit.mm", dialect);
    out.syntax = cppl::frontend::recognize(stream, out.engine);
    out.projection = cppl::frontend::project(stream, out.syntax, cppl::frontend::ProjectionOptions{});
    out.writes_domains = cppl::frontend::writes_domain_tokens(stream);
}

bool refuses(const Recognized& recognized, std::string_view message) {
    for (const auto& diagnostic : recognized.projection.diagnostics) {
        if (diagnostic.message.find(message) != std::string::npos) {
            return true;
        }
    }
    return false;
}

constexpr std::string_view kContainers = "@class Counter;\n"
                                         "@protocol Counting\n"
                                         "- (int)proof;\n"
                                         "@end\n"
                                         "@interface Counter : Root <Counting> {\n"
                                         "    int unsafe;\n"
                                         "}\n"
                                         "@property int verified;\n"
                                         "- (int)law:(int)value proof:(int)other;\n"
                                         "@end\n";

} // namespace

// RFC 0032: CLI-004, CLI-007
// Every Objective-C keyword written after `@` is Objective-C's in an
// Objective-C++ unit: nothing is refused as a domain, and the unit writes no
// domain token.
CPPL_TEST(objective_c_keywords_after_at_are_not_domains_in_objective_cpp) {
    Recognized recognized;
    recognize(std::string(kContainers) +
                  "@implementation Counter\n"
                  "@synthesize verified = _verified;\n"
                  "- (int)law:(int)value proof:(int)other {\n"
                  "    @try { @throw nil; } @catch (id e) { } @finally { }\n"
                  "    @synchronized(self) { }\n"
                  "    @autoreleasepool { }\n"
                  "    id flags[] = {@true, @false, @__objc_yes, @__objc_no};\n"
                  "    return @encode(int)[0] + (@selector(proof) != 0) + (@protocol(Counting) != 0);\n"
                  "}\n"
                  "@end\n",
              Dialect::ObjectiveCpp, recognized);
    CPPL_CHECK(!recognized.engine.has_errors());
    CPPL_CHECK(recognized.projection.diagnostics.empty());
    CPPL_CHECK(!recognized.writes_domains);
    CPPL_CHECK(recognized.syntax.empty());
}

// RFC 0032: CLI-004, CLI-007
// A domain is a domain in Objective-C++ too, and a word that is neither a
// domain nor Objective-C's is refused there as in C++.
CPPL_TEST(a_domain_keeps_its_meaning_in_objective_cpp) {
    Recognized domain;
    recognize("verified int f(int x) expects (x >= 0) ensures (@Z(result) == @Z(x)) { return x; }\n",
              Dialect::ObjectiveCpp, domain);
    CPPL_CHECK(domain.writes_domains);
    CPPL_CHECK_EQ(domain.syntax.verified_functions.size(), std::size_t{1});
    Recognized unknown;
    recognize("int x = @Counter;\n", Dialect::ObjectiveCpp, unknown);
    CPPL_CHECK(unknown.writes_domains);
    CPPL_CHECK(refuses(unknown, "'@Counter' is not a C++L mathematical domain"));
}

// RFC 0032: CLI-004, CLI-007
// A C++ unit reads `@` exactly as before: `@end` there is no Objective-C, and
// is refused as a word that is not a domain.
CPPL_TEST(a_cpp_unit_reads_every_at_as_before) {
    Recognized recognized;
    recognize(std::string(kContainers), Dialect::Cpp, recognized);
    CPPL_CHECK(recognized.writes_domains);
    CPPL_CHECK(refuses(recognized, "'@end' is not a C++L mathematical domain"));
    CPPL_CHECK(refuses(recognized, "'@interface' is not a C++L mathematical domain"));
    Recognized domain;
    recognize("verified int f(int x) expects (x >= 0) ensures (@Z(result) == @Z(x)) { return x; }\n", Dialect::Cpp,
              domain);
    CPPL_CHECK(domain.writes_domains);
    CPPL_CHECK_EQ(domain.syntax.verified_functions.size(), std::size_t{1});
    CPPL_CHECK(domain.projection.diagnostics.empty());
}

// RFC 0032: CLI-004, CLI-007
// A declaration may begin after `@end` and after the head of an
// `@implementation`, so a verified function there is recognized; selectors
// and members named like C++L words stay ordinary.
CPPL_TEST(a_verified_function_after_an_objective_c_container_is_recognized) {
    Recognized recognized;
    recognize(std::string(kContainers) + "verified int after_end(int x) ensures (result == x) { return x; }\n"
                                         "@implementation Counter\n"
                                         "verified int after_head(int x) ensures (result == x) { return x; }\n"
                                         "- (int)law:(int)value proof:(int)other { return [self proof] + unsafe; }\n"
                                         "@end\n"
                                         "@implementation Counter (Extra)\n"
                                         "verified int after_category(int x) ensures (result == x) { return x; }\n"
                                         "@end\n",
              Dialect::ObjectiveCpp, recognized);
    CPPL_CHECK(!recognized.engine.has_errors());
    CPPL_CHECK(recognized.projection.diagnostics.empty());
    CPPL_CHECK_EQ(recognized.syntax.verified_functions.size(), std::size_t{3});
    CPPL_CHECK(recognized.syntax.unsafe_blocks.empty());
    CPPL_CHECK(recognized.syntax.proofs.empty());
    CPPL_CHECK(recognized.syntax.laws.empty());
}

// RFC 0032: CLI-004, CLI-007
// In a C++ unit nothing after `@end` begins a declaration: the text is no
// C++, and its recognition is exactly what it was.
CPPL_TEST(a_cpp_unit_does_not_end_a_declaration_at_objective_c_syntax) {
    Recognized recognized;
    recognize("@end\nverified int f(int x) ensures (result == x) { return x; }\n", Dialect::Cpp, recognized);
    CPPL_CHECK(recognized.syntax.verified_functions.empty());
}
