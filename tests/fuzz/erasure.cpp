// SPEC: CXX-001, ERASE-002, ERASE-011, ERASE-012, ERASE-016, ERASE-017,
// ERASE-018, RUNTIMECHECK-021. Generate a source and its hand-erased twin
// together. No span, token or canonical spelling comes from the projector.
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/erasure/erase.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/testing/fuzz.hpp"

#include <cstddef>
#include <cstdint>
#include <span>
#include <string>
#include <string_view>

namespace {

using cppl::testing::fuzz::require;

struct Program {
    std::string source;
    std::string expected;
    std::size_t lowerings = 0;

    void keep(std::string_view text) {
        source += text;
        expected += text;
    }

    void omit(std::string_view text) {
        source += text;
        for (const char c : text)
            expected += c == '\n' ? '\n' : ' ';
    }

    void replace_line(std::string_view written, std::string_view lowered) {
        ++lowerings;
        source += written;
        expected += lowered;
        if (written.size() > lowered.size())
            expected.append(written.size() - lowered.size(), ' ');
    }
};

// The first byte selects independent constructs. The other three select a
// literal, line number and predicate bound. An empty input still makes a unit.
Program generate(std::span<const std::uint8_t> bytes) {
    const auto choice = [bytes](std::size_t index) -> unsigned {
        return index < bytes.size() ? bytes[index] : 0U;
    };
    const unsigned flags = choice(0);
    const auto value = std::to_string(choice(1)) + "u";
    const auto limit = std::to_string(choice(3) + 1U) + "u";
    const std::string newline = (flags & 1U) ? "\r\n" : "\n";
    Program unit;
    unit.keep("namespace sample {" + newline);
    unit.keep("int law = 0; const char* text = R\"tag(proof p() { refl; })tag\";" + newline);
    if (flags & 2U) {
        unit.omit("law same(unsigned x)" + newline);
        unit.keep("# " + std::to_string(choice(2) + 1U) + " \"sample.hpp\"\n");
        unit.omit("  proves (x == x);");
        unit.keep(newline);
    }
    if (flags & 4U) {
        unit.omit("proof identity(unsigned x) proves (x == x) {" + newline + "  refl;" + newline + "}");
        unit.keep(" unsigned after_proof = " + value + ";" + newline);
    }
    if (flags & 8U) {
        unit.replace_line("type Small = unsigned where (self < " + limit + ");", "using Small = unsigned;");
        unit.keep(" unsigned after_alias = " + value + ";" + newline);
    }
    if (flags & 16U) {
        unit.replace_line(
            "type Bounded = unsigned where (self < " + limit + ");",
            "using Bounded = unsigned; [[maybe_unused]] static inline bool __cppl_v_Bounded(unsigned self)"
            " { return static_cast<bool>(self < " +
                limit + "); }");
        unit.keep(newline);
        unit.omit("verified");
        unit.keep(" bool accepts(unsigned n) ");
        unit.omit("ensures (result == (n < " + limit + "))");
        unit.keep(" { return ");
        unit.replace_line("validate<Bounded>", "__cppl_v_Bounded");
        unit.keep("(n); }" + newline);
    }
    if (flags & 64U)
        unit.keep("enum class Flag { a, b };" + newline);
    unit.keep("static ");
    unit.omit("verified");
    unit.keep((flags & 64U) ? " unsigned id(unsigned x, Flag flag) " : " unsigned id(unsigned x) ");
    unit.omit("ensures (result == x)");
    unit.keep(" {" + newline);
    if (flags & 32U) {
        unit.omit("ghost unsigned saved = x;");
        unit.keep(" /* ghost stays in comments */" + newline);
    }
    if (flags & 64U) {
        unit.keep("if (x == " + value + ") ");
        unit.omit("cases flag { Flag::a => {} Flag::b => {} unnamed(other) => {} ");
        unit.replace_line("}", ";");
        unit.keep(newline);
    }
    if (flags & 128U) {
        unit.keep("unsigned i = 0u; while (i < x) ");
        unit.omit("invariant (i <= x) decreases (x - i)");
        unit.keep(" { ++i; } return i;" + newline);
    } else {
        unit.keep("return x;" + newline);
    }
    unit.keep("}" + newline + "}" + newline);
    return unit;
}

} // namespace

extern "C" int LLVMFuzzerTestOneInput(const std::uint8_t* data, std::size_t size) {
    const auto unit = generate({data, size});
    cppl::diagnostics::Engine engine;
    const auto stream = cppl::frontend::lex(unit.source, "sample.cpp");
    const auto syntax = cppl::frontend::recognize(stream, engine);
    if (engine.has_errors())
        cppl::testing::fuzz::require_none(cppl::diagnostics::render(engine.diagnostics().front()));
    const auto projection = cppl::frontend::project(stream, syntax, {});
    if (!projection.diagnostics.empty())
        cppl::testing::fuzz::require_none(cppl::diagnostics::render(projection.diagnostics.front()));
    const auto erased = cppl::erasure::erase(stream, syntax, projection, engine);
    require(!engine.has_errors() && erased.report.preserved(), "all erasure guarantees must hold");
    require(erased.report.lowered_spans == unit.lowerings, "every generated lowering is accounted for");
    require(erased.runtime == unit.expected, "the entire program equals its independently erased twin");
    return 0;
}
