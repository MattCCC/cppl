// `old(e)` in a function postcondition, written for Clang (SPEC.md 11.4).
//
// Inside a postcondition the form `old(...)` is the entry value of its
// operand, and it takes precedence over any C++ entity spelled `old` (SPEC.md
// 3.1, WORD-001, WORD-007): a visible function so named does not make it a
// call of that function. Left to Clang it would be one, and would state the
// post-state value where the entry value is meant (TRUST.md 36.3). So the
// postcondition's probe writes each form as `$ol(...)`, the same number of
// bytes, so no column the projection records moves: a call of a function
// template the projector declares at the top of the analysis text, which
// Clang resolves for any operand and the bridge reads back as the entry value
// (clang/src/entry_values.cpp). Only a qualified name or a member, `::old` or
// `x.old`, names something else. Outside a postcondition `old` stays an
// ordinary name, and nothing here touches it.

#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "projector.hpp"

#include <cstddef>
#include <string>
#include <vector>

namespace cppl::frontend::detail::projector {

namespace {

// Whether the token at `index` is the word of an entry-value form: `old`
// followed by a parenthesis and not qualified or a member's name. After `->`
// the word may stand as an implication's conclusion, which is the formal form,
// so it is read as one.
bool entry_value_word(const std::vector<Token>& tokens, std::size_t index) {
    if (index + 1 >= tokens.size() || !tokens[index].is_identifier("old") || tokens[index + 1].text != "(") {
        return false;
    }
    return index == 0 || (tokens[index - 1].text != "::" && tokens[index - 1].text != ".");
}

} // namespace

std::size_t entry_value_forms(const TokenStream& stream, source::ByteSpan clause) {
    const std::vector<Token>& tokens = stream.tokens();
    std::size_t forms = 0;
    for (std::size_t index = 0; index < tokens.size(); ++index) {
        if (tokens[index].span.offset < clause.offset || tokens[index].span.end() > clause.end()) {
            continue;
        }
        if (entry_value_word(tokens, index)) {
            ++forms;
        }
    }
    return forms;
}

std::size_t snapshot_entry_values(std::string& probe) {
    const TokenStream analysis = lex(probe, {});
    const std::vector<Token>& tokens = analysis.tokens();
    std::size_t written = 0;
    for (std::size_t index = 0; index < tokens.size(); ++index) {
        if (!entry_value_word(tokens, index)) {
            continue;
        }
        probe.replace(tokens[index].span.offset, 3, "$ol");
        ++written;
    }
    return written;
}

std::string entry_value_prelude() {
    // One line, so the text that follows keeps its line. A reference to const
    // binds to any operand, an array and a bit-field included, and the result
    // is that operand's value: nothing here is ever called.
    return "template <class cppl_entry_t> const cppl_entry_t& $ol(const cppl_entry_t&) noexcept;";
}

} // namespace cppl::frontend::detail::projector
