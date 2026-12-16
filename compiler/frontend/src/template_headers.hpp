#pragma once

// Reading the template header a declaration stands under, `template <...>` and
// the requires-clause after it, as tokens. What the parameters mean is Clang's
// to say; what is read here is where the header begins and ends, and the text a
// generated declaration under the same header is written with
// (template_headers.cpp).

#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"

#include <cstddef>
#include <optional>
#include <string>
#include <vector>

namespace cppl::frontend::detail::templates {

// The index past the bracket closing the `(`, `[` or `{` at `open`, or nothing
// where the brackets are not balanced.
std::optional<std::size_t> bracket_end(const std::vector<Token>& tokens, std::size_t open);

// The index of the bracket the `)`, `]` or `}` at `close` closes, at most
// `limit` tokens before it, or nothing.
std::optional<std::size_t> bracket_start(const std::vector<Token>& tokens, std::size_t close, std::size_t limit);

// The index past the `>` closing the template parameter or argument list whose
// `<` is at `open`, or nothing where it is not one. A `>>` may close two lists.
std::optional<std::size_t> list_end(const std::vector<Token>& tokens, std::size_t open);

// The index past the requires-clause whose `requires` is at `index` (C++
// [temp.pre]): primary expressions joined by `&&` and `||`, each parenthesized,
// a requires-expression or a qualified name with its template arguments.
// Nothing where the tokens are not one.
std::optional<std::size_t> constraint_end(const std::vector<Token>& tokens, std::size_t index);

// The index past the template header whose `template` is at `index`, its
// requires-clause included, or nothing where the tokens are not one.
std::optional<std::size_t> header_end(const std::vector<Token>& tokens, std::size_t index);

// A template header as a generated declaration under it is written.
struct Header {
    // The header as written, and the header without its default template
    // arguments, each on one line. A default may be written once among the
    // declarations of a template (C++ [temp.param]), so where a generated one
    // precedes the definition, the definition leaves them out.
    std::string declared;
    std::string defined;
    // The parameters as an argument list, `N, T, Ts...`: what names a template
    // declared under this header at the arguments an instantiation of another
    // one under it was given. A parameter the header does not name ends the
    // list where it and every parameter after it may be left out, as one with a
    // default and a pack may. Nothing where an unnamed parameter cannot be.
    std::optional<std::string> arguments;
};
Header read_header(const TokenStream& stream, const source::ByteSpan& header);

} // namespace cppl::frontend::detail::templates
