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
#include <string_view>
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

// The index of the `<` opening the list the `>` or `>>` at `close` closes, the
// outer one of the two a `>>` closes, at most `limit` tokens before it, or
// nothing where it closes none.
std::optional<std::size_t> list_start(const std::vector<Token>& tokens, std::size_t close, std::size_t limit);

// The index past the template argument list whose `<` is at `open` in an
// expression that ends at `end`, or nothing where the `<` compares. C++ decides
// which by what the name before it denotes, which is Clang's to say. Read as
// tokens, `f<a, b>(c)` is also the end of one expression, `f < a`, and the
// beginning of the next, `b > (c)`; `comparisons` is whether two that compare
// may stand there, and only what cannot be read so is then a list.
std::optional<std::size_t> arguments_end(const std::vector<Token>& tokens, std::size_t open, std::size_t end,
                                         bool comparisons);

// The index past the requires-clause whose `requires` is at `index` (C++
// [temp.pre]): primary expressions joined by `&&` and `||`, each parenthesized,
// a requires-expression or a qualified name with its template arguments.
// Nothing where the tokens are not one.
std::optional<std::size_t> constraint_end(const std::vector<Token>& tokens, std::size_t index);

// The index past the template header whose `template` is at `index`, its
// requires-clause included, or nothing where the tokens are not one.
std::optional<std::size_t> header_end(const std::vector<Token>& tokens, std::size_t index);

// One parameter of a template header, or an index of a refinement type, whose
// family lowers to a template with such a header: its tokens, and the `=` before
// its default argument, or its end where it has none.
struct Parameter {
    std::size_t begin = 0;
    std::size_t end = 0;
    std::size_t value = 0;

    [[nodiscard]] bool defaulted() const {
        return value != end;
    }
};

// The parameters the tokens from `from` to `to` declare, one between two commas
// of the list. A comma in brackets or in a type's own arguments parts none.
std::vector<Parameter> parameters_between(const std::vector<Token>& tokens, std::size_t from, std::size_t to);

// The name `parameter` declares, or nothing where it declares none, as
// `unsigned`, `std::size_t` and `Count` do: what they spell is a type.
std::optional<std::string_view> parameter_name(const std::vector<Token>& tokens, const Parameter& parameter);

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
    // Where the parameter list closes: what is added to it goes before this.
    std::size_t list_close = 0;
};

// A type parameter a declaration states without writing it in its header, as
// an `auto` parameter does: its name, its type-constraint where it has one, and
// whether it is a pack.
struct AddedParameter {
    std::string name;
    std::string constraint;
    bool pack = false;
};

// `added` as a template parameter list writes it: `typename T, C U, D... Ts`.
std::string parameter_list(const std::vector<AddedParameter>& added);

// The constraint the type-constraint written at `constraint` declares on the
// type parameter `name`, `C<T, int>` for `C<int> T`, and for a pack the fold of
// it over the pack (C++ [temp.param]).
std::string declared_constraint(const TokenStream& stream, const source::ByteSpan& constraint, const std::string& name,
                                bool pack);

// The header written at `header`, with `added` after the parameters it states;
// where `header` is empty, one that states only those.
Header read_header(const TokenStream& stream, const source::ByteSpan& header,
                   const std::vector<AddedParameter>& added = {});

} // namespace cppl::frontend::detail::templates
