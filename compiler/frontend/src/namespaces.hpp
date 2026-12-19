#pragma once

#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"

#include <cstddef>
#include <optional>
#include <string_view>
#include <vector>

// The namespaces of a unit as its tokens open them, and which refinement family
// an application names by where both stand.
namespace cppl::frontend::detail {

std::optional<std::vector<NamespaceStep>> namespace_opened(const std::vector<Token>& tokens, std::size_t brace);

// The path of the innermost namespace holding `offset`, empty at global scope.
std::vector<NamespaceStep> namespace_path(const Syntax& syntax, std::size_t offset);

// The indexed family `qualifier::name` written at `offset` names, by C++'s own
// order of scopes: the nearest enclosing namespace the qualified name is found
// from, an unnamed or inline namespace's members being found in the namespace
// around it. A family reached otherwise, through a using-declaration or an
// alias say, is selected only where one family of the unit has the name. The
// selection is a candidate: Clang resolves the application, and the bridge
// refuses one that resolves to anything else (SPEC.md DEP-006).
std::optional<std::size_t> indexed_family(const Syntax& syntax, const std::vector<std::string_view>& qualifier,
                                          bool global, std::string_view name, std::size_t offset);

// Candidate for validate<R>. Clang must confirm both the alias and the
// emitted validator at the use, including local shadowing and using directives.
std::optional<std::size_t> validation_candidate(const Syntax& syntax, std::string_view name, std::size_t offset);

} // namespace cppl::frontend::detail
