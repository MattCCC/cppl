#pragma once

// What an Objective-C++ unit writes that C++ has no syntax for, as far as
// recognition needs to know it (RFC 0032 CLI-007): Objective-C's own uses of
// `@`, and where its containers leave a declaration free to begin. Nothing here
// reads what an Objective-C construct means; Clang does. Every answer is false
// for a C++ unit, whose `@` is a C++L token alone, so C++ recognition is
// exactly what it was.
//
// This header is a private implementation detail of cppl_frontend.

#include "cppl/frontend/token.hpp"

#include <cstddef>
#include <vector>

namespace cppl::frontend::detail {

// Whether `at` and `name`, adjacent, are Objective-C's own syntax in a unit of
// `dialect`: an Objective-C keyword Clang reads after `@` (`@interface`,
// `@end`, `@selector`, ...), or one of the literals `@true`, `@false`,
// `@__objc_yes` and `@__objc_no`. Never a C++L domain.
[[nodiscard]] bool objective_c_word(Dialect dialect, const Token& at, const Token& name);

// Whether, in a unit of `dialect`, the tokens before `index` end an
// Objective-C construct after which a declaration may begin: `@end`, or the
// head of an `@interface`, `@implementation` or `@protocol` (its name, and
// any category, superclass, type parameters and protocols after it).
[[nodiscard]] bool after_objective_c_container(Dialect dialect, const std::vector<Token>& tokens, std::size_t index);

} // namespace cppl::frontend::detail
