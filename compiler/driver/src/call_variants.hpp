#pragma once

// Where OpenMP has the compiler call another function than the one a call names
// (SPEC.md DECLCOVER-021).
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/driver/options.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"

#include <optional>
#include <string>
#include <vector>

namespace cppl::driver::detail {

// What declares a variant of a function: the directive or the attribute as it is
// written, and the place of the declaration behind it.
struct CallVariant {
    std::string written;
    source::SourceLocation location;
};

// The first variant the preprocessed unit `stream` declares, where `clang`
// compiles a unit of `language` under `arguments` with OpenMP on, or cannot say;
// nothing where no call is replaced. The analysis does not show which calls are.
[[nodiscard]] std::optional<CallVariant> declared_variant(const std::string& clang,
                                                          const std::vector<std::string>& arguments, Language language,
                                                          const frontend::TokenStream& stream);

} // namespace cppl::driver::detail
