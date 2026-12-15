#pragma once

#include "cppl/clang/resource_program.hpp"
#include "cppl/source/location.hpp"

#include <expected>
#include <string>
#include <string_view>

namespace cppl::driver::detail {

// A compile-local resource judgment. The program was lowered from the exact
// erased runtime unit, using the standalone admission restrictions. This
// producer is not trusted as a proof checker: the resource and logical
// evidence are reconstructed and independently checked before this returns.
// This identity is not a native-object/link certificate and must not be used
// for imports or calls in other translation units.
[[nodiscard]] std::expected<void, std::string> certify_runtime_function(const clangbridge::ResourceProgram& lowered,
                                                                        std::string_view runtime_digest,
                                                                        std::string_view configuration,
                                                                        const source::SourceLocation& location);

} // namespace cppl::driver::detail
