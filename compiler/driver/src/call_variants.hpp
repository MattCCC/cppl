#pragma once

// Where the program calls other functions than its text says: OpenMP has the
// compiler call another one than a call names (SPEC.md DECLCOVER-021), or an
// option has it call one where no call stands (UNSAFE-005).
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "pipeline.hpp"
#include "target.hpp"

#include <optional>
#include <string>

namespace cppl::driver::detail {

// Why no call of a unit is verified, and where the unit says so, if it does.
struct UnseenCalls {
    std::string reason;
    source::SourceLocation location;
};

// Why the program of the preprocessed unit `stream`, compiled as `request` says
// for `target`, may call functions the analysis does not show, or nothing where
// it does not: a variant is declared and Clang has OpenMP on, or cannot say, or
// an option has Clang insert calls. A memory-safety profile refuses such an
// option itself.
[[nodiscard]] std::optional<UnseenCalls> unseen_calls(const PipelineRequest& request, const CompileTarget& target,
                                                      const frontend::TokenStream& stream);

} // namespace cppl::driver::detail
