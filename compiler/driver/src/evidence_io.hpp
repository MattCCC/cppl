#pragma once

#include "cppl/clang/bridge.hpp"
#include "cppl/driver/record.hpp" // IWYU pragma: export
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"

#include <string>

namespace cppl::driver::detail {

struct PipelineRequest;
struct PipelineOutcome;

// The written unit, what math mode replaced in it, and the syntax of the
// program that replacement produced.
[[nodiscard]] std::string capture_erasure_source(const PipelineRequest& request, const PipelineOutcome& outcome,
                                                 const frontend::TokenStream& stream, const frontend::Syntax& syntax);
[[nodiscard]] bool capture_erased_ast(clangbridge::ParseRequest parse, const frontend::Projection& projection,
                                      const frontend::Syntax& syntax, PipelineOutcome& outcome);
[[nodiscard]] bool record_erasure(const PipelineRequest& request, const PipelineOutcome& outcome);

} // namespace cppl::driver::detail
