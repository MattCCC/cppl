#pragma once

#include "signature.hpp"

#include <clang-c/Index.h>
#include <optional>
#include <vector>

namespace cppl::clangbridge::detail {

struct Coroutine {
    CXCursor block;
    CXCursor result;
    std::vector<CXCursor> operands;
};

std::optional<Coroutine> immediate_coroutine(CXCursor function, CXCursor transformed, const Signature& signature);

} // namespace cppl::clangbridge::detail
