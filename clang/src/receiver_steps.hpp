#pragma once

#include "call_objects.hpp"
#include "cppl/clang/ast.hpp"
#include "places.hpp"

#include <clang-c/Index.h>
#include <functional>
#include <optional>
#include <vector>

namespace cppl::clangbridge::detail {

struct BodyLowering;

bool returns_receiver(CXCursor definition);

struct ReceiverSteps {
    CallObject root;
    std::vector<CXCursor> calls;
    std::optional<unsigned> field;

    std::optional<Expr> run(BodyLowering& lowering, const Locals& locals,
                            const std::function<std::optional<Expr>(const Locals&)>& finish) const;
    std::optional<Expr> return_field(BodyLowering& lowering, const Locals& locals, CXCursor value,
                                     CXCursor statement) const;
};

std::optional<ReceiverSteps> receiver_steps(CXCursor expression, const BodyLowering& lowering, bool project = false);

} // namespace cppl::clangbridge::detail
