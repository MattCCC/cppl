#pragma once

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"

#include <memory>
#include <string>
#include <vector>

namespace cppl::driver::math {
// One mathematical declaration of the written unit and the C++L fragment
// put in its place, with the fragment's line breaks already blanked.
struct Replacement {
    source::ByteSpan written;
    std::string fragment;
};
// The unit after math mode, and what it replaced, so an erasure observation
// can start from the text the user wrote.
struct LoweredUnit {
    std::string text;
    std::vector<Replacement> replacements;
};
[[nodiscard]] std::unique_ptr<const LoweredUnit> lower_general(const frontend::TokenStream& stream,
                                                               const frontend::Syntax& syntax,
                                                               diagnostics::Engine& engine,
                                                               std::vector<obligations::Obligation>& typed,
                                                               const obligations::Imports* imports);
} // namespace cppl::driver::math
