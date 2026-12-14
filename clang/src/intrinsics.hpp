#pragma once

#include "cppl/source/projection.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <string>

// The resource specification intrinsics of the memory safety profile as the
// bridge reads them (SPEC.md 32.8; intrinsics.cpp, where each is documented).
namespace cppl::clangbridge::detail {

bool is_intrinsic(source::ProjectionKind kind);

std::string intrinsic_name(source::ProjectionKind kind);

// Why a clause stating intrinsic `kind`, projected as `cursor`, is refused:
// by the rule its lookup or its operands break, or else because no contract
// stating one is checked yet.
std::string intrinsic_refusal(CXCursor cursor, source::ProjectionKind kind, const Signature& signature);

} // namespace cppl::clangbridge::detail
