#pragma once

#include <clang-c/Index.h>
#include <optional>

// What a type designates or holds, read through the spelling it is written with
// (written_types.cpp, where each is documented). A refinement is an alias to
// Clang, so only that spelling names one (SPEC.md REFINE-004).
namespace cppl::clangbridge::detail {

// A type, and the declaration or the expression that writes it: the null cursor
// where none that does is known.
struct WrittenType {
    CXCursor owner;
    CXType type;
};

std::optional<WrittenType> computed_from(CXCursor owner, CXType written);

std::optional<CXCursor> written_family(CXCursor owner, CXType written, CXCursor declaration,
                                       std::optional<CXCursor> occurrence);

bool spelled_canonically(CXType written);

CXType written_array_element(CXType written);
CXType written_pointee(CXType written);
CXType first_argument(CXType written);
WrittenType written_element_type(CXCursor owner, CXType written);

} // namespace cppl::clangbridge::detail
