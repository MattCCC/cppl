#pragma once

#include <clang-c/Index.h>
#include <optional>
#include <vector>

// What an object of a type is made of, read through Clang's type rather than
// its cursor, since a specialization of a class template shows no member cursor
// of its own (object_parts.cpp).
namespace cppl::clangbridge::detail {

// The class type an object of `type` is, through any array.
std::optional<CXType> record_type(CXType type);

// The definition of the class an object of `type` is, through any array.
std::optional<CXCursor> class_of(CXType type);

// The members and bases of class type `record`, as Clang instantiated them.
std::vector<CXCursor> parts_of(CXType record);

// The constructors and the destructor class type `record` has, those C++
// declares for it and those it inherits included, as Clang instantiated them.
std::vector<CXCursor> special_members(CXType record);

// The default member initializers initializing an object of `type` may run,
// its members' and its bases' included, where Clang supplies them.
void member_initializers(CXType type, std::vector<CXCursor>& found, unsigned depth);

} // namespace cppl::clangbridge::detail
