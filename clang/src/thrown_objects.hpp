#pragma once

#include "cppl/clang/bridge.hpp"

#include <clang-c/Index.h>
#include <optional>
#include <vector>

// Exception objects thrown without a model of their value (thrown_objects.cpp).
namespace cppl::clangbridge::detail {

// What initializing an exception object no verified claim states the value of
// may do besides making it: building the message of a standard exception
// allocates, so `std::bad_alloc` may be thrown in the object's place.
struct UnstatedObject {
    bool allocates = false;
};

// The object `operand` of a `throw` initializes, where that runs no code of the
// program's and no claim states its value: one of a standard exception class, of
// a class deriving from one, or of a class without data members, made from
// nothing or from one string literal. Nothing for any other operand.
[[nodiscard]] std::optional<UnstatedObject> unstated_object(CXCursor operand,
                                                            const std::vector<Selection::Refinement>* refinements);

// The expressions among `cursor`'s children: a functional cast also holds the
// reference to the type it names.
[[nodiscard]] std::vector<CXCursor> expressions_of(CXCursor cursor);

} // namespace cppl::clangbridge::detail
