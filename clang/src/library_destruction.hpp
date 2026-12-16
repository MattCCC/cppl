#pragma once

#include <clang-c/Index.h>
#include <functional>
#include <optional>

// What destroying an object of a standard library class runs of the program's
// (library_destruction.cpp, TRUST.md TCB-LIB-002).
namespace cppl::clangbridge::detail {

// Whether destroying an object of `type` may run code the program provides,
// where `type` is a library class whose destruction is known to run only that
// of the types it names; `runs` answers for each of those. Nothing for any
// other class: what its destructor runs is not known here.
[[nodiscard]] std::optional<bool> library_destruction(CXType type, const std::function<bool(CXType)>& runs);

// Whether `type` is a standard exception class the library defines, whose
// objects hold nothing of the program's.
[[nodiscard]] bool library_exception(CXType type);

} // namespace cppl::clangbridge::detail
