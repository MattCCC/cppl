#pragma once

#include <clang-c/Index.h>
#include <optional>
#include <string>

// What a type promises of the storage a pointer or a reference designates
// (assumed_storage.cpp, where each is documented). The compiler assumes it and
// no obligation states it (SPEC.md DECLCOVER-021).
namespace cppl::clangbridge::detail {

// Whether the type of `declaration`, on any level, or the object of the member
// function it declares is qualified by `__restrict`.
[[nodiscard]] bool restrict_qualified(CXCursor declaration);

// The alias or the attribute by which `written`, a type as it is written, states
// a better alignment of what it designates than the designated type has, in the
// words of a refusal.
[[nodiscard]] std::optional<std::string> assumed_alignment(CXType written);

// How a refusal of such an alias or attribute ends: what is missing, and the
// rules that ask for it.
[[nodiscard]] std::string unproven_alignment();

// Why `body` may not be verified where it declares, or uses outside an unsafe
// block, an object whose type makes one of these promises. Generated names
// begin with `prefix`.
[[nodiscard]] std::optional<std::string> assumed_storage(CXCursor body, const std::string& prefix);

} // namespace cppl::clangbridge::detail
