#pragma once

#include <clang-c/Index.h>
#include <cstddef>
#include <string>
#include <vector>

namespace cppl::clangbridge::detail {

// Which parameters of the function `definition` defines it assigns for its
// caller (SPEC.md VERIFIED-041): each a non-`const` lvalue reference to an
// integer, `bool` or enumeration type spelled without an alias, which the
// body assigns whole, `p = e` with `e` not naming it, before it names it in
// any other way, on every path by which the body returns normally. Read from
// the definition alone, so the caller and the callee's own lowering decide it
// alike; the callee's lowering then enters each such parameter holding no
// value and owes it assigned at every return, which the kernel checks
// (out_parameters.cpp, TRUST.md TCB-EFFECT-007). One entry per parameter;
// all false for anything but a non-template, non-member function definition.
// `prefix` is the projector's, which marks an unsafe block.
[[nodiscard]] std::vector<bool> assigned_parameters(CXCursor definition, const std::string& prefix);

// Whether `call` may hand `callee` the local `local` declares, holding no
// value, for parameter `index`: `verified` lists `callee`, so its definition's
// body is lowered and checked in this unit; that definition assigns the
// parameter for its caller; and no other argument of the call names the
// local, which the callee could otherwise read through another parameter.
[[nodiscard]] bool assigns_handed(CXCursor call, CXCursor callee, std::size_t index, CXCursor local,
                                  const std::vector<std::size_t>* verified, const std::string& prefix);

} // namespace cppl::clangbridge::detail
