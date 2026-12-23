#pragma once

#include <clang-c/Index.h>
#include <optional>
#include <string>
#include <vector>

// The C++ constructs outside the verified subset (SPEC.md Annex X, RFC 0022),
// named where a body uses one (refused_constructs.cpp).
namespace cppl::clangbridge::detail {

// What `cursor` is, with its line and its rule, when it is an allocation, inline
// assembly, a string literal or the address of something; nothing otherwise.
// It names a form already refused and decides nothing.
std::optional<std::string> refused_construct(CXCursor cursor);

// What `cursor`, an expression libclang exposes no kind of, is written as, with
// its line: a type trait, a `va_arg`, a `?:` without its middle operand.
std::string unexposed_construct(CXCursor cursor);

// The sole evaluated register input of a modeled empty asm statement.
std::optional<CXCursor> empty_assembly_input(CXCursor statement);

// Why a local `declaration` of unmodeled type `type` is refused: for a pointer,
// with the construct that forms the pointer it is initialized with.
std::string unmodeled_local(CXCursor declaration, const std::string& name, const std::string& type);

// Why a call that resolves to no function is refused.
std::string unresolved_call(CXCursor call);

// Why a function whose definition holds `members` and no block is refused, when
// its body is a coroutine's; nothing where it has no body at all.
std::optional<std::string> coroutine_body(const std::vector<CXCursor>& members);

} // namespace cppl::clangbridge::detail
