#pragma once

#include "call_objects.hpp"
#include "constructors.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>

// What a constructor may reach of the object it constructs before the member
// holding it is constructed (C++ [basic.life], [class.base.init], SPEC.md
// CLASS-004, DEFINEDBEHAVIOR-010). Reading a place no write has reached yet owes
// that it was assigned; these are the routes on which no such read is made.
namespace cppl::clangbridge::detail {

// Check the initializer before there is a construction plan for its leaves.
[[nodiscard]] std::optional<std::string> premature_member_use(CXCursor initializer, std::size_t member,
                                                              const Receiver& receiver);

// Diagnose the same use of a member without a place during a planned step.
[[nodiscard]] std::optional<std::string> unconstructed_empty_member(const ConstructionStep& step,
                                                                    const Receiver& receiver);

// Why the call `call` may not run on the object under construction as its base
// `object` embeds, or nothing where it may: a virtual call the callee makes
// there runs an override of the class constructed, which may read a member
// that holds no value yet and that the call hands nothing of.
[[nodiscard]] std::optional<std::string> unconstructed_for_override(const CallObject& object, CXCursor callee,
                                                                    const Signature& signature, const Locals& locals);

// The same of `argument`, passed for `parameter`: a reference to a base of the
// object under construction.
[[nodiscard]] std::optional<std::string> unconstructed_for_override(CXCursor argument, CXCursor parameter,
                                                                    CXCursor callee, const Signature& signature,
                                                                    const Locals& locals);

} // namespace cppl::clangbridge::detail
