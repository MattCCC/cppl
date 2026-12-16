#pragma once

#include "cppl/obligations/readable.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"

#include <cstdint>
#include <string>

// How a diagnostic names what a path binds and no parameter names: a call's
// result, what a call leaves in an object, a loop's state. A name is never part
// of an obligation's identity, and nothing that decides one reads it.
namespace cppl::obligations::detail::names {

[[nodiscard]] std::string of_call(const vir::Call& call);

// The object a call was handed as `argument`, as the call leaves it.
[[nodiscard]] std::string after_call(const vir::Call& call, std::uint32_t argument);

// The value a place has from `location` on, where nothing states it.
[[nodiscard]] std::string of_place(const vir::Place& place, const source::SourceLocation& location);

// A value assembled from its members.
[[nodiscard]] std::string of_aggregate(const vir::Expr& site);

// How C++ observes each representation the module's types name.
[[nodiscard]] Observations observations_of(const vir::Module& module);

} // namespace cppl::obligations::detail::names
