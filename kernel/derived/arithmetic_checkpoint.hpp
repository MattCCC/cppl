#pragma once

#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/linear_builder.hpp"

namespace cppl::kernel {
namespace {

// Only at a fact boundary. Every BuilderFuel::Scope has unwound by then,
// so the next fact gets the full depth budget of a fresh Builder.
struct SavedBuilder {
    explicit SavedBuilder(const Builder& builder)
        : system(builder.system_),
          variables(builder.variables_),
          values(builder.values_),
          divisions(builder.divisions_),
          ranges(builder.ranges_) {}

    void restore(Builder& builder) const {
        builder.system_ = system;
        builder.variables_ = variables;
        builder.values_ = values;
        builder.divisions_ = divisions;
        builder.ranges_ = ranges;
    }

    ArithmeticSystem system;
    decltype(Builder::variables_) variables;
    decltype(Builder::values_) values;
    decltype(Builder::divisions_) divisions;
    decltype(Builder::ranges_) ranges;
};

} // namespace
} // namespace cppl::kernel
