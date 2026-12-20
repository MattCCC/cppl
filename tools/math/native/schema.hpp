#pragma once
#include "io.hpp"
#include "law.hpp"

namespace math {
struct Translation {
    string stage, reason = "-", node = "-", text{}, features = "-", levels = "-";
    bool complete() const {
        return stage == "concrete" || stage == "specialization";
    }
};
Translation schema(const Record& record, size_t phase);
} // namespace math
