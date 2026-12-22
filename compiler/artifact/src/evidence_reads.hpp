#pragma once

#include "cppl/artifact/evidence.hpp"
#include "evidence_definitions.hpp"
#include "evidence_schema_reader.hpp"

#include <functional>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {
// The observation of a scalar operand in the reading that asks.
using ScalarValue = std::function<SchemaNode(const SchemaNode&)>;

// SCHEMA-029, SCHEMA-085, SCHEMA-094. A condition that implies `a == b` at
// a type without a scalar reading, for an equality the sequent requires:
// `top` along equations in force, the equality of the operands of one read
// (of equal collections; a read's witness is no operand) or of one call of
// a function parameter, the condition for the other side of an instance of
// a universal equation in force, and `bottom` otherwise. Model:
// TypedLawReplay.v, `sufficient_sound`.
SchemaNode sufficient_equality(const SchemaNode& a, const SchemaNode& b, const Telescope& context, Relations& facts,
                               const ScalarValue& value);

// SCHEMA-029, SCHEMA-085. A new scalar read `read`, observed as `result`,
// equals each earlier read of an equal collection at an equal scalar index.
// Appends `index == index' ==> result == result'` to `given` for each one
// and records the read. Model: TypedLawReplay.v, `read_congruence`.
void read_congruences(const SchemaNode& read, const SchemaNode& result,
                      std::vector<std::pair<SchemaNode, SchemaNode>>& reads, const Telescope& context,
                      Relations& facts, const ScalarValue& value, std::vector<SchemaNode>& given);
} // namespace cppl::artifact::detail
