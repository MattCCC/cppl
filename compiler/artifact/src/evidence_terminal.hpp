#pragma once

#include "cppl/artifact/evidence.hpp"
#include "evidence_definitions.hpp"

namespace cppl::artifact::detail {
// SCHEMA-089, SCHEMA-091. Whether the edge left by the steps is `induction`
// or `instance`. An edge outside its wire form is refused here, before
// anything else reads it.
bool terminal_edge(const SchemaNode& edge);

// Checks the terminal edge in the sequent the steps left: the context, the
// premises in force (named wrappers removed) and the goal. Nothing remains
// for the kernel afterwards, as for `assumption`.
void check_terminal(const SchemaNode& edge, const Telescope& context, const Telescope& given, const SchemaNode& goal,
                    TypedDefinitions& definitions);
} // namespace cppl::artifact::detail
