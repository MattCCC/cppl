#pragma once

#include "cppl/clang/ast.hpp"
#include "places.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <unordered_set>
#include <vector>

// The write and escape scans (write_scan.cpp, where each is documented).
namespace cppl::clangbridge::detail {

// Marks each local in `locals` that the statement or expression writes by
// assignment, compound assignment, increment or decrement. Any other way of
// writing a local is refused when the body is lowered, and a local this misses
// is caught at the end of every iteration, so the scan only has to be complete
// for the writes the lowering accepts.
struct WriteScan {
    const Locals* locals;
    std::vector<bool>* written;
};

bool paths_overlap(const std::vector<PlaceStep>& lhs, const std::vector<PlaceStep>& rhs);

void record_storage(CXCursor operand, std::unordered_set<unsigned>& found, unsigned depth = 0);

std::unordered_set<unsigned> escaped_locals(CXCursor body);

std::unordered_set<unsigned> unconfined_locals(CXCursor body);

std::optional<std::size_t> written_storage(CXCursor declaration, const Locals& locals, unsigned depth = 0);

// Marks the storage the variable, the reference or the structured binding
// `declaration` names, and whether `scan` holds any of it.
bool mark_named(CXCursor declaration, const WriteScan& scan);

// Marks the array a range-based `for` iterates, where it is a `std::array`.
void mark_iterated(CXCursor loop, const WriteScan& scan);

void mark_writes(CXCursor root, const Locals& locals, std::vector<bool>& written);

} // namespace cppl::clangbridge::detail
