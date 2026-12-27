#pragma once

namespace cppl::clangbridge::detail {

struct Local;

// VERIFIED-039. Two reference parameters may designate the same
// object. Check disjoint subobjects in both cases before keeping a fact.
[[nodiscard]] bool separate_record_fields(const Local& left, const Local& right);

} // namespace cppl::clangbridge::detail
