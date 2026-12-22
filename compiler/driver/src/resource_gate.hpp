#pragma once

#include "cppl/clang/resource_program.hpp"
#include "cppl/source/location.hpp"
#include "resource_contracts.hpp"

#include <expected>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver::detail {

// One function definition of a unit, lowered from the exact erased runtime
// unit under the standalone admission restrictions, put to the compile-local
// resource gate; or, with no program, one that is not lowered, and why, so a
// call of it says why its caller is not covered.
struct RuntimeFunction {
    const clangbridge::ResourceProgram* program = nullptr;
    std::string name; // as a refusal names it
    source::SourceLocation location;
    std::string symbol;  // its USR
    std::string refusal; // why it has no program
};

// The compile-local resource judgment of every lowered function of one unit
// (SPEC.md MEM-021, MEM-022, MEM-058). They are certified together in one
// certificate document, so each call's summary is `Checked` by its callee's
// own certificate in the same run. A function is covered only where it, and
// every function it calls, directly or not, are: one result per function, in
// order, either covered or why not, naming a callee that is not covered.
//
// This producer is not trusted as a proof checker: the resource and logical
// evidence are reconstructed and independently checked before this returns.
// This identity is not a native-object/link certificate and must not be used
// for imports or calls in other translation units.
//
// A function with a summary in `contracts` is certified against that summary,
// the one the compile derived from its verified definition's contract, and
// only where its runtime definition is the one at the definition's place and
// its program states exactly that summary; a caller is checked against it.
// Any other function's program must state no contract (SPEC.md MEM-059).
[[nodiscard]] std::vector<std::expected<void, std::string>> certify_runtime_unit(
    std::span<const RuntimeFunction> functions, std::string_view runtime_digest, std::string_view configuration,
    const DerivedResourceContracts& contracts = {});

// One function's result of `certify_runtime_unit`, and, where it is refused
// although its program was lowered, because the producer through the
// checker's rules, the kernel on a proposition the certificate owes, or the
// independent checker refused it, or it calls a function so refused, the
// rule of the resource calculus the refusal names. Such a function is
// modeled and checked, and the check did not establish its memory safety;
// the calculus is not complete, so that is no finding that it is unsafe. The
// rule is empty for a function the profile does not model (RFC 0031
// section 10, SPEC.md MEM-037).
struct RuntimeJudgment {
    std::expected<void, std::string> result;
    std::string rule;
};

[[nodiscard]] std::vector<RuntimeJudgment> judge_runtime_unit(std::span<const RuntimeFunction> functions,
                                                              std::string_view runtime_digest,
                                                              std::string_view configuration,
                                                              const DerivedResourceContracts& contracts = {});

} // namespace cppl::driver::detail
