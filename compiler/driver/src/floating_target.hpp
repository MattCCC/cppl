#pragma once

// Whether the program's `float` and `double` are the IEC 559 binary32 and
// binary64 the verifier models, evaluated with no excess precision and no
// contraction, under no option or pragma that relaxes IEEE 754 (SPEC.md
// FLOAT-004, ARITH-014). Each answer is read from what the Clang driver that
// compiles the program says, and anything not read fails closed.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/clang/bridge.hpp"
#include "cppl/driver/options.hpp"

#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver::detail {

// The reason a `-dM` dump of a C++ unit shows `float` or `double` not to be
// binary32 or binary64, or IEEE 754 relaxed; nothing where it shows neither.
[[nodiscard]] std::optional<std::string> floating_macros_refusal(std::string_view dump);

// The reason `arguments`, read in order with the last of each option winning
// as the driver reads them, compile floating-point code with contraction, with
// IEEE 754 relaxed, or under an option whose effect on it is not read here;
// nothing where they compile it with `-ffp-contract=off` and nothing else that
// bears on it.
[[nodiscard]] std::optional<std::string> floating_options_refusal(const std::vector<std::string>& arguments);

// The first pragma of `preprocessed` that changes how floating-point code is
// evaluated or lets it read the floating-point environment, as written.
[[nodiscard]] std::optional<std::string> floating_pragma(std::string_view preprocessed);

// `target`, or one that models no floating-point type where `preprocessed` has
// such a pragma: it changes how the code after it is evaluated, or lets it read
// the environment, whatever the options say (SPEC.md FLOAT-004).
[[nodiscard]] clangbridge::FloatingTarget under_pragmas(clangbridge::FloatingTarget target,
                                                        std::string_view preprocessed);

// `__FLT_EVAL_METHOD__` as the driver expands it for a unit of `language`
// under `arguments`, or nothing when it could not be asked.
[[nodiscard]] std::optional<std::string> evaluation_method(const std::string& clang,
                                                           const std::vector<std::string>& arguments,
                                                           Language language);

// Everything above, for one unit of `language` compiled by `clang` with
// `arguments`, whose `-dM` dump is `macros` and which reads
// `configuration_files`.
[[nodiscard]] clangbridge::FloatingTarget floating_target(const std::string& clang,
                                                          const std::vector<std::string>& arguments,
                                                          std::string_view macros,
                                                          const std::vector<std::string>& configuration_files,
                                                          Language language);

} // namespace cppl::driver::detail
