#pragma once

// Writing a shared header's erased form for native consumers (SPEC.md TU-005
// to TU-010).
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/options.hpp"

namespace cppl::driver::detail {

// Writes the erased form of the one header `options` names to the file
// `--cppl-emit-erased-header=` names, and compiles nothing.
//
// The header is read as Clang preprocesses it with the command's options in
// each of C++, Objective-C++, C and Objective-C. C++ is C++L's own language, so
// a header Clang cannot preprocess as C++ is refused; any other mode Clang
// cannot preprocess it in here is reported as not read, with a warning. The
// erased header is then preprocessed in each mode that read the header, and
// must read there as the header does with its C++L erased (erasure::
// check_erased_reading). It is written only once every check holds, and never
// over the header itself.
//
// Returns the command's exit status. Why a header is refused is reported to
// `engine`, and Clang's own reasons on standard error.
[[nodiscard]] int emit_erased_header(const Options& options, diagnostics::Engine& engine);

} // namespace cppl::driver::detail
