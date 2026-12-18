#!/usr/bin/env bash
# The public library summaries carry this additional dependency when
# the selected headers are libc++ (TCB-LIB-022). Ask Clang independently.
libcxx_binding() {
    local compiler=$1 version
    shift
    version=$(printf '#include <cstddef>\n' | "$compiler" "$@" -x c++ -E -dM - |
        awk '$2 == "_LIBCPP_VERSION" {print $3}') || return 1
    if [ -n "$version" ]; then
        printf 'libc++ %s (ABI 1) model\n' "$((version / 10000))"
    fi
}
