#!/usr/bin/env bash
# How an Objective-C++ test program links and runs here. Sourced, never run.
#
# The test programs need an Objective-C runtime and nothing else: each has a
# root class of its own (fixtures/objective_cpp/root.h), so no framework is
# involved (RFC 0032 CLI-026). Apple's runtime links as `-lobjc`, and so does
# the GNU runtime where its development link is installed; where it is not,
# the GNU runtime's shared library links by the path Clang finds it at, as
# Clang finds any library. Where neither gives a program that runs, the
# programs cannot run here, and a test that needs them is skipped (exit 77,
# SKIP_RETURN_CODE), never passed.

# objc_runtime <clang> <fixtures> <work>
#
# Sets OBJC_LIBRARIES to the link arguments of the first way the probe program
# links and runs, and says which it was. Fails when there is none, saying why.
objc_runtime() {
    local clang="$1" fixtures="$2" work="$3" library candidate
    local candidates=(-lobjc)
    library=$("$clang" -print-file-name=libobjc.so.4 2> /dev/null || true)
    if [ "$library" != libobjc.so.4 ] && [ -f "$library" ]; then
        candidates+=("$library")
    fi
    for candidate in "${candidates[@]}"; do
        if "$clang" -std=c++17 "$fixtures/probe.mm" -o "$work/objc-probe" "$candidate" \
            > "$work/objc-probe.log" 2>&1 && [ "$("$work/objc-probe" 2>> "$work/objc-probe.log")" = 1 ]; then
            OBJC_LIBRARIES=("$candidate")
            echo "the Objective-C runtime links as: $candidate"
            return 0
        fi
    done
    echo "no Objective-C runtime links a program that runs here; tried: ${candidates[*]}" >&2
    cat "$work/objc-probe.log" >&2
    return 1
}
