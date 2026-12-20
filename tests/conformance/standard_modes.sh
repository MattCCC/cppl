#!/usr/bin/env bash
# SPEC: CXX-001, CXX-002, CXX-003, CXX-004, SRCCOMPAT-001, WORD-006, WORD-008,
# WORD-009, TEMPLATE-001, EXPR-001, ABI-001, ABI-002, ERASE-001, TUBOUND-005
set -euo pipefail

CPPL="$1"
SOURCE="$2/standard_modes"
WORK="$3"
CLANG="$4"
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/standards.XXXXXX")

refuse() {
    local reason="$1"
    shift
    if "$@" >refused.out 2>refused.err; then
        echo "Unexpected acceptance in $mode: $*" >&2
        exit 1
    fi
    if ! grep -Fq "$reason" refused.err; then
        cat refused.err >&2
        exit 1
    fi
}

check_mode() {
    local mode="$1" level="$2" identity="$3" other="$4" keyword="$5"
    local flags=("-std=$mode" "-DEXPECT_MODE=$level" -O2 -Wall -Wextra -Werror -pedantic-errors)
    mkdir "$run/$mode"
    cd "$run/$mode"
    echo "checking $mode"
    "$CPPL" "${flags[@]}" -c "$SOURCE/client.cpp" -o client.o --cppl-emit-projection=ordinary.ii
    test ! -e ordinary.ii
    "$CLANG" "${flags[@]}" -c "$SOURCE/client.cpp" -o native-client.o
    "$CLANG" "${flags[@]}" -c "$SOURCE/provider.cpp" -o native-provider.o
    "$CPPL" "${flags[@]}" -DCHECK_CONTRACT -c "$SOURCE/provider.cpp" -o provider.o \
        --cppl-emit-interface=provider.cppli --cppl-emit-projection=runtime.ii --cppl-trust-report > report
    grep -Eq '^Proof declarations proven: +1$' report
    grep -Eq '^Function contracts proven: +1$' report
    grep -Eq '^Trust-dependent claims: +0$' report
    grep -Fxq "language $identity" provider.cppli
    "$CLANG" "-std=$mode" -pedantic-errors -Werror -O2 -x c++-cpp-output -c runtime.ii -o erased.o
    if [[ $(uname -s) == Linux ]]; then
        cmp client.o native-client.o
        cmp provider.o native-provider.o
        cmp provider.o erased.o
    fi
    "$CLANG" client.o native-provider.o -o native-provider
    "$CLANG" native-client.o provider.o -o native-client
    "$CLANG" native-client.o erased.o -o erased
    ./native-provider
    ./native-client
    ./erased

    # Clang has one language mode for 98/03 and one for 2c/26.
    "$CPPL" --std "$identity" -fsyntax-only "$SOURCE/import.cpp" \
        --cppl-import-interface=provider.cppli --cppl-trust-report > imported
    grep -Eq '^  relying on imported contracts: +1$' imported
    refuse "it records '$identity', and this compile uses '$other'" "$CPPL" "--std=$other" \
        -fsyntax-only "$SOURCE/import.cpp" --cppl-import-interface=provider.cppli
    refuse "it records '$identity', and this compile uses 'gnu${identity#c}'" "$CPPL" "-std=gnu${mode#c}" \
        -fsyntax-only "$SOURCE/import.cpp" --cppl-import-interface=provider.cppli
    refuse "C++ keyword '$keyword' cannot be a formal identifier" "$CPPL" "-std=$mode" \
        -fsyntax-only "$SOURCE/keyword.cpp"
    refuse "does not satisfy its contract" "$CPPL" "${flags[@]}" -DCHECK_CONTRACT -DWRONG_RESULT \
        -c "$SOURCE/provider.cpp" -o refused.o --cppl-emit-interface=refused.cppli --cppl-emit-projection=refused.ii
    test ! -e refused.o
    test ! -e refused.cppli
    test ! -e refused.ii
}

cases_begin "$run/cases"
case_run check_mode c++98 199711L c++98 c++11 class
case_run check_mode c++03 199711L c++98 c++11 class
case_run check_mode c++11 201103L c++11 c++14 nullptr
case_run check_mode c++14 201402L c++14 c++17 nullptr
case_run check_mode c++17 201703L c++17 c++20 nullptr
case_run check_mode c++20 202002L c++20 c++23 concept
case_run check_mode c++23 202302L c++23 c++2c concept
case_run check_mode c++26 202400L c++2c c++23 concept
cases_end
