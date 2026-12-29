# Sourced by scripts/test-mutations.sh, which sets source_copy, build,
# proof_system and proof_tests before it calls control_inputs.

if command -v sha256sum > /dev/null 2>&1; then
    hasher=(sha256sum)
else
    hasher=(shasum -a 256)
fi

# Each file of a list, one path a line, that exists, by the digest of its
# content: a size and a time could stay the same across a change.
described() {
    local path
    while IFS= read -r path; do
        if [ -e "$path" ]; then
            "${hasher[@]}" "$path" || return 1
        fi
    done
}

# Every file under a directory, by the digest of its content.
described_tree() {
    (cd "$1" && find -L . -type f -print0 | LC_ALL=C sort -z | xargs -0 "${hasher[@]}")
}

# Clang annotates framework search roots in its verbose include list.
# Record the search order and kind as printed, then hash the actual tree.
# An ambiguous literal directory name cannot authorize control reuse.
described_include() {
    local directory="$1" suffix=' (framework directory)'
    printf 'include %s\n' "$directory" || return 1
    if [[ $directory == *"$suffix" ]]; then
        [ ! -e "$directory" ] || return 1
        directory=${directory%"$suffix"}
    fi
    described_tree "$directory"
}

# The programs the test scripts run through PATH, each by where it is found and
# the digest of its content, and a tool not found by its absence.
test_tools() {
    local tool path
    for tool in bash sh sed awk grep diff cmp find sort xargs mktemp cat head tail tr cut wc env perl \
        timeout tee od printf ls cp mv mkdir touch dirname basename realpath readlink nm objdump; do
        if path=$(command -v "$tool" 2>/dev/null) && [ -f "$path" ]; then
            printf '%s ' "$tool"
            "${hasher[@]}" "$path" || return 1
        else
            printf '%s absent\n' "$tool"
        fi
    done
}

# Everything the control run's outcome depends on, written out to be digested:
# every file of the copy; every file the build wrote under bin/ and lib/, the
# binaries themselves, so none of them can be stale; the build's
# configuration; the programs it found outside the tree, the headers its Clang
# reads, the libraries the compiler loads; the tools running the experiment and
# the environment the tests see. Fails when any of it cannot be read. It is
# called where its status is tested, which turns errexit off inside it, so each
# step returns its own failure.
control_inputs() {
    local clang
    # A derived-only build omits the compiler. Always repeat its small
    # control instead of fingerprinting a missing or stale executable.
    if [ "$proof_system" -eq 1 ] && [ "$proof_tests" = '^kernel_definitions_test$' ]; then
        return 1
    fi
    (cd "$source_copy" && find . -type f -print0 | LC_ALL=C sort -z | xargs -0 "${hasher[@]}") || return 1
    (cd "$build" && find bin lib -type f -print0 | LC_ALL=C sort -z | xargs -0 "${hasher[@]}") || return 1
    cat "$build/CMakeCache.txt" || return 1
    sed -n 's/^[A-Za-z_][^:]*:FILEPATH=\(\/.*\)$/\1/p' "$build/CMakeCache.txt" | LC_ALL=C sort -u | described ||
        return 1
    clang=$(sed -n 's/^CPPL_DEFAULT_CLANG:FILEPATH=//p' "$build/CMakeCache.txt")
    [ -x "$clang" ] || return 1
    "$clang" -E -x c++ -v - < /dev/null 2>&1 > /dev/null |
        sed -n '/^#include <\.\.\.> search starts here:$/,/^End of search list\.$/s/^ \(\/.*\)$/\1/p' |
        while IFS= read -r directory; do
            described_include "$directory" || exit 1
        done || return 1
    if command -v ldd > /dev/null 2>&1; then
        ldd "$build/bin/cppl" | awk '{ for (i = 1; i <= NF; ++i) if ($i ~ /^\//) print $i }'
    else
        otool -L "$build/bin/cppl" | awk 'NR > 1 && $1 ~ /^\// { print $1 }'
    fi | LC_ALL=C sort -u | described || return 1
    command -v cmake ctest ninja || return 1
    command -v cmake ctest ninja | described || return 1
    cmake --version || return 1
    test_tools || return 1
    env | grep -E '^(PATH|LD_LIBRARY_PATH|DYLD_[A-Z_]*|LANG|LC_[A-Z]*|TZ|TMPDIR|HOME|CC|CXX|LLVM_ROOT|CPPL_[A-Z_]*)=' |
        LC_ALL=C sort
}
