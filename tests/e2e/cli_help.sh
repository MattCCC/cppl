#!/usr/bin/env bash
# Every installed tool, and cppl-bench, answers `--help`, `-h`, `--version` and `-v`, and exits 0
# (docs/DEVELOPER_GUIDE.md 18.4, docs/INSTALL.md).
set -euo pipefail

CPPL="$1"
CPPL_FORMAT="$2"
CPPL_LSP="$3"
CPPL_RECHECK="$4"
VERSION="$5"
WORK="$6"
DEVELOPER_TOOLS=("${@:7}")

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/cli-help.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    exit 1
}

# answers <first line> <command...>: prints that line first, and no error.
answers() {
    local first="$1" line
    shift
    "$@" < /dev/null > out 2> err || fail "'$*' failed: $(cat err)"
    [ ! -s err ] || fail "'$*' wrote to standard error: $(cat err)"
    IFS= read -r line < out || fail "'$*' printed nothing"
    # shellcheck disable=SC2053 # the expected line is a pattern
    [[ "$line" == $first ]] || fail "'$*' began with '$line', not '$first'"
}

for flag in --help -h; do
    answers "Usage: cppl \[command\]*" "$CPPL" "$flag"
    answers "Usage: cppl \[command\]*" "$CPPL" build "$flag"
    for command in check prove explain trust-report; do
        answers "Usage: cppl $command *" "$CPPL" "$command" "$flag"
    done
    answers "Usage: cppl-format *" "$CPPL_FORMAT" "$flag"
    answers "Usage: cppl-lsp *" "$CPPL_LSP" "$flag"
    answers "usage: cppl-recheck *" "$CPPL_RECHECK" "$flag"
    for tool in ${DEVELOPER_TOOLS[@]+"${DEVELOPER_TOOLS[@]}"}; do
        answers "Usage: $(basename "$tool") *" "$tool" "$flag"
    done
done

# Help wins wherever it stands, and nothing is compiled.
printf 'int main() {}\n' > main.cpp
answers "Usage: cppl check *" "$CPPL" check -std=c++20 main.cpp --help
answers "Usage: cppl \[command\]*" "$CPPL" main.cpp -o main --help
[ ! -e main ] || fail "'--help' compiled the program"

# `--version` names Clang first, which build systems read, and CPPL last;
# `--cppl-version` is CPPL's whole record.
"$CPPL" --cppl-version > release || fail "'--cppl-version' failed"
grep -qE "^CPPL compiler: +$VERSION\$" release || fail "'--cppl-version' does not name $VERSION"
answers "*clang version *" "$CPPL" --version
[ "$(tail -n 1 out)" = "CPPL version $VERSION" ] || fail "'--version' does not end with CPPL's version"
answers "*clang version *" "$CPPL" check --version
[ "$(tail -n 1 out)" = "CPPL version $VERSION" ] || fail "'check --version' does not end with CPPL's version"

# `-v` alone answers on standard error, as Clang's does; with an input it adds
# only what Clang prints of the commands it runs, which tools parse.
"$CPPL" -v < /dev/null > out 2> err || fail "'-v' failed: $(cat err)"
[ ! -s out ] || fail "'-v' wrote to standard output: $(cat out)"
[[ "$(head -n 1 err)" == *"clang version "* ]] || fail "'-v' does not begin with Clang's version"
[ "$(tail -n 1 err)" = "CPPL version $VERSION" ] || fail "'-v' does not end with CPPL's version"
"$CPPL" -v -fsyntax-only main.cpp > out 2> err || fail "'-v' with an input failed: $(cat err)"
if grep -q "^CPPL version" out err; then
    fail "'-v' with an input adds to Clang's output"
fi
for flag in --version -v; do
    answers "cppl-format $VERSION" "$CPPL_FORMAT" "$flag"
    answers "cppl-lsp $VERSION" "$CPPL_LSP" "$flag"
    answers "cppl-recheck $VERSION (cppl-kernel-*" "$CPPL_RECHECK" "$flag"
    for tool in ${DEVELOPER_TOOLS[@]+"${DEVELOPER_TOOLS[@]}"}; do
        answers "$(basename "$tool") $VERSION" "$tool" "$flag"
    done
done

# Clang's own options stay listed.
"$CPPL" --help-hidden > hidden 2> err || fail "'--help-hidden' failed: $(cat err)"
grep -q -- "-fsyntax-only" hidden || fail "'--help-hidden' does not list Clang's options"

# Every option of CPPL's the driver reads is in its help.
"$CPPL" --help > overview
"$CPPL" explain --help >> overview
for option in trust-report version clang profile import-interface proof-cache proof-cache-stats obligation \
    emit-interface emit-trust-report emit-evidence emit-projection emit-erased-header; do
    grep -qE -- "--cppl-$option( |=)" overview || fail "the help does not name '--cppl-$option'"
done

# A wrong command line still fails, and says where help is.
status=0
"$CPPL_FORMAT" --no-such-option > out 2> err || status=$?
[ "$status" = 2 ] || fail "an unknown option of cppl-format exited $status, not 2"
grep -qxF "Try 'cppl-format --help'." err || fail "cppl-format does not point to its help"

echo "every tool answers --help, -h, --version and -v"
