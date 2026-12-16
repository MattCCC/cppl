#!/usr/bin/env bash
# The CMake starter (ai/starter-cmake/README.md): the project it creates configures,
# builds and passes its tests with the real compiler. It does not configure with
# another compiler, does not build once the contract is broken, and does not pass
# its tests once the contract is gone.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
SOURCE=$(cd "$FIXTURES/../.." && pwd)
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/starter-cmake.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    cat log >&2
    exit 1
}

sh "$SOURCE/ai/starter-cmake/create.sh" ./application
if sh "$SOURCE/ai/starter-cmake/create.sh" ./application > log 2>&1; then
    fail "an existing directory was not refused"
fi

configure() {
    "$CPPL_CMAKE" -S application -B "$1" -G "$CPPL_GENERATOR" -DCMAKE_CXX_COMPILER="$2" > log 2>&1
}
configure build "$CPPL" || fail "the starter does not configure"
"$CPPL_CMAKE" --build build > log 2>&1 || fail "the starter does not build"
"$CPPL_CTEST" --test-dir build --output-on-failure > log 2>&1 || fail "the starter's tests fail"
grep -q "100% tests passed.* out of 3" log || fail "the starter's three tests did not run"

if configure other "$CLANG"; then
    fail "a compiler that is not C++L's was accepted"
fi

cp application/main.cpp main.cpp
sed 's/return balance - amount;/return balance;/' main.cpp > application/main.cpp
if "$CPPL_CMAKE" --build build > log 2>&1; then
    fail "a broken contract was built"
fi
grep -q "withdraw" log || fail "the build failed for another reason"

sed -e '/expects/d' -e '/ensures/d' -e 's/^verified //' main.cpp > application/main.cpp
"$CPPL_CMAKE" --build build > log 2>&1 || fail "ordinary C++ does not build"
if "$CPPL_CTEST" --test-dir build > log 2>&1; then
    fail "the tests pass without the contract"
fi
grep -q "withdraw_is_proven (Failed)" log || fail "another test failed: the proof's is the one meant"

echo "the CMake starter builds what C++L verifies and nothing else"
