#!/usr/bin/env bash
# SPEC: TUBOUND-002, TUBOUND-005, TUBOUND-006, TRUSTED-002, BIND-004, TU-004
# ARCH-INCR-001, ARCH-CACHE-003, ARCH-CACHE-004. Exercise the build graph
# across a provider, its consumer, a transitive consumer and a sibling.
set -euo pipefail
compiler=$1
fixtures=$2
mkdir -p "$3"
work=$(mktemp -d "$3/incremental.XXXXXX")
module=$(cd "$(dirname "$0")/../../cmake" && pwd)/CpplVerification.cmake
cp "$fixtures"/link_binding/{bounded,relay}.{cpp,hpp} "$fixtures"/link_binding/client.cpp "$work/"
cd "$work"
cp "$fixtures/trust_closure.cpp" sibling.cpp
cat > CMakeLists.txt <<'CMAKE'
cmake_minimum_required(VERSION 3.24)
project(incremental LANGUAGES NONE)
include("${module}")
cppl_add_verified_unit(provider bounded.cpp OPTIONS -std=c++20)
cppl_add_verified_unit(middle relay.cpp IMPORTS provider OPTIONS -std=c++20)
cppl_add_verified_unit(client client.cpp IMPORTS middle OPTIONS -std=c++20)
cppl_add_verified_unit(sibling sibling.cpp OPTIONS -std=c++20 -Dmain=sibling_entry)
cppl_add_verified_executable(program UNITS client sibling OPTIONS -std=c++20)
CMAKE
cmake -G Ninja -B build "-Dmodule=$module" "-DCPPL_COMPILER=$compiler" "-DCPPL_CLANG=$4"
out=build/cppl
build_project() {
    cmake --build build --parallel 2 --verbose
}
build_project > initial.log || { cat initial.log >&2; exit 1; }
"$out/program"
grep -q 'provider.cppli' "$out/client.json"
grep -q 'middle.cppli' "$out/client.json"
grep -q '"evidence_indices": \[' "$out/client.json"
grep -q '"vir_law": [0-9]' "$out/sibling.json"
grep -q '"vir_proof": [0-9]' "$out/sibling.json"
grep -q '"evidence_identity": null' "$out/sibling.json"
grep -Eq '"evidence_identity": "[a-f0-9]{64}"' "$out/client.json"
grep -q '"written_proof": "first_link"' "$out/sibling.json"
grep -q '"definitions": \[' "$out/sibling.json"
cp "$out/client.json" original.json
cp "$out/client.o" original.o
build_project > noop.log
! grep -q -- '--cppl-' noop.log || exit 1

# The direct dependency is unchanged. Editing a provider-only header must
# still reverify the middle and client, leaving the independent branch alone.
printf '\n#include "extra.hpp"\n' >> bounded.cpp
echo '// first' > extra.hpp
build_project > include.log
echo '// second' >> extra.hpp
build_project > changed.log
for unit in provider middle client; do
    grep -q -- "--cppl-emit-interface=.*/$unit\.cppli " changed.log
done
! grep -q -- '--cppl-emit-interface=.*/sibling\.cppli ' changed.log || exit 1
cmp original.json "$out/client.json"
cmp original.o "$out/client.o"
"$out/program"

# A missing or corrupt candidate is never proof authority. A missing
# interface is a rebuild even if its corresponding object survives.
for entry in "$out"/proofs/*.evidence; do
    test -f "$entry"
    printf 'truncated\n' > "$entry"
done
mv "$out/middle.cppli" previous.cppli
build_project
cmp original.json "$out/client.json"
"$out/program"
sed 's/return x + y;/return 500u;/' bounded.cpp > broken.cpp
mv broken.cpp bounded.cpp
if build_project > failed.log 2>&1; then
    echo "accepted a false postcondition with a populated proof cache" >&2
    exit 1
fi
grep -q 'UNRESOLVED' failed.log
test ! -e "$out/provider.cppli"
test ! -e "$out/provider.json"
cp "$fixtures/link_binding/bounded.cpp" bounded.cpp
build_project
"$out/program"
