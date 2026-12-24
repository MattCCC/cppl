#!/usr/bin/env bash
# Test orchestration independently of the large M7 proof corpus. The fake
# compiler is only a test double; the optional real smoke checks Coq itself.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
runner="$root/tools/formal/rocq-build.sh"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
real_rocq=$(command -v "${ROCQ:-rocq}" || true)
unset ROCQ
mkdir -p "$work/bin" "$work/lib" "$work/cache" "$work/one" "$work/two" "$work/slots"
export TEST_LIB="$work/lib" TEST_SLOTS="$work/slots"
printf 'standard library fixture\n' > "$TEST_LIB/Prelude.vo"
cat > "$work/bin/coqc" <<'MOCK'
#!/usr/bin/env bash
set -euo pipefail
case "$1" in
    --version) echo 'Coq test double 8.18'; exit 0 ;;
    -config) echo "COQLIB=$TEST_LIB"; exit 0 ;;
    -where) echo "$TEST_LIB"; exit 0 ;;
esac
source=${!#}; m=${source%.v}
# The compiler itself asserts the concurrency ceiling and dependency ordering.
slot=''
for i in 1 2; do
    if mkdir "$TEST_SLOTS/$i" 2>/dev/null; then slot="$TEST_SLOTS/$i"; break; fi
done
[[ -n $slot ]] || { echo 'too many compiler processes' >&2; exit 1; }
trap 'rmdir "$slot"' EXIT
if grep -q '^FAIL$' "$source"; then echo "simulated Coq failure $m" >&2; exit 1; fi
for d in $(sed -n 's/^DEPS: //p' "$source"); do [[ -s $d.vo && -s $d.key ]] || exit 1; done
# On a two-job cold build Slow can only finish once Fast's dependent Leaf
# starts. A round-barrier implementation deadlocks and fails this test.
if [[ $m == Slow && ${TEST_WAIT_FOR_LEAF:-0} == 1 ]]; then
    for ((i=0;i<200;i++)); do [[ ! -s Leaf.vo ]] || break; sleep .05; done
    [[ -s Leaf.vo ]] || { echo 'scheduler blocked a ready dependent' >&2; exit 1; }
fi
{
    cat "$source"
    for d in $(sed -n 's/^DEPS: //p' "$source"); do cat "$d.vo"; done
} > "$m.vo"
: > "$m.glob"
if [[ " $* " == *' -time '* ]]; then echo 'Chars 0 - 20 [fake] 0.123 secs (0.u,0.s)'; fi
if [[ $m == Audit ]]; then echo 'Closed under the global context'; fi
MOCK
cat > "$work/bin/coqdep" <<'MOCK'
#!/usr/bin/env bash
set -euo pipefail
shift 3
for f in "$@"; do
    m=${f%.v}
    printf '%s.vo %s.glob %s.v.beautified %s.required_vo: %s' "$m" "$m" "$m" "$m" "$f"
    for d in $(sed -n 's/^DEPS: //p' "$f"); do printf ' %s.vo' "$d"; done
    printf '\n%s.vos %s.vok %s.required_vos: %s\n' "$m" "$m" "$m" "$f"
done
if [[ ${TEST_DEP_WARN:-0} == 1 ]]; then echo 'missing library warning' >&2; fi
MOCK
chmod +x "$work/bin/coqc" "$work/bin/coqdep"
export COQC="$work/bin/coqc" COQDEP="$work/bin/coqdep" CPPL_COQ_JOBS=2
export CPPL_COQ_CACHE_DIR="$work/cache" CPPL_COQ_CLEAN=0 CPPL_COQ_PROFILE=0 CPPL_COQ_KEEP_GOING=0 CPPL_COQ_BOUNDED=0
unset COQPATH COQLIB COQCORELIB COQINIT ROCQPATH ROCQLIB ROCQCORELIB ROCQINIT OCAMLPATH LD_LIBRARY_PATH DYLD_LIBRARY_PATH CAML_LD_LIBRARY_PATH XDG_DATA_HOME XDG_DATA_DIRS
cd "$work/one"
printf 'slow\n' > Slow.v
printf 'fast\n' > Fast.v
printf 'DEPS: Fast\nleaf\n' > Leaf.v
printf 'DEPS: Slow Leaf\n' > Audit.v
modules=(Slow Fast Leaf Audit)
build() { bash "$runner" all "${modules[@]}"; }
expect_count() { local status=$1 expected=$2 actual; actual=$(awk -F '\t' -v s="$status" '$2==s{n++} END{print n+0}' coq-timing.tsv); [[ $actual == "$expected" ]] || { cat coq-timing.tsv; echo "expected $expected $status, got $actual" >&2; exit 1; }; }
reject() { if "$@" > "$work/reject.log" 2>&1; then echo "unexpected success: $*" >&2; exit 1; fi; }
TEST_WAIT_FOR_LEAF=1 build
expect_count compiled 4
build
expect_count local 4
cp ./*.v "$work/two/"
cd "$work/two"
build
expect_count shared 4
printf 'edit\n' >> Fast.v
build
expect_count compiled 3
expect_count local 1
# Bad local audit log and bad object must not be accepted as cache hits.
printf 'tampered audit\n' > Audit.out
printf 'tampered object\n' > Leaf.vo
CPPL_COQ_CACHE_DIR='' build
expect_count compiled 2
expect_count local 2
# Corrupt a shared entry, with a fresh local build directory; recompute it.
key=$(cat Fast.key)
printf 'broken shared object\n' > "$work/cache/$key/Fast.vo"
mkdir "$work/three"
cp ./*.v "$work/three/"
cd "$work/three"
build
expect_count compiled 1
expect_count shared 3
# Even an unchanged version string is insufficient after a library edit.
printf 'changed installed library\n' >> "$TEST_LIB/Prelude.vo"
build
expect_count compiled 4
CPPL_COQ_CLEAN=1 build
expect_count compiled 4
CPPL_COQ_CLEAN=1 CPPL_COQ_PROFILE=1 build
expect_count compiled 4
grep -q '0.123' coq-command-timing.tsv
# Focused builds never visit unrelated modules, even with a failing proof.
printf 'FAIL\n' >> Slow.v
CPPL_COQ_CLEAN=1 bash "$runner" module_Leaf "${modules[@]}"
expect_count compiled 2
[[ ! -e .coq-visited.Slow && ! -e .coq-visited.Audit ]]
reject env CPPL_COQ_CLEAN=1 CPPL_COQ_KEEP_GOING=1 bash "$runner" all "${modules[@]}"
expect_count failed 1
expect_count compiled 2
[[ ! -e Slow.key && ! -e .coq-visited.Audit ]]
printf 'slow\n' > Slow.v
# Fail closed on cycles, unknown targets, stale/untracked local dependencies,
# duplicate modules and coqdep warnings, even if old objects happen to exist.
printf 'DEPS: Audit\n' > Fast.v
reject build
grep -q 'cycle at' "$work/reject.log"
printf 'DEPS: Missing\n' > Fast.v
reject build
grep -q 'untracked dependency' "$work/reject.log"
printf 'fast\n' > Fast.v
reject bash "$runner" module_Missing "${modules[@]}"
reject bash "$runner" all Slow Fast Fast Leaf Audit
reject env TEST_DEP_WARN=1 bash "$runner" all "${modules[@]}"
reject env CPPL_COQ_JOBS=0 bash "$runner" all "${modules[@]}"
# Do not let a parent Make's -n, -i or -k flags simulate a successful build.
MAKEFLAGS=n CPPL_COQ_CLEAN=1 build
expect_count compiled 4
printf '%s\n' 'Coq scheduler/cache test double: PASS (dependency scheduling, limits, local/shared cache, invalidation, corruption, profile, focus, failure and graph rejection).'
# The production entry point must select native Rocq commands and fingerprint
# their runtime rather than merely the stable repository wrapper scripts.
(
    prefix="$work/rocq-prefix"
    mkdir -p "$prefix/.opam-switch" "$prefix/bin" "$prefix/lib/rocq-runtime" "$prefix/lib/rocq-core" \
        "$prefix/lib/rocq-stdlib" "$work/rocq-build" "$work/rocq-home"
    export HOME="$work/rocq-home"
    export TEST_COQC="$COQC" TEST_COQDEP="$COQDEP"
    printf 'runtime fixture\n' > "$prefix/lib/rocq-runtime/Plugin.cmxs"
    printf 'stdlib fixture\n' > "$prefix/lib/rocq-stdlib/Example.vo"
    cat > "$prefix/bin/rocq" <<'MOCK'
#!/bin/sh
set -eu
case "$1" in
    -v) echo "The Rocq Prover, version ${TEST_ROCQ_VERSION:-9.3.0}" ;;
    compile) shift; exec "$TEST_COQC" "$@" ;;
    dep) shift; exec "$TEST_COQDEP" "$@" ;;
    *) exit 2 ;;
esac
MOCK
    chmod +x "$prefix/bin/rocq"
    unset COQC COQDEP
    export ROCQ="$prefix/bin/rocq"
    reject env TEST_ROCQ_VERSION=8.18.0 sh -c 'root=$1; . "$root/tools/formal/rocq-env.sh"' sh "$root"
    reject env TEST_ROCQ_VERSION=9.3.01 sh -c 'root=$1; . "$root/tools/formal/rocq-env.sh"' sh "$root"
    reject env TEST_ROCQ_VERSION=9.3.0+dev sh -c 'root=$1; . "$root/tools/formal/rocq-env.sh"' sh "$root"
    reject env COQC="$TEST_COQC" sh -c 'root=$1; . "$root/tools/formal/rocq-env.sh"' sh "$root"
    source "$root/tools/formal/rocq-env.sh"
    [[ $COQC == "$root/tools/formal/rocq-compile.sh" && $COQDEP == "$root/tools/formal/rocq-dep.sh" ]]
    cp ./*.v "$work/rocq-build/"
    cd "$work/rocq-build"
    build; expect_count compiled 4
    build; expect_count local 4
    reject env CPPL_COQ_BOUNDED=invalid "$COQC" -q -Q . CppL Leaf.v
    if [[ $(uname -s) == Linux ]]; then
        CPPL_COQ_BOUNDED=1 build; expect_count compiled 4
        CPPL_COQ_BOUNDED=1 build; expect_count local 4
        build; expect_count shared 4
    fi
    printf '# replaced runtime binary\n' >> "$ROCQ"
    build; expect_count compiled 4
    printf 'changed plugin\n' >> "$prefix/lib/rocq-runtime/Plugin.cmxs"
    build; expect_count compiled 4
    printf 'changed Stdlib\n' >> "$prefix/lib/rocq-stdlib/Example.vo"
    build; expect_count compiled 4
    ROCQPATH="$work/external" build; expect_count compiled 4
    ROCQPATH="$work/external" build; expect_count compiled 4
    echo 'Rocq version, native dispatch and toolchain cache test double: PASS'
)
# Export only preinstalled packages, preserving absolute compiler paths and
# refusing a missing or mismatched package before copying the switch.
(
    prefix="$work/upstream/.opam/pinned"
    mkdir -p "$prefix/bin" "$prefix/lib" "$prefix/.opam-switch/build" "$work/export-bin"
    export TEST_EXPORT_PREFIX="$prefix"
    cat > "$prefix/bin/ocamlc" <<'MOCK'
#!/bin/sh
printf '%s\n' 4.14.2
MOCK
    cat > "$prefix/bin/rocq" <<'MOCK'
#!/bin/sh
exit 1
MOCK
    cat > "$work/export-bin/opam" <<'MOCK'
#!/bin/sh
case "$*" in
    'var prefix') printf '%s\n' "$TEST_EXPORT_PREFIX" ;;
    'list --installed --columns=name,version --color=never')
        printf '%s\n' 'rocq-runtime 9.3.0' 'rocq-core 9.3.0' "rocq-stdlib ${TEST_EXPORT_STDLIB:-9.2.0}" ;;
    *) exit 2 ;;
esac
MOCK
    chmod +x "$prefix/bin/"* "$work/export-bin/opam"
    printf 'precompiled library\n' > "$prefix/lib/library.vo"
    printf 'unneeded source\n' > "$prefix/.opam-switch/build/source"
    export PATH="$work/export-bin:$PATH"
    export_script="$root/tools/formal/export-rocq-toolchain.sh"
    reject env TEST_EXPORT_STDLIB=9.1.0 sh "$export_script" "$work/export-wrong"
    sh "$export_script" "$work/export-correct"
    [[ $(readlink "$work/export-correct/opt/cppl-rocq") == "$prefix" ]]
    cmp "$prefix/lib/library.vo" "$work/export-correct$prefix/lib/library.vo"
    [[ -d "$work/export-correct$prefix/.opam-switch" && ! -e "$work/export-correct$prefix/.opam-switch/build" ]]
    mv "$prefix/.opam-switch" "$prefix/incomplete"
    reject sh "$export_script" "$work/export-incomplete"
    echo 'Prebuilt Rocq switch export test double: PASS'
)
# Exercise actual Docker frontend argument construction without a daemon.
# No native or Coq compilation is claimed by this dispatch test.
mkdir -p "$work/docker-fixture/tools/ci" "$work/docker-bin"
cp "$root/tools/ci/linux.sh" "$work/docker-fixture/tools/ci/linux.sh"
export TEST_DOCKER_LOG="$work/docker.log"
cat > "$work/docker-bin/docker" <<'MOCK'
#!/bin/sh
printf '%s\n' "$*" >> "$TEST_DOCKER_LOG"
printf '%s %s\n' "${DOCKER_DEFAULT_PLATFORM:-unset}" "$1" >> "$TEST_DOCKER_LOG.platform"
if [ "$*" = "info --format {{.Architecture}}" ]; then
    printf '%s\n' "${TEST_DOCKER_ARCH:-x86_64}"
fi
exit 0
MOCK
chmod +x "$work/docker-bin/docker"
docker_frontend() {
    : > "$TEST_DOCKER_LOG"
    PATH="$work/docker-bin:$PATH" sh "$work/docker-fixture/tools/ci/linux.sh" "$@" >/dev/null
}
# Ordinary C++ CI retains caller selection. Formal CI chooses the daemon's
# architecture, even when the host client differs, for builds and all runs.
: > "$TEST_DOCKER_LOG.platform"
DOCKER_DEFAULT_PLATFORM=linux/arm64 CPPL_FORMAL_CACHE='' docker_frontend gcc
grep -q '^build .*--target ci .*CPPL_FORMAL=0' "$TEST_DOCKER_LOG"
grep -qx 'linux/arm64 build' "$TEST_DOCKER_LOG.platform"
for architecture in x86_64 aarch64 amd64 arm64; do
    case "$architecture" in x86_64|amd64) expected=linux/amd64 ;; *) expected=linux/arm64 ;; esac
    : > "$TEST_DOCKER_LOG.platform"
    TEST_DOCKER_ARCH="$architecture" DOCKER_DEFAULT_PLATFORM='' CPPL_FORMAL_CACHE=1 docker_frontend coq-module 8 Leaf
    grep -qx "$expected build" "$TEST_DOCKER_LOG.platform"
    grep -qx "$expected run" "$TEST_DOCKER_LOG.platform"
    if grep -E ' (build|run)$' "$TEST_DOCKER_LOG.platform" | { grep -qv "^$expected " && cat > /dev/null; }; then
        echo "formal build/run used a non-native platform" >&2; exit 1
    fi
done
reject env TEST_DOCKER_ARCH=aarch64 DOCKER_DEFAULT_PLATFORM=linux/amd64 PATH="$work/docker-bin:$PATH" \
    sh "$work/docker-fixture/tools/ci/linux.sh" formal 16 34
grep -q 'native platform linux/arm64' "$work/reject.log"
reject env TEST_DOCKER_ARCH=unknown DOCKER_DEFAULT_PLATFORM='' PATH="$work/docker-bin:$PATH" \
    sh "$work/docker-fixture/tools/ci/linux.sh" formal 16 34
grep -q 'Unsupported native Rocq Docker architecture' "$work/reject.log"
export TEST_DOCKER_ARCH=x86_64 DOCKER_DEFAULT_PLATFORM=''
CPPL_FORMAL_CACHE='' docker_frontend formal 16 34
grep -q '^build .*--target ci .*CPPL_FORMAL=1' "$TEST_DOCKER_LOG"
if grep -q 'CPPL_COQ_CACHE_DIR=/coq-cache' "$TEST_DOCKER_LOG"; then echo "unexpected persistent cache mount" >&2; exit 1; fi
grep -q 'CPPL_COQ_STRESS_SHARDS=34' "$TEST_DOCKER_LOG"
CPPL_FORMAL_CACHE=1 docker_frontend formal-full 16 34
grep -q 'CPPL_COQ_CACHE_DIR=/coq-cache' "$TEST_DOCKER_LOG"
grep -q 'CPPL_FORMAL_ACTION=formal-full' "$TEST_DOCKER_LOG"
CPPL_FORMAL_CACHE='' docker_frontend coq-module 8 Leaf
grep -q '^build .*--target rocq-model .*--tag cppl-ci-linux-rocq' "$TEST_DOCKER_LOG"
grep -q 'CPPL_COQ_MODULE=Leaf' "$TEST_DOCKER_LOG"
grep -q 'CPPL_COQ_CACHE_DIR=/coq-cache' "$TEST_DOCKER_LOG"
CPPL_FORMAL_CACHE=1 docker_frontend coq-clean 8
if grep -q 'CPPL_COQ_CACHE_DIR=/coq-cache' "$TEST_DOCKER_LOG"; then echo "unexpected persistent cache mount" >&2; exit 1; fi
CPPL_FORMAL_CACHE=1 docker_frontend coq-profile 8
grep -q '^build .*--target rocq-model ' "$TEST_DOCKER_LOG"
grep -q 'build/formal/coq-command-timing.tsv' "$TEST_DOCKER_LOG"
grep -q ':/coq-profile' "$TEST_DOCKER_LOG"
if grep -q 'CPPL_COQ_CACHE_DIR=/coq-cache' "$TEST_DOCKER_LOG"; then echo "unexpected persistent cache mount" >&2; exit 1; fi
CPPL_FORMAL_CACHE=1 CPPL_COQ_BOUNDED=1 docker_frontend native-kernel 8
grep -q '^build .*--target ci .*CPPL_FORMAL=1' "$TEST_DOCKER_LOG"
grep -q 'CPPL_FORMAL_ACTION=native-kernel' "$TEST_DOCKER_LOG"
grep -q 'CPPL_COQ_BOUNDED=1' "$TEST_DOCKER_LOG"
grep -q 'bash tools/formal/verify_native_kernel.sh' "$TEST_DOCKER_LOG"
echo 'Docker frontend dispatch test double: PASS'
if [[ -n $real_rocq ]]; then
    mkdir "$work/real"
    cd "$work/real"
    unset COQC COQDEP
    export ROCQ="$real_rocq" CPPL_COQ_CACHE_DIR='' CPPL_COQ_CLEAN=0 CPPL_COQ_PROFILE=0
    source "$root/tools/formal/rocq-env.sh"
    printf 'Definition one : nat := 1.\n' > One.v
    printf 'From CppL Require Import One.\nLemma one_ok : one = 1. Proof. reflexivity. Qed.\n' > Check.v
    printf 'From CppL Require Import Check.\nPrint Assumptions one_ok.\n' > Audit.v
    bash "$runner" all One Check Audit
    grep -qx 'Closed under the global context' Audit.out
    expect_count compiled 3
    bash "$runner" all One Check Audit
    # Non-opam layouts are intentionally not cached.
    if awk -F '\t' '$2=="local" { hit=1 } END { exit !hit }' coq-timing.tsv; then
        expect_count local 3
    else
        expect_count compiled 3
    fi
    echo 'Real Rocq smoke: PASS'
else
    echo 'Real Rocq smoke: SKIPPED (rocq unavailable; test double is not a proof audit)'
fi
