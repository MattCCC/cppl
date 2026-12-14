#!/usr/bin/env bash
# A transport must not acquire logical authority or another canonical parser.
set -euo pipefail
root=$1
src="$root/tools/cppl-coq-replay"
grep -q 'artifact::read_evidence' "$src/main.cpp"
if grep -nE '(kernel::check\(|\.define\(|artifact::recheck\(|#include ["<]cppl/(frontend|driver|obligations|automation|clang)/)' "$src"/*.cpp; then
    echo 'reference transport calls a native proof producer or checker' >&2; exit 1
fi
for row in 'Type::node)> == 4' 'Term::node)> == 8' 'Proposition::node)> == 7' \
    'ArithmeticCertificate::node)> == 3' 'ProofTerm::node)> == 19'; do
    grep -Fq "$row" "$src/wire.cpp" || { echo "missing exhaustive AST guard: $row" >&2; exit 1; }
done
grep -q '^Extraction "cppl_checker.ml" replay_run' "$root/tools/formal/ExtractReplay.v"
printf '%s\n' 'M5/M6 transport boundary verified'
model=$(sed -n 's/^Definition replay_kernel_version : string := "\([^"]*\)"%string\.$/\1/p' \
    "$root/formal/rocq/EvidenceReplay.v")
if [[ -f "$root/kernel/include/cppl/kernel/version.hpp" ]]; then
    native=$(sed -n 's/.*kKernelVersion = "\([^"]*\)".*/\1/p' "$root/kernel/include/cppl/kernel/version.hpp")
    [[ -n "$model" && "$native" == "$model" ]] || { echo 'M5/M6 kernel version drift' >&2; exit 1; }
fi
