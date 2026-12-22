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
grep -q '^Extraction "cppl_checker.ml" replay_execution_run' "$root/tools/formal/ExtractReplay.v"
grep -Fq 'try replay_execution_one admitted entry' "$root/tools/formal/replay_driver.ml"
grep -Fq 'let context = try replay_execution_prepare' "$root/tools/formal/replay_driver.ml"
# Each direct compiler checking site must have an explicit accounting policy.
# Artifact replay checks each submitted proof. Its second checking site
# validates the closed statement P of an explicit assumption using P -> P.
# Only this implication is checked. The assumption stays TRUSTED and
# contributes no generated obligation (unit_evidence_test).
# Automation first checks a speculative candidate for the same obligation.
# The driver rechecks generated and standalone written proofs at publication.
# Both checks cover claims already counted by the inventory. The check in
# arithmetic.cpp only filters an induction candidate that evidence.cpp then
# checks. The resource gate observes logical checks before deciding whether
# to write them to the evidence that evidence_recheck.cpp checks again.
# The check in resource_meet_facts.cpp only chooses which facts a meet of a
# resource program keeps; each route then owes every kept fact, which the
# resource gate proves and observes as above.
# Law admission records the exact implication submitted for each imported
# candidate, including rejections. Accepted evidence is checked again by
# automation with the receiving obligation and its explicit premise list.
sites=$(cd "$root" && grep -R -nE --include='*.cpp' --include='*.hpp' 'kernel::check[[:space:]]*\(' compiler |
    cut -d: -f1 | LC_ALL=C sort | uniq -c | awk '{print $1, $2}')
expected=$(cat <<'SITES'
2 compiler/artifact/src/evidence_recheck.cpp
1 compiler/automation/src/arithmetic.cpp
2 compiler/automation/src/composition.cpp
2 compiler/automation/src/evidence.cpp
2 compiler/driver/src/evidence_io.cpp
1 compiler/driver/src/resource_gate.cpp
1 compiler/driver/src/resource_meet_facts.cpp
1 compiler/obligations/src/generate_cases.cpp
1 compiler/obligations/src/generate_written_proofs.cpp
1 compiler/obligations/src/law_evidence.cpp
SITES
)
if [[ $sites != "$expected" ]]; then
    printf 'Unreviewed native checking sites:\n%s\n' "$sites" >&2; exit 1
fi
# The derived library has exactly one formation check. It discards the
# acceptance of the universally closed identity A -> A. Only the enclosing
# membership obligation gets a verdict and evidence (kernel_definitions_test).
derived=$(cd "$root" && grep -R -hE --include='*.cpp' --include='*.hpp' \
    '(^|[^[:alnum:]_])check[[:space:]]*\(' kernel/derived | grep -vE '^[[:space:]]*//')
if [[ $derived != *'check(context, Proposition::implication(closed, closed), identity, {})'* ||
      $derived == *$'\n'* ]]; then
    printf 'Unreviewed derived checking sites:\n%s\n' "$derived" >&2; exit 1
fi
grep -Fq 'replay_capture.candidate(' "$root/compiler/automation/src/evidence.cpp"
grep -Fq 'observe_written_check(' "$root/compiler/obligations/src/generate_written_proofs.cpp"
grep -Fq 'observe_auxiliary_check(' "$root/compiler/driver/src/resource_gate.cpp"
grep -Fq 'observe_auxiliary_check("scoped premise"' "$root/compiler/obligations/src/generate_cases.cpp"
grep -Fq 'observe_auxiliary_check("automatic induction "' "$root/compiler/obligations/src/generate_cases.cpp"
grep -Fq 'observe_auxiliary_check(' "$root/compiler/obligations/src/law_evidence.cpp"
grep -Fq 'observe_auxiliary_check(' "$root/compiler/automation/src/composition.cpp"
printf '%s\n' 'M5/M6 transport boundary verified'
model=$(sed -n 's/^Definition replay_kernel_version : string := "\([^"]*\)"%string\.$/\1/p' \
    "$root/formal/rocq/EvidenceReplay.v")
if [[ -f "$root/kernel/include/cppl/kernel/version.hpp" ]]; then
    native=$(sed -n 's/.*kKernelVersion = "\([^"]*\)".*/\1/p' "$root/kernel/include/cppl/kernel/version.hpp")
    [[ -n "$model" && "$native" == "$model" ]] || { echo 'M5/M6 kernel version drift' >&2; exit 1; }
fi
