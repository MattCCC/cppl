# Shared extraction and link steps. The caller owns model compilation,
# output invalidation and locks. Each extractor runs in its own directory.
extract_replay() (
    set -eu
    work=$1 output=$2
    cp "$root/tools/formal/ReplayAudit.v" "$root/tools/formal/ExtractReplay.v" \
       "$root/tools/formal/replay_driver.ml" "$root/tools/formal/replay_limits.ml" "$work/"
    cd "$work"
    "$COQC" -q -Q "$work/model" CppL ReplayAudit.v > replay-audit.txt
    expected=$(grep -c '^Print Assumptions ' ReplayAudit.v)
    actual=$(grep -c '^Closed under the global context$' replay-audit.txt || true)
    [ "$actual" = "$expected" ] || { cat replay-audit.txt >&2; echo 'replay audit not closed' >&2; exit 1; }
    # Never use checked-in generated code.
    rm -f cppl_checker.ml cppl_checker.mli replay_arithmetic.ml replay_arithmetic.mli
    "$COQC" -q -Q "$work/model" CppL ExtractReplay.v
    headers=$("$find" ocamlc -where)
    "${CXX:-c++}" -std=c++17 -isystem "$headers" -c "$root/tools/formal/replay_stack.cpp" -o replay_stack.o
    "$find" ocamlopt -package zarith -linkpkg replay_arithmetic.mli replay_arithmetic.ml \
        replay_limits.ml cppl_checker.mli cppl_checker.ml replay_stack.o replay_driver.ml -o "$output.tmp"
    mv "$output.tmp" "$output"
    printf '%s\n' "M5: extracted checker built; $actual replay theorems audited"
)

extract_refinement() (
    set -eu
    work=$1 output=$2 model=$3
    cp "$root/tools/formal/ExtractRefinement.v" "$root/tools/formal/refinement_driver.ml" \
       "$root/tools/formal/replay_limits.ml" "$work/"
    cd "$work"
    rm -f cppl_refinement.ml cppl_refinement.mli replay_arithmetic.ml replay_arithmetic.mli
    "$COQC" -q -Q "$model" CppL ExtractRefinement.v
    "$find" ocamlopt -package zarith -linkpkg replay_arithmetic.mli replay_arithmetic.ml replay_limits.ml \
        cppl_refinement.mli cppl_refinement.ml refinement_driver.ml -o "$output.tmp"
    "$root/tools/formal/test-refinement-transport.sh" "$output.tmp"
    mv "$output.tmp" "$output"
)
