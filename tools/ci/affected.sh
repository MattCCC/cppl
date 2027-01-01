#!/usr/bin/env bash
#
# Developer fast tiers (docs/CI.md, "Fast tiers"): build and check only what
# the change since BASE_REF can affect.
#
#   tools/ci/affected.sh fast       # make ci-fast: after each change
#   tools/ci/affected.sh affected   # make ci-affected: after finishing a module
#
# Nothing here replaces a gate. `make check`, `make ci`, `make coq`,
# `make ci-native-kernel` and `make ci-formal` still run in full before
# integration and release; this script only picks a subset of them to run
# early. Every selection is read from what the tools already record:
#
#   - git: the changed files, against BASE_REF (default as `lint-changed`:
#     the merge base with the upstream, else with main) plus the work tree
#     and untracked files. FILES="a b" names them instead.
#   - Ninja: the build graph (`ninja -t query`) and the header dependencies
#     the compiler reported (`ninja -t deps`) give every build output a
#     changed file reaches. Only those are rebuilt, in the existing tree,
#     through ccache where CMake found it. Nothing is cleaned.
#   - CTest: a test is selected when its command or environment names a
#     changed file or a rebuilt output, or a source file in its command names
#     a changed file; `affected` also takes a changed file under a directory
#     the command names. Tests that failed last time (LastTestsFailed.log) are
#     selected again, and CTest's own scheduling starts them first.
#   - Rocq: the dependency graph `rocq dep` wrote for the last Rocq build
#     gives the modules that import a changed one. Their dependency closures
#     are compiled through tools/formal/check.sh, whose content-addressed keys
#     leave every module with unchanged source and dependencies alone.
#   - Rocq quick tier: `rocq makefile` and Rocq's -vos/-vok compilation in a
#     directory of its own, before any full .vo build (quick() below).
#   - Native kernel gates (`affected` only): rerun when the diff touches the
#     kernel, the Native* model or the native tools, and the tree digest of
#     tools/formal/native_tree.sh differs from the one their last passing
#     evidence records.
#
# SCOPE=cxx|formal|all (default all) restricts the run to the C++ or the Rocq
# side, so the Rocq side can run where the pinned toolchain is installed.
# DRY_RUN=1 prints the selection without building or running anything.
# BUILD_DIR, JOBS, CPPL_COQ_BUILD_DIR, CPPL_COQ_JOBS and CPPL_COQ_CACHE_DIR are
# those of `make build`, `make test` and `make coq`, which the Makefile passes.

set -euo pipefail
export LC_ALL=C

tier=${1:-}
case "$tier" in fast|affected) ;; *) echo 'usage: tools/ci/affected.sh fast|affected' >&2; exit 2 ;; esac
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root"

build=${BUILD_DIR:-build/dev}
scope=${SCOPE:-all}
case "$scope" in cxx|formal|all) ;; *) echo 'SCOPE must be cxx, formal or all' >&2; exit 2 ;; esac
dry=${DRY_RUN:-0}
jobs=${JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1)}
coq_out=${CPPL_COQ_BUILD_DIR:-build/formal}

started=$(date +%s)
mkdir -p "$build"
build=$(cd "$build" && pwd)
work="$build/ci-$tier"
mkdir -p "$work"

# --- Changed files -----------------------------------------------------------
if [ -n "${FILES:-}" ]; then
    base="FILES"
    printf '%s\n' $FILES | sort -u > "$work/changed"
else
    base="${BASE_REF:-$(git merge-base HEAD '@{upstream}' 2>/dev/null || git merge-base HEAD origin/main 2>/dev/null ||
        git merge-base HEAD main 2>/dev/null || echo HEAD)}"
    { git diff --name-only "$base"; git ls-files --others --exclude-standard; } | sort -u > "$work/changed"
fi
sed "s|^|$root/|" "$work/changed" > "$work/changed.abs"
echo "ci-$tier: $(wc -l < "$work/changed") changed file(s) vs $base"

status=0
summary=()

# --- C++: affected build outputs and tests -----------------------------------
cxx() {
    [ -f "$build/build.ninja" ] || {
        echo "ci-$tier needs a configured Ninja build tree in $build (run make configure)" >&2; return 1; }
    local ninja
    ninja=$(sed -n 's/^CMAKE_MAKE_PROGRAM:[A-Z]*=//p' "$build/CMakeCache.txt")
    # Bring the manifest up to date first: a new source or CMake change.
    if [ "$dry" != 1 ]; then cmake --build "$build" --target build.ninja > /dev/null; fi

    # Every node Ninja knows, absolute, with its spelling and rule.
    (cd "$build" && "$ninja" -t targets all) |
        awk -v b="$build/" '{ r=$NF; sub(/: [^ ]*$/, ""); print ($0 ~ /^\// ? $0 : b $0) "\t" $0 "\t" r }' |
        sort -u > "$work/outputs.tsv"
    # Older Ninja escapes paths and omits inputs used only by phony
    # targets such as tests/all. Traverse the raw edges in that case.
    (cd "$build" && case $("$ninja" -t inputs -h 2>&1) in
        *--no-shell-escape*) "$ninja" -t inputs -E all ;;
        *)
            cut -f2 "$work/outputs.tsv" | tr '\n' '\0' | xargs -0 "$ninja" -t query | awk '
                /^[^ ]/ { target = $0; sub(/:$/, "", target); reading = 0; next }
                /^  input: / { reading = 1; next }
                /^  [^ ]/ { reading = 0 }
                reading && /^    / { sub(/^    (\|\|? )?/, ""); edge[target, ++count[target]] = $0 }
                END {
                    if (!("all" in count)) exit 1
                    queue[1] = "all"; last = 1
                    for (i = 1; i <= last; ++i) {
                        node = queue[i]
                        for (j = 1; j <= count[node]; ++j) {
                            dep = edge[node, j]
                            if (!seen[dep]++) { print dep; queue[++last] = dep }
                        }
                    }
                }' ;;
    esac) |
        awk -v b="$build/" '{ print ($0 ~ /^\// ? $0 : b $0) "\t" $0 }' | sort -u > "$work/inputs-all.tsv"
    # Header dependencies as the compiler reported them: dependency, then user.
    (cd "$build" && "$ninja" -t deps) | awk -v b="$build/" '
        function abs(p) { return p ~ /^\// ? p : b p }
        /^[^ ].*: #deps/ { t = $0; sub(/: #deps.*/, "", t); t = abs(t); next }
        /^    / && t != "" { sub(/^ +/, ""); print abs($0) "\t" t }' | sort -u > "$work/deps.tsv"
    cut -f1,2 "$work/outputs.tsv" "$work/inputs-all.tsv" | sort -u > "$work/spell.tsv"

    # Breadth-first over the build graph from the changed files.
    cp "$work/changed.abs" "$work/frontier"
    sort -u "$work/changed.abs" > "$work/reached"
    while [ -s "$work/frontier" ]; do
        awk -F '\t' 'NR==FNR { f[$1]; next } ($1 in f) { print $2 }' "$work/frontier" "$work/spell.tsv" > "$work/query"
        {
            if [ -s "$work/query" ]; then
                (cd "$build" && tr '\n' '\0' < "$work/query" | xargs -0 "$ninja" -t query) | awk -v b="$build/" '
                    /^  outputs:/ { o = 1; next }
                    /^  [^ ]/ || /^[^ ]/ { o = 0 }
                    o && /^    / { sub(/^ +/, ""); print ($0 ~ /^\// ? $0 : b $0) }'
            fi
            awk -F '\t' 'NR==FNR { f[$1]; next } ($1 in f) { print $2 }' "$work/frontier" "$work/deps.tsv"
        } | sort -u | comm -23 - "$work/reached" > "$work/next"
        mv "$work/next" "$work/frontier"
        sort -u "$work/reached" "$work/frontier" -o "$work/reached"
    done

    # Tests, as CTest lists them: name, then each command and environment word.
    (cd "$build" && ctest -N -V) | awk '
        /^[0-9]+: Test command: / {
            n = $1; sub(/:$/, "", n); rest = $0; sub(/^[0-9]+: Test command: /, "", rest)
            split(rest, first, " "); words[n] = first[1]
            while (match(rest, /"[^"]*"/)) {
                words[n] = words[n] "\n" substr(rest, RSTART + 1, RLENGTH - 2)
                rest = substr(rest, RSTART + RLENGTH)
            }
            next
        }
        /^[0-9]+:  [A-Za-z_][A-Za-z0-9_]*=/ {
            n = $1; sub(/:$/, "", n); v = $0; sub(/^[0-9]+:  [A-Za-z_][A-Za-z0-9_]*=/, "", v)
            words[n] = words[n] "\n" v; k = split(v, parts, ":")
            if (k > 1) for (i = 1; i <= k; i++) words[n] = words[n] "\n" parts[i]
            next
        }
        /^  Test +#[0-9]+: / {
            n = $2; sub(/^#/, "", n); sub(/:$/, "", n); name = $3
            k = split(words[n], w, "\n")
            for (i = 1; i <= k; i++) if (w[i] != "") print name "\t" w[i]
        }' | sort -u > "$work/test-words.tsv"

    # The source-tree files test commands name, and which mention a changed
    # file by its name (a helper the script sources, a fixture it reads).
    awk -F '\t' -v r="$root/" -v b="$build/" 'index($2, r) == 1 && index($2, b) != 1 { print $2 }' \
        "$work/test-words.tsv" | sort -u | while read -r f; do if [ -f "$f" ]; then printf '%s\n' "$f"; fi; done > "$work/scripts"
    awk -F/ '{ print $NF }' "$work/changed" | sort -u > "$work/names"
    : > "$work/mentions"
    if [ -s "$work/names" ] && [ -s "$work/scripts" ]; then
        tr '\n' '\0' < "$work/scripts" | xargs -0 grep -l -F -f "$work/names" > "$work/mentions" || true
    fi

    awk -F '\t' -v tier="$tier" '
        FILENAME == ARGV[1] { reach[$1]; next }
        FILENAME == ARGV[2] { changed[$1]; next }
        FILENAME == ARGV[3] { mention[$1]; next }
        {
            if (($2 in reach) || ($2 in mention)) { print $1; next }
            if (tier == "affected") for (c in changed) if (index(c, $2 "/") == 1) { print $1; next }
        }' "$work/reached" "$work/changed.abs" "$work/mentions" "$work/test-words.tsv" > "$work/tests.selected"
    local failed="$build/Testing/Temporary/LastTestsFailed.log"
    if [ -f "$failed" ]; then
        sed -n 's/^[0-9]*://p' "$failed" > "$work/tests.failed"
    else
        : > "$work/tests.failed"
    fi
    cut -f1 "$work/test-words.tsv" | sort -u > "$work/tests.known"
    sort -u "$work/tests.selected" "$work/tests.failed" | comm -12 - "$work/tests.known" > "$work/tests"

    # Build what the change reaches and what the selected tests run, nothing else:
    # real outputs of the default build, not phony names or CMake reruns.
    awk -F '\t' 'NR==FNR { t[$1]; next } ($1 in t) { print $2 }' "$work/tests" "$work/test-words.tsv" |
        sort -u > "$work/test-paths"
    awk -F '\t' '
        FILENAME == ARGV[1] { want[$1]; next }
        FILENAME == ARGV[2] { all[$1]; next }
        ($1 in want) && ($1 in all) && $3 != "phony" && $3 !~ /^RERUN_CMAKE/ { print $2 }' \
        <(sort -u "$work/reached" "$work/test-paths") "$work/inputs-all.tsv" "$work/outputs.tsv" |
        sort -u > "$work/targets"

    # Changed files neither the build graph nor a test command names: what the
    # full gates alone cover (documentation, CMake, a file a test finds itself).
    awk -F '\t' -v r="$root/" '
        FILENAME == ARGV[1] { known[$1]; next }
        FILENAME == ARGV[2] { known[$1]; next }
        FILENAME == ARGV[3] { known[$2]; dir[$2 "/"]; next }
        {
            if ($1 in known || substr($1, length(r) + 1) ~ /^formal\/rocq\/.*\.v$/) next
            for (d in dir) if (index($1, d) == 1) next
            print substr($1, length(r) + 1)
        }' "$work/spell.tsv" "$work/deps.tsv" "$work/test-words.tsv" "$work/changed.abs" > "$work/unmapped"

    echo "C++: $(wc -l < "$work/targets") build output(s), $(wc -l < "$work/tests") test(s) selected" \
        "($(wc -l < "$work/tests.failed") failed last run)"
    if [ -s "$work/unmapped" ]; then
        echo 'Not in the build graph or any test command (left to the full gates):'
        sed 's/^/  /' "$work/unmapped"
    fi
    if [ "$dry" = 1 ]; then
        sed 's/^/  test /' "$work/tests"
        return 0
    fi
    if [ -s "$work/targets" ]; then
        tr '\n' '\0' < "$work/targets" | xargs -0 cmake --build "$build" --parallel "$jobs" --target
    fi
    if [ -s "$work/tests" ]; then
        bash tests/support/bounded.sh ctest --test-dir "$build" --output-on-failure \
            --tests-from-file "$work/tests" \
            --resource-spec-file "$build/test-resources.json" --parallel "$jobs"
    fi
}

# --- Rocq quick tier: -vos for the affected modules, -vok for the changed ----
# Rocq's own quick compilation, driven by the Makefile `rocq makefile` writes:
# `X.vos` elaborates X and its imports but skips every opaque (Qed) proof body,
# and `X.vok` then checks the bodies of X alone against the .vos of its imports.
# It runs in a directory of its own, so no .vos ever reaches the objects the
# gates read: check.sh and the formal CI build full .vo, unchanged, and only
# they establish that a proof is checked.
quick() {
    local dir=${CPPL_COQ_QUICK_DIR:-build/formal-quick} f m targets=()
    mkdir -p "$dir"
    # Sources by content, so make sees an unchanged file as unchanged. The
    # modules check.sh generates come from its last build in COQ_BUILD_DIR.
    for f in formal/rocq/*.v; do
        cmp -s "$f" "$dir/${f##*/}" || cp "$f" "$dir/${f##*/}"
    done
    for f in "$coq_out"/*.v; do
        [ -f "$f" ] || continue
        [ -f "formal/rocq/${f##*/}" ] && continue
        cmp -s "$f" "$dir/${f##*/}" || cp "$f" "$dir/${f##*/}"
    done
    (
        cd "$dir"
        . "$root/tools/formal/rocq-env.sh"
        { echo '-Q . CppL'; ls ./*.v | sed 's|^\./||'; } > _CoqProject.next
        if ! cmp -s _CoqProject.next _CoqProject || [ ! -f Makefile.rocq ]; then
            mv _CoqProject.next _CoqProject
            "$ROCQ" makefile --no-rocq-package-warning -f _CoqProject -o Makefile.rocq
        fi
    )
    if grep -q '^all' "$work/modules.affected"; then
        targets=(vos)
    else
        for m in $(awk -F '\t' '$1 == "sink" { print $2 }' "$work/modules.affected"); do targets+=("$m.vos"); done
    fi
    for m in $(cat "$work/modules.changed"); do
        if [ -f "formal/rocq/$m.v" ]; then targets+=("$m.vok"); fi
    done
    echo "Rocq quick tier (-vos, then -vok of the changed modules): ${targets[*]}"
    make --no-print-directory -C "$dir" -f Makefile.rocq -j "${CPPL_COQ_JOBS:-4}" "${targets[@]}"
    echo 'Rocq quick tier passed: opaque proofs of unchanged modules were not checked (-vos).'
}

# --- Rocq: changed modules and the modules that import them ------------------
formal() {
    sed -n 's|^formal/rocq/\([A-Za-z][A-Za-z0-9_]*\)\.v$|\1|p' "$work/changed" > "$work/modules.changed"
    local graph="$coq_out/depends.txt"
    if [ -f "$graph" ]; then
        # Modules check.sh generates have no source under formal/rocq. Their
        # inputs are the kernel, its edge tables and the formal tools; on such
        # a change they are rebuilt, and their keys decide whether anything changed.
        if grep -q -E '^(kernel/|tests/kernel/|tools/formal/)' "$work/changed"; then
            sed -n 's/^\([A-Za-z][A-Za-z0-9_]*\)\.vo .*/\1/p' "$graph" | while read -r m; do
                [ -f "formal/rocq/$m.v" ] || printf '%s\n' "$m"
            done >> "$work/modules.changed"
        fi
        awk -v seeds="$work/modules.changed" '
            /^[A-Za-z][A-Za-z0-9_]*\.vo .*:/ {
                m = $1; sub(/\.vo$/, "", m); line = $0; sub(/^[^:]*:/, "", line)
                n = split(line, w, /[ \t]+/)
                for (i = 1; i <= n; i++) if (w[i] ~ /\.vo$/) { d = w[i]; sub(/\.vo$/, "", d); users[d] = users[d] " " m; used[d] }
                known[m]
            }
            END {
                while ((getline s < seeds) > 0) if (s != "") { hit[s]; queue[++q] = s }
                for (h = 1; h <= q; h++) {
                    k = split(users[queue[h]], u, " ")
                    for (i = 1; i <= k; i++) if (!(u[i] in hit)) { hit[u[i]]; queue[++q] = u[i] }
                }
                # Compile the affected modules no other affected module imports;
                # each brings its own dependency closure with it.
                for (m in hit) {
                    sink = 1; k = split(users[m], u, " ")
                    for (i = 1; i <= k; i++) if (u[i] in hit) sink = 0
                    print (sink ? "sink" : "inner") "\t" m
                }
            }' "$graph" | sort > "$work/modules.affected"
    elif [ -s "$work/modules.changed" ]; then
        # No dependency graph yet: the first build makes one.
        printf 'all\t*\n' > "$work/modules.affected"
    else
        : > "$work/modules.affected"
    fi
    local count
    count=$(wc -l < "$work/modules.affected")

    local native=0
    # The native kernel gates check the kernel sources against the Native* model
    # with their own probes and tools; a diff that touches none of them leaves
    # their result as it was, whatever evidence there is. Their full inputs are
    # what tools/formal/native_tree.sh digests.
    if [ "$tier" = affected ] && grep -q -E \
        '^(kernel/(src|include)/|formal/rocq/Native|tests/formal/|tests/kernel/check_edges\.tsv$|tools/formal/(native|verify_native|test_native|capture_native|check_native))' \
        "$work/changed"; then
        local tree evidence
        tree=$(bash tools/formal/native_tree.sh)
        for evidence in "${CPPL_NATIVE_SEMANTICS_DIR:-build/formal-native-semantics}/semantics-passed" \
            "${CPPL_NATIVE_OBLIGATIONS_DIR:-build/formal-native-obligations}/obligations-passed"; do
            if [ ! -f "$evidence" ] || [ "$(sed -n 's/^tree\t//p' "$evidence")" != "$tree" ]; then native=1; fi
        done
    fi

    echo "Rocq: $count affected module(s), sinks: $(awk -F '\t' '$1 != "inner" { printf " %s", $2 }' "$work/modules.affected")"
    if [ "$tier" = affected ]; then
        if [ "$native" = 1 ]; then echo 'Native kernel gates: affected (no passing evidence for this tree)'
        else echo 'Native kernel gates: not affected, or their evidence holds for this tree'; fi
    fi
    if [ "$count" = 0 ] && [ "$native" = 0 ]; then return 0; fi
    if [ "$dry" = 1 ]; then return 0; fi
    if ! command -v "${ROCQ:-rocq}" > /dev/null 2>&1; then
        echo "Rocq is not installed here: run SCOPE=formal where the pinned toolchain is" \
            "(docs/CI.md, Rocq toolchain), or SCOPE=cxx to check the C++ side only." >&2
        return 1
    fi
    if [ "$count" != 0 ]; then quick; fi
    if [ "$count" != 0 ] && [ "$tier" = affected ]; then
        if grep -q '^all' "$work/modules.affected" ||
            { [ "$tier" = affected ] && grep -q -x -F "sink"$'\t'"Audit" "$work/modules.affected"; }; then
            # No graph yet, or the audit itself is affected: the incremental
            # build of every module and the assumption audit, as `make coq`.
            sh tools/formal/check.sh "$coq_out"
        else
            local m
            for m in $(awk -F '\t' '$1 == "sink" { print $2 }' "$work/modules.affected"); do
                sh tools/formal/check.sh "$coq_out" --module "$m"
            done
        fi
    fi
    if [ "$native" = 1 ]; then bash tools/formal/verify_native_kernel.sh; fi
}

# Each side runs in a subshell of its own under `set -e`, so the first failing
# step stops that side, and the other side still runs and reports.
side() {
    local name=$1 rc
    set +e
    (set -e; "$2")
    rc=$?
    set -e
    if [ "$rc" = 0 ]; then summary+=("$name: passed"); else status=1; summary+=("$name: FAILED"); fi
}
if [ "$scope" != formal ]; then side C++ cxx; fi
if [ "$scope" != cxx ]; then side Rocq formal; fi
if [ "$dry" = 1 ]; then summary=('dry run: nothing built or run'); fi
printf 'ci-%s (%ss): %s\n' "$tier" "$(( $(date +%s) - started ))" "$(IFS=';'; echo "${summary[*]}" | sed 's/;/; /g')"
echo "ci-$tier selects by the diff; it replaces no gate (docs/CI.md, Fast tiers)."
exit "$status"
