#!/usr/bin/env bash
# Schedule the complete, validated local Coq dependency graph. Run from the
# build directory, with copied/generated sources, not in formal/rocq.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
if (( $# < 2 )); then echo 'usage: rocq-build.sh <all|module_NAME> <modules...>' >&2; exit 2; fi
target=$1; shift
modules=("$@")
for m in "${modules[@]}"; do
    [[ $m =~ ^[A-Za-z][A-Za-z0-9_]*$ && -f $m.v ]] || { echo "invalid Coq module: $m" >&2; exit 2; }
done
case "$target" in all) ;; module_*)
    found=0
    for m in "${modules[@]}"; do [[ $target != "module_$m" ]] || found=1; done
    (( found )) || { echo "unknown Coq module: ${target#module_}" >&2; exit 2; } ;;
    *) echo "invalid Coq build target: $target" >&2; exit 2 ;;
esac
jobs=${CPPL_COQ_JOBS:-${CPPL_FORMAL_JOBS:-}}
if [[ -z $jobs ]]; then
    jobs=$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1)
    [[ $jobs =~ ^[1-9][0-9]*$ ]] || jobs=1
    if (( jobs > 8 )); then jobs=8; fi
fi
[[ $jobs =~ ^[1-9][0-9]*$ ]] || { echo 'CPPL_COQ_JOBS must be a positive integer' >&2; exit 2; }
keep_going=${CPPL_COQ_KEEP_GOING:-0}
case "$keep_going" in 0|1) ;; *) echo 'invalid Coq keep-going setting' >&2; exit 2;; esac
export CPPL_COQ_BUILD_PROFILE=${CPPL_COQ_PROFILE:-0}
export CPPL_COQ_BUILD_CLEAN=${CPPL_COQ_CLEAN:-0}
case "$CPPL_COQ_BUILD_PROFILE:$CPPL_COQ_BUILD_CLEAN" in 0:0|0:1|1:0|1:1) ;; *) echo 'invalid Coq profile/clean setting' >&2; exit 2;; esac
# Always use full coqc; .vos/.vok are never accepted as compiled proofs.
if [[ -z ${COQC:-} || -z ${COQDEP:-} ]]; then
    root=$(cd "$here/../.." && pwd)
    source "$here/rocq-env.sh"
fi
export CPPL_COQ_BUILD_COQC=$COQC
coqdep=$COQDEP
make_bin=${CPPL_COQ_MAKE:-make}
for executable in "$CPPL_COQ_BUILD_COQC" "$coqdep" "$make_bin"; do
    command -v "$executable" >/dev/null || { echo "missing tool: $executable" >&2; exit 1; }
done
if command -v sha256sum >/dev/null 2>&1; then
    export CPPL_COQ_BUILD_HASH=sha256sum
elif command -v shasum >/dev/null 2>&1; then
    export CPPL_COQ_BUILD_HASH=shasum
else
    echo 'sha256sum or shasum required' >&2; exit 1
fi
# Same helper for key and artifact checks, including macOS.
source "$here/rocq-build-hash.sh"
export CPPL_COQ_BUILD_WORKER="$here/rocq-build-module.sh"
export CPPL_COQ_BUILD_CACHE=''
if [[ -n ${CPPL_COQ_CACHE_DIR:-} && $CPPL_COQ_BUILD_CLEAN == 0 ]]; then
    mkdir -p "$CPPL_COQ_CACHE_DIR"
    export CPPL_COQ_BUILD_CACHE
    CPPL_COQ_BUILD_CACHE=$(cd "$CPPL_COQ_CACHE_DIR" && pwd)
fi
# Make the dependency graph before compiling anything. Coqdep can warn about a
# missing import without failing; never let stale objects satisfy that import.
sources=()
for m in "${modules[@]}"; do sources+=("$m.v"); done
"$coqdep" -Q . CppL "${sources[@]}" > depends.txt 2> coqdep.err || { cat coqdep.err >&2; exit 1; }
if [[ -s coqdep.err ]]; then cat coqdep.err >&2; exit 1; fi
printf '%s\n' "${modules[@]}" > .coq-modules
# Fingerprint the installed toolchain and its standard libraries, not merely
# the reported version. A trusted local cache is an optimization, not an
# independently authenticated proof artifact. External loadpaths disable
# caching: their resolution and plugin contents are not pinned here.
coqbin=$(command -v "$CPPL_COQ_BUILD_COQC")
depbin=$(command -v "$coqdep")
"$coqbin" --version > .coq-toolchain
"$coqbin" -config >> .coq-toolchain
coqlib=$("$coqbin" -where)
[[ -d $coqlib ]] || { echo "Rocq library not found: $coqlib" >&2; exit 1; }
corelib=$(sed -n 's/^\(ROCQRUNTIMELIB\|ROCQCORELIB\|COQCORELIB\)=//p' .coq-toolchain | head -n 1)
# Rocq 9.3 emits the installed worker as a dependency of each proof.
# Resolve it from the compiler configuration, not from the dependency file.
rocq_worker=""
rocq_worker_raw=""
if [[ -n $corelib && -f $corelib/rocqworker && -x $corelib/rocqworker ]]; then
    rocq_worker_raw="${corelib%/}/rocqworker"
    rocq_worker="$(cd "$corelib" && pwd -P)/rocqworker"
fi
CPPL_ROCQ_GRAPH_WORKER="$rocq_worker" CPPL_ROCQ_GRAPH_WORKER_RAW="$rocq_worker_raw" \
    awk -f "$here/rocq-build-graph.awk" .coq-modules depends.txt > .rocq-build.mk
# Rocq's prelude, runtime plugins and Stdlib are separate packages. The
# wrapper hash alone says nothing about the actual executable or libraries.
# For a known opam layout fingerprint the complete installed library tree.
libs=("$coqlib" "$corelib")
rocqbindir=''
if [[ -n ${ROCQ:-} ]]; then
    rocqbindir=$(cd "$(dirname "$ROCQ")" && pwd -P)
    prefixlib="$rocqbindir/../lib"
    if [[ -d $prefixlib && -d $rocqbindir/../.opam-switch ]]; then
        prefixlib=$(cd "$prefixlib" && pwd -P)
        libs=("$prefixlib")
        # If an installation reports a library elsewhere, include it too.
        for lib in "$coqlib" "$corelib"; do
            [[ -n $lib && -d $lib ]] || continue
            lib=$(cd "$lib" && pwd -P)
            if [[ $lib != "$prefixlib" && $lib != "$prefixlib/"* ]]; then libs+=("$lib"); fi
        done
    else
        # Unknown package layout: compile normally but do not assume that
        # every loaded plugin/Stdlib object has been fingerprinted.
        export CPPL_COQ_BUILD_CLEAN=1 CPPL_COQ_BUILD_CACHE=''
        echo 'Non-opam Rocq layout: rebuilding without proof-object cache.'
    fi
    if [[ $coqbin != "$here/rocq-compile.sh" || $depbin != "$here/rocq-dep.sh" ]]; then
        export CPPL_COQ_BUILD_CLEAN=1 CPPL_COQ_BUILD_CACHE=''
        echo 'External compiler/dependency override: rebuilding without cache.'
    fi
fi
{
    printf '%s\n' 'cppl-rocq-cache-v4' '-q -Q . CppL' "profile=$CPPL_COQ_BUILD_PROFILE" "$(uname -s) $(uname -m)" "$coqbin" "$depbin" "$coqlib" "$corelib"
    if [[ -n ${ROCQ:-} ]]; then
        printf 'rocq-path %s\n' "$ROCQ"
        printf 'rocq '; coq_hash_file "$ROCQ"
        # Include the runtime's command executables (rocq may dispatch).
        for exe in "$rocqbindir"/rocq*; do
            if [[ -f $exe && -x $exe ]]; then printf '%s ' "$exe"; coq_hash_file "$exe"; fi
        done
        printf 'version-pins '; coq_hash_file "$here/rocq-versions.sh"
        printf 'toolchain-resolver '; coq_hash_file "$here/rocq-env.sh"
    fi
    if [[ -n $rocq_worker ]]; then
        printf 'rocqworker %s ' "$rocq_worker"; coq_hash_file "$rocq_worker"
    fi
    printf 'coqc '; coq_hash_file "$coqbin"
    printf 'bounded=%s\n' "${CPPL_COQ_BOUNDED:-0}"
    printf 'coqdep '; coq_hash_file "$depbin"
    printf 'worker '; coq_hash_file "$CPPL_COQ_BUILD_WORKER"
    printf 'driver '; coq_hash_file "$here/rocq-build.sh"
    printf 'hash-helper '; coq_hash_file "$here/rocq-build-hash.sh"
    printf 'graph '; coq_hash_file "$here/rocq-build-graph.awk"
    printf 'ROCQPATH=%s\nROCQLIB=%s\nROCQCORELIB=%s\nROCQRUNTIMELIB=%s\nROCQINIT=%s\n' "${ROCQPATH:-}" "${ROCQLIB:-}" "${ROCQCORELIB:-}" "${ROCQRUNTIMELIB:-}" "${ROCQINIT:-}"
    printf 'COQPATH=%s\nCOQLIB=%s\nCOQCORELIB=%s\nOCAMLPATH=%s\nCOQINIT=%s\n' "${COQPATH:-}" "${COQLIB:-}" "${COQCORELIB:-}" "${OCAMLPATH:-}" "${COQINIT:-}"
} > .coq-fingerprint.tmp
# Hash file contents in batches, preserving paths and a deterministic order.
# Separate from the metadata above so failure from find/hash is propagated.
for lib in "${libs[@]}"; do
    [[ -n $lib && -d $lib ]] || continue
    if [[ $CPPL_COQ_BUILD_HASH == sha256sum ]]; then
        find -L "$lib" -type f \( -name '*.vo' -o -name '*.vos' -o -name '*.vok' -o -name '*.cmxs' -o -name '*.cma' -o -name '*.cmo' -o -name '*.cmxa' -o -name '*.cmx' -o -name 'META' -o -name 'META.*' -o -name '*.cmi' -o -name '*.so' \) -exec sha256sum {} + | sort >> .coq-fingerprint.tmp
    else
        find -L "$lib" -type f \( -name '*.vo' -o -name '*.vos' -o -name '*.vok' -o -name '*.cmxs' -o -name '*.cma' -o -name '*.cmo' -o -name '*.cmxa' -o -name '*.cmx' -o -name 'META' -o -name 'META.*' -o -name '*.cmi' -o -name '*.so' \) -exec shasum -a 256 {} + | sort >> .coq-fingerprint.tmp
    fi
done
cat .coq-toolchain >> .coq-fingerprint.tmp
mv .coq-fingerprint.tmp .coq-fingerprint
export CPPL_COQ_BUILD_FINGERPRINT
CPPL_COQ_BUILD_FINGERPRINT=$(coq_hash_file .coq-fingerprint)
if [[ -n ${COQPATH:-}${COQLIB:-}${COQCORELIB:-}${ROCQPATH:-}${ROCQLIB:-}${ROCQCORELIB:-}${ROCQRUNTIMELIB:-}${ROCQINIT:-}${OCAMLPATH:-}${COQINIT:-}${LD_LIBRARY_PATH:-}${DYLD_LIBRARY_PATH:-}${CAML_LD_LIBRARY_PATH:-}${XDG_DATA_HOME:-}${XDG_DATA_DIRS:-} ||
      ( -n ${ROCQ:-} && -n ${HOME:-} && ( -d $HOME/.local/share/coq || -d $HOME/.local/share/rocq ) ) ]]; then

    export CPPL_COQ_BUILD_CLEAN=1 CPPL_COQ_BUILD_CACHE=''
    echo 'External Rocq/OCaml loadpath: rebuilding without cache.'
fi
# Do not inherit -n/-i/-k or a parent make's jobserver from an outer build.
# The explicit pool bounds concurrent coqc processes and starts each dependent
# as soon as its own imports finish, rather than at the end of a whole round.
rm -f -- .coq-visited.*
make_flags=(--no-print-directory -rR -j "$jobs")
if [[ $keep_going == 1 ]]; then make_flags+=(-k); fi
build_status=0
(
    unset MAKEFLAGS MFLAGS MAKEOVERRIDES GNUMAKEFLAGS MAKEFILES
    "$make_bin" "${make_flags[@]}" -f .rocq-build.mk "$target"
) || build_status=$?
# Timing rows are written only for modules visited by this invocation.
{
    printf 'seconds\tstatus\tmodule\n'
    for m in "${modules[@]}"; do
        if [[ -f .coq-visited.$m ]]; then cat ".coq-visited.$m"; fi
    done | sort -t $'\t' -k1,1nr -k3,3
} > coq-timing.tsv
awk -F '\t' 'NR>1 { count[$2]++ } END { printf "Rocq DAG: %d compiled, %d local hits, %d shared hits, %d failed\n", count["compiled"], count["local"], count["shared"], count["failed"] }' coq-timing.tsv
if [[ $CPPL_COQ_BUILD_PROFILE == 1 ]]; then
    # coqc -time reports character ranges and elapsed seconds in each .out.
    # Keep raw output and collect a sortable view without changing proof tactics.
    {
        printf 'seconds\tmodule\tcommand\n'
        for m in "${modules[@]}"; do
            [[ -f .coq-visited.$m ]] || continue
            awk -v m="$m" '/^Chars [0-9]+ - [0-9]+ / { for (i=5;i<=NF;i++) if ($i=="secs" && $(i-1) ~ /^[0-9]+([.][0-9]*)?$/) { printf "%s\t%s\t%s\n", $(i-1), m, $0; break } }' "$m.out" "$m.err"
        done | sort -t $'\t' -k1,1nr
    } > coq-command-timing.tsv
    echo "Profile: $PWD/coq-timing.tsv and $PWD/coq-command-timing.tsv"
fi
exit "$build_status"
