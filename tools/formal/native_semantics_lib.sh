#!/usr/bin/env bash
# Shared by verify_native_semantics.sh and test_native_semantics.sh: building
# the probe programs for the host compiler and for Rocq, and comparing both
# with the reference. Sourced with $root set; every function works in the
# directory it is given and takes the kernel and model sources from where it
# is told, so that a mutated copy runs through the same code as the real one.
export LC_ALL=C
semantics="$root/tests/formal/semantics"
source "$root/tools/formal/native_source_lib.sh"

semantic_suites=(arithmetic language kernel)
# NativeCxxInteger gives KChar the range -128 to 127. Some hosts default to
# unsigned plain char, including AArch64 GNU/Linux.
semantic_target=(-fsigned-char)
semantic_areas="arithmetic object-representation allocation pointer-validity lifetime copying moves destruction \
exceptions unwinding resource-exhaustion publication evaluation-order control-flow containers"
semantic_seed=${CPPL_SEMANTICS_SEED:-1}
semantic_samples=${CPPL_SEMANTICS_SAMPLES:-4}
semantic_jobs=${CPPL_SEMANTICS_JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1)}
[[ $semantic_jobs =~ ^[1-9][0-9]*$ ]] || { echo 'CPPL_SEMANTICS_JOBS must be a positive integer' >&2; return 1; }
if ((semantic_jobs > 8)) && [[ -z ${CPPL_SEMANTICS_JOBS:-} ]]; then semantic_jobs=8; fi
# The native driver accepts at most 256 workers.
[[ ${#semantic_jobs} -le 3 && $semantic_jobs -le 256 ]] ||
    { echo 'CPPL_SEMANTICS_JOBS exceeds the native driver limit of 256' >&2; return 1; }

semantic_error() { printf 'native semantics: %s\n' "$*" >&2; return 1; }
semantic_title() { printf '%s%s' "$(tr '[:lower:]' '[:upper:]' <<< "${1:0:1}")" "${1:1}"; }

# Wait for every process given and fail if one did.
semantic_wait() {
    local pid status=0
    for pid in "$@"; do wait "$pid" || status=1; done
    return "$status"
}

# Limit live compilers, including while building the reference. Reap
# the remaining children before propagating a failed compilation.
semantic_submit() {
    local -n pending=$1
    shift
    if ((${#pending[@]} >= semantic_jobs)); then
        if ! wait "${pending[0]}"; then
            semantic_wait "${pending[@]:1}" || true
            pending=()
            return 1
        fi
        pending=("${pending[@]:1}")
    fi
    "$@" &
    pending+=("$!")
}

# Bound the product of concurrent mutants and workers per mutant.
semantic_mutation_budget() {
    semantic_mutants=${CPPL_SEMANTICS_MUTANTS:-4}
    [[ $semantic_mutants =~ ^[1-9][0-9]*$ ]] ||
        { semantic_error 'CPPL_SEMANTICS_MUTANTS must be a positive integer'; return 1; }
    if ((${#semantic_mutants} > 3 || semantic_mutants > semantic_jobs)); then semantic_mutants=$semantic_jobs; fi
    semantic_jobs=$((semantic_jobs / semantic_mutants))
    if ((semantic_jobs > 2)); then semantic_jobs=2; fi
}

# The reference states what the standard says: it may name neither the code
# under test nor the model of it.
semantic_independence() {
    local file include
    for file in "$semantics"/reference/*; do
        while IFS= read -r include; do
            case $include in
                '<'*'>') ;;
                '"integer.hpp"' | '"rows.hpp"' | '"scripts.hpp"') ;;
                *) semantic_error "the reference includes $include: $file"; return 1 ;;
            esac
        done < <(sed -n 's/^#include \(.*\)$/\1/p' "$file")
        if awk '!/^ *\/\// && /cppl(\/|::)|__int128|formal\/rocq|\.trace/ {print FILENAME ":" FNR ": " $0; found = 1} END {exit !found}' "$file" >&2; then
            semantic_error "the reference uses what it is a reference for: $file"; return 1
        fi
    done
}

# semantic_references OUT: the reference program and its rows.
semantic_references() {
    local out=$1 cxx=${CXX:-g++} file pids=() objects=()
    semantic_independence || return 1
    mkdir -p "$out/reference"
    for file in "$semantics"/reference/*.cpp; do
        objects+=("$out/reference/$(basename "$file" .cpp).o")
        semantic_submit pids "$cxx" "${semantic_target[@]}" -std=c++23 -O2 -Wall -Wextra -Wpedantic -Wconversion -c "$file" \
            -o "${objects[-1]}" || return 1
    done
    semantic_wait "${pids[@]}" || return 1
    "$cxx" "${objects[@]}" -o "$out/semantic_reference" || return 1
    for file in "${semantic_suites[@]}"; do
        "$out/semantic_reference" "$file" "$semantic_seed" "$semantic_samples" > "$out/$file.reference" || return 1
    done
}

# semantic_probes OUT: the generated probes.
semantic_probes() {
    mkdir -p "$1/arithmetic"
    awk -f "$semantics/native/arithmetic_probes.awk" -v out="$1/arithmetic"
}

# semantic_sources OUT KERNEL PROBES SUITE: the files of a probe program, in
# the order the parser reads them.
semantic_sources() {
    local out=$1 kernel=$2 probes=$3
    case $4 in
        arithmetic) printf '%s\n' "$probes/probes/prelude.hpp" "$out"/arithmetic/*.cpp ;;
        language) printf '%s\n' "$probes/probes/prelude.hpp" "$kernel/kernel/include/cppl/kernel/box.hpp" "$probes"/probes/*.cpp ;;
        kernel) awk -v root="$kernel" '{print root "/" $2}' "$native_manifest"; printf '%s\n' "$probes"/kernel_probes/*.cpp ;;
    esac
}

# semantic_driver OUT KERNEL PROBES SUITE [plain]: the additional plain
# binary is only run on keys the reference defines for every alternative.
semantic_driver() {
    local out=$1 kernel=$2 probes=$3 suite=$4 cxx=${CXX:-g++} work="$1/native-$4" flags sources headers file pids=()
    local binary="$out/${suite}_driver"
    case ${5:-instrumented} in
        instrumented) ;;
        plain) work+=-plain; binary+=-plain ;;
        *) return 1 ;;
    esac
    mkdir -p "$work"
    local common=(-std=c++23 -O1 -w -I"$probes/probes" -I"$semantics/native" -I"$kernel/kernel/include" -I"$kernel/kernel/src")
    headers=prelude.hpp,cppl/kernel/box.hpp
    case $suite in
        arithmetic)
            # One state in fifteen is undefined: trap in place, not a process each.
            flags=(-fsanitize=undefined -fsanitize-trap=undefined -fno-sanitize=vptr)
            mapfile -t sources < <(printf '%s\n' "$out"/arithmetic/*.cpp) ;;
        *)
            flags=(-fsanitize=address,undefined -fno-sanitize-recover=all -D_GLIBCXX_ASSERTIONS -D_GLIBCXX_SANITIZE_VECTOR=1)
            mapfile -t sources < <(printf '%s\n' "$probes"/probes/*.cpp) ;;
    esac
    if [[ $suite == kernel ]]; then
        headers=cppl/kernel/types.hpp,cppl/kernel/box.hpp,cppl/kernel/substitution.hpp
        mapfile -t sources < <(printf '%s\n' "$probes"/kernel_probes/*.cpp)
    fi
    if [[ ${5:-instrumented} == plain ]]; then
        flags=()
        # GCC can remove both make_unique calls in unwinding_after_refusal.
        # Keep the replaceable allocation calls observable for the sweep.
        if "$cxx" -Werror -fno-allocation-dce -x c++ -fsyntax-only /dev/null 2>/dev/null; then
            flags=(-fno-allocation-dce)
        fi
    fi
    awk -f "$semantics/native/registry.awk" -v headers="$headers" "${sources[@]}" > "$work/registry.cpp" || return 1
    local objects=()
    semantic_object() {
        local source=$1
        shift
        objects+=("$work/$(basename "$(dirname "$source")")-$(basename "$source" .cpp).o")
        semantic_submit pids "$cxx" "${semantic_target[@]}" "$@" -c "$source" -o "${objects[-1]}"
    }
    for file in "${sources[@]}" "$work/registry.cpp"; do
        semantic_object "$file" "${common[@]}" "${flags[@]}" || return 1
    done
    if [[ $suite == kernel ]]; then
        for file in "$kernel"/kernel/src/*.cpp; do
            semantic_object "$file" "${common[@]}" "${flags[@]}" || return 1
        done
    fi
    for file in driver allocation; do
        semantic_object "$semantics/native/$file.cpp" -std=c++23 -O1 -Wall -Wextra -I"$semantics/native" || return 1
    done
    semantic_wait "${pids[@]}" || return 1
    "$cxx" "${flags[@]}" "${objects[@]}" -o "$binary"
}

# semantic_trace OUT SUITE: only the keys of the states reach the driver.
semantic_trace() {
    tail -n +2 "$1/$2.reference" | cut -f1-5 | "$1/$2_driver" "$semantic_jobs" > "$1/$2.trace"
}

# Filter before execution. Never use a diagnostic or the outcome of an
# instrumented run to decide which keys are safe to send to this driver.
semantic_defined() {
    local out=$1 suite=$2
    awk -f "$semantics/native/defined.awk" -v suite="$suite" "$out/$suite.reference" |
        "$out/${suite}_driver-plain" "$semantic_jobs" > "$out/$suite.plain" || return 1
    awk -f "$semantics/native/defined.awk" -v suite="$suite" -v trace="$out/$suite.plain" \
        "$out/$suite.reference" > "$out/$suite.defined-report"
}

semantic_compare() {
    awk -f "$semantics/native/compare.awk" -v suite="$2" -v trace="$1/$2.trace" -v areas="$semantic_areas" \
        "$semantics/primitives.tsv" "$1/$2.reference" > "$1/$2.native-report"
}

# semantic_program OUT KERNEL PROBES SUITE MODEL: the probe program as
# NativeKernelProgram.v ties the kernel's, from its text instead.
semantic_program() {
    local out=$1 suite=$4 model=$5 name names=() file path entry ownership=() count=0
    name="$(semantic_title "$suite")Probe"
    {
        printf '%s\n' "(* The probe sources, byte for byte. Generated by native_semantics_lib.sh. *)" \
            'From Stdlib Require Import String List.' 'Import ListNotations.' 'Local Open Scope string_scope.'
        while IFS= read -r file; do
            case $file in
                "$2"/kernel/*) path=${file#"$2"/} ;;
                *) path="$(basename "$(dirname "$file")")/$(basename "$file")" ;;
            esac
            entry="(\"$path\", source_$count)"
            native_coq_list "source_$count" "$file" || return 1
            count=$((count + 1))
            # The ownership probes use a constructor outside the fragment.
            # Check their rejection separately, with the same prelude.
            if [[ $suite == language && $path == probes/ownership.cpp ]]; then
                ownership+=("$entry")
            else
                names+=("$entry")
                if [[ $path == probes/prelude.hpp ]]; then ownership+=("$entry"); fi
            fi
        done < <(semantic_sources "$out" "$2" "$3" "$suite")
        printf 'Definition kernel_sources : list (string * list string) := [\n  '
        (IFS=';'; printf '%s' "${names[*]}")
        printf '].\n'
        if [[ $suite == language ]]; then
            [[ ${#ownership[@]} == 2 ]] || return 1
            printf 'Definition ownership_sources : list (string * list string) := [\n  '
            (IFS=';'; printf '%s' "${ownership[*]}")
            printf '].\n'
        fi
    } > "$model/${name}Text.v"
    [[ $(grep -c ' NativeKernelText\.$' "$model/NativeKernelProgram.v") == 1 ]] ||
        { semantic_error 'NativeKernelProgram.v no longer imports its text once'; return 1; }
    sed "s/ NativeKernelText\.\$/ ${name}Text./" "$model/NativeKernelProgram.v" > "$model/${name}Program.v"
}

# semantic_rows OUT SUITE MODEL: the theorems over the formal rows.
semantic_rows() {
    awk -f "$semantics/rocq/rows.awk" -v suite="$2" -v trace="$1/$2.trace" -v program="$(semantic_title "$2")ProbeProgram" \
        -v size=1500 -v out="$3" "$semantics/primitives.tsv" "$1/$2.reference"
}

# semantic_prove MODEL TARGET MODULE...: compile with the proof tooling of the
# model, its cache included, in a bounded address space.
semantic_prove() {
    local model=$1 target=$2
    shift 2
    (
        cd "$model" || exit 1
        ulimit -v "${CPPL_SEMANTICS_MEMORY_KIB:-12582912}"
        mapfile -t base < .coq-managed
        CPPL_COQ_JOBS=$semantic_jobs bash "$root/tools/formal/rocq-build.sh" "$target" "${base[@]}" "$@"
    )
}

# semantic_diagnose MODEL MODULE: what a refused file disagrees about.
semantic_diagnose() {
    local model=$1 module=$2
    (
        cd "$model" || exit 1
        mkdir -p diagnosis
        sed -e 's/^(\* diagnose: \(.*\) \*)$/\1/' -e '/^Theorem holds_/,/Qed\.$/d' -e '/^Theorem conservative_/,/Qed\.$/d' \
            -e '/^Theorem uncovered_is_recorded/,/Qed\.$/d' -e '/^Print Assumptions/d' "$module.v" > "diagnosis/$module.v"
        ulimit -v "${CPPL_SEMANTICS_MEMORY_KIB:-12582912}"
        timeout 600 "$COQC" -q -Q . CppL "diagnosis/$module.v" 2>&1 | sed '/^     : /d'
    )
}
