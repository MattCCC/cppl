#!/usr/bin/env bash
# M6: a trusted, explicit ordered compilation plan -> sealed artifact set.
# Only the extracted checker decides whether the listed proofs hold.
set -euo pipefail
umask 077
export LC_ALL=C
root=$(cd "$(dirname "$0")/../.." && pwd -P)
fail() { printf 'replay-build: %s\n' "$*" >&2; exit 2; }
usage() { fail 'capture <plan-dir> <new-bundle-dir> <cppl> <emitter> <checker> | verify <plan-dir> <bundle-dir> <cppl> <emitter> <checker> <trusted-manifest-sha256>'; }
[[ $# == 6 || $# == 7 ]] || usage
mode=$1 plan=$2 bundle=$3 compiler=$4 emitter=$5 checker=$6
case "$mode:$#" in capture:6|verify:7) ;; *) usage ;; esac
[[ -d $plan && ! -L $plan ]] || fail 'missing plan directory'
plan=$(cd "$plan" && pwd -P)
erasure_checker="${checker%/*}/cppl-refinement-checker"
for tool in "$compiler" "$emitter" "$checker" "$erasure_checker"; do
    [[ $tool = /* && -f $tool && -x $tool ]] || fail 'tools must be absolute executable paths'
done
# Never interpret a filename as an option or an input digest as a command.
if command -v sha256sum >/dev/null 2>&1; then hash_command=(sha256sum)
elif command -v shasum >/dev/null 2>&1; then hash_command=(shasum -a 256)
else fail 'SHA-256 utility is required'; fi
hash() {
    local result
    result=$("${hash_command[@]}" < "$1") || fail "cannot hash $1"
    result=${result%% *}
    [[ $result =~ ^[0-9a-f]{64}$ ]] || fail 'invalid digest output'
    printf '%s' "$result"
}
regular() { [[ -f $1 && ! -L $1 ]] || fail "missing, linked or nonregular artifact: $1"; }
size_at_most() { local n; n=$(wc -c < "$1"); (( n <= $2 )) || fail "oversized plan file: $1"; }
regular "$plan/units.list"; size_at_most "$plan/units.list" 1048576
units=()
while IFS= read -r unit || [[ -n $unit ]]; do
    [[ $unit =~ ^[a-zA-Z0-9][a-zA-Z0-9_-]{0,63}$ ]] || fail 'invalid unit ID'
    for seen in "${units[@]+${units[@]}}"; do [[ $seen != "$unit" ]] || fail 'duplicate unit ID'; done
    units+=("$unit")
    (( ${#units[@]} <= 4096 )) || fail 'too many planned units'
done < "$plan/units.list"
(( ${#units[@]} > 0 )) || fail 'empty build plan'
# Require a canonical line list, including its terminating newline.
if ! printf '%s\n' "${units[@]}" | cmp -s - "$plan/units.list"; then fail 'noncanonical unit list'; fi

# One NUL-terminated source path followed by NUL-terminated argv elements.
# The plan is trusted (compiler flags can execute toolchain code), but output
# paths, compilation mode and verification options are owned by this wrapper.
read_args() {
    local file=$1 value=''
    regular "$file"; size_at_most "$file" 1048576
    argv=()
    while IFS= read -r -d '' value; do
        [[ -n $value ]] || fail 'empty plan argument'
        argv+=("$value")
        (( ${#argv[@]} <= 4096 )) || fail 'too many plan arguments'
    done < "$file"
    [[ -z $value ]] || fail 'unterminated plan argument'
}
unit_args() {
    read_args "$plan/$1.args"
    (( ${#argv[@]} >= 1 )) || fail 'unit has no source'
    source_path=${argv[0]}
    [[ $source_path = /* && -f $source_path ]] || fail 'source must be an absolute regular file'
    flags=("${argv[@]:1}")
    for flag in "${flags[@]+${flags[@]}}"; do
        case "$flag" in
            --|@*|-o|-o?*|--output*|-c|-E|-S|-fsyntax-only|-M*|--version|--help|-###|-fdriver-only|--cppl-version|--cppl-emit-*)
                fail "plan cannot override capture mode: $flag" ;;
            --cppl-import-interface=*)
                # Imports must have been produced by an earlier planned unit.
                # Use cppl-import-unit:<ID> in the plan, expanded without eval.
                fail 'use cppl-import-unit:<ID> for imports, not arbitrary interface paths' ;;
        esac
    done
}

# Detect persistent changes to the explicit inputs across the complete
# capture/replay transaction, not just across one compiler invocation.
# This is not a filesystem sandbox or protection against a hostile writer
# which changes and restores bytes between observations.
snapshot_inputs() {
    local id tool digest args_digest source_digest
    for tool in "$compiler" "$emitter" "$checker" "$erasure_checker" "$root/tools/formal/replay-build.sh" \
        "$root/tools/formal/replay.sh" "$root/tools/formal/replay-report-check.awk" \
        "$root/tools/formal/replay-names.awk"; do
        digest=$(hash "$tool")
        printf 'tool %s\n' "$digest"
    done
    regular "$plan/units.list"
    digest=$(hash "$plan/units.list")
    printf 'units %s\n' "$digest"
    for id in "${units[@]}"; do
        unit_args "$id"
        args_digest=$(hash "$plan/$id.args"); source_digest=$(hash "$source_path")
        printf 'unit %s %s %s\n' "$id" "$args_digest" "$source_digest"
    done
    if [[ -e $plan/link.args || -L $plan/link.args ]]; then
        regular "$plan/link.args"; size_at_most "$plan/link.args" 1048576
        digest=$(hash "$plan/link.args")
        printf 'link %s\n' "$digest"
    else
        printf 'link none\n'
    fi
}
protocol_hash() (
    local file digest
    for file in replay-build.sh replay.sh replay-report-check.awk replay-names.awk; do
        regular "$root/tools/formal/$file"
        digest=$(hash "$root/tools/formal/$file") || fail "cannot hash replay protocol: $file"
        printf '%s %s\n' "$file" "$digest"
    done > "$work/protocol.hashes"
    hash "$work/protocol.hashes"
)
check_inputs() {
    snapshot_inputs > "$work/inputs.current"
    cmp -s "$work/inputs.initial" "$work/inputs.current" || fail 'plan, source or tool changed during transaction'
}

# Seal each translation unit immediately after its own compile. Later
# compilers and the linker must not replace an earlier unit before the
# first full-bundle snapshot. All seven artifacts are part of the seal.
unit_snapshot() (
    local id=$1 target="$bundle/units/$1" file digest prefix="unit $1"
    local entries=()
    shopt -s nullglob dotglob
    [[ -d $bundle/units && ! -L $bundle/units ]] || fail 'missing unit directory'
    [[ -d $target && ! -L $target ]] || fail "missing unit: $id"
    entries=("$target"/*); (( ${#entries[@]} == 7 )) || fail "unexpected files in unit $id"
    for file in args evidence interface object.o evidence.inventory evidence.erasure evidence.source; do
        regular "$target/$file"
        digest=$(hash "$target/$file") || fail "cannot hash unit artifact: $id/$file"
        prefix+=" $digest"
    done
    cmp -s "$plan/$id.args" "$target/args" || fail "arguments differ: $id"
    printf '%s\n' "$prefix"
)
check_compiled_units() {
    local id
    for id in "${compiled[@]+${compiled[@]}}"; do
        unit_snapshot "$id" > "$work/seal.current"
        cmp -s "$work/seal.$id" "$work/seal.current" || fail "compiled unit changed: $id"
    done
}
seal_compiled_unit() {
    local id=$1 target="$bundle/units/$1" current
    unit_args "$id"
    unit_snapshot "$id" > "$work/seal.$id"
    # Bind the original source/dependency metadata before any later compiler
    # or linker call. The same binding must be reproduced at final replay.
    current=$("$emitter" --describe-build-unit "$target/evidence" "$target/interface" "$target/object.o" "$source_path" "$compiler" "$target/evidence.inventory") || fail "invalid initial binding: $id"
    printf '%s\n' "$current" > "$work/compiled-binding.$id"
    unit_snapshot "$id" > "$work/seal.current"
    cmp -s "$work/seal.$id" "$work/seal.current" || fail "compiled unit changed: $id"
}

# Unit IDs are opaque strings. Prefix both operands to prevent awk from
# comparing numeric-looking identifiers as numbers (1, 01 and 1e0).
anchored_unit() {
    awk -v id="$1" '$1=="unit" && ("@" $2)==("@" id) {n++; print} END {if(n!=1) exit 1}' "$work/anchor"
}

# Reject unplanned root artifacts as well as unplanned units/files. In
# verify mode authenticate all unit and link bytes before invoking the
# emitter or checker, including the final unit of a multi-unit bundle.
snapshot_bundle() (
    local id target file entry row actual=0 expected=1 prefix digest args_digest object_digest
    shopt -s nullglob dotglob
    [[ -d $bundle/units && ! -L $bundle/units ]] || fail 'missing unit directory'
    if [[ -e $plan/link.args || -L $plan/link.args ]]; then expected=$((expected+2)); fi
    if [[ $mode == verify ]]; then expected=$((expected+1)); fi
    entries=("$bundle"/*)
    (( ${#entries[@]} == expected )) || fail 'unexpected files in bundle root'
    for entry in "$bundle/units"/*; do
        [[ -d $entry && ! -L $entry ]] || fail 'unexpected unit artifact'
        actual=$((actual+1))
    done
    (( actual == ${#units[@]} )) || fail 'missing or extra translation unit'
    for id in "${units[@]}"; do
        prefix=$(unit_snapshot "$id") || fail "cannot snapshot unit: $id"
        if [[ $mode == capture ]]; then
            printf '%s\n' "$prefix" | cmp -s - "$work/seal.$id" || fail "compiled unit changed: $id"
        fi
        if [[ $mode == verify ]]; then
            row=$(anchored_unit "$id") || fail "unit missing or duplicated in trusted manifest: $id"
            [[ $row == "$prefix "* ]] || fail "artifact bytes differ: $id"
        fi
        printf '%s\n' "$prefix"
    done
    if [[ -e $plan/link.args || -L $plan/link.args ]]; then
        regular "$bundle/link.args"; regular "$bundle/program"
        cmp -s "$plan/link.args" "$bundle/link.args" || fail 'link arguments differ'
        args_digest=$(hash "$bundle/link.args"); object_digest=$(hash "$bundle/program")
        row="link $args_digest $object_digest"
    else
        [[ ! -e $bundle/link.args && ! -L $bundle/link.args && ! -e $bundle/program && ! -L $bundle/program ]] || fail 'unexpected link artifacts'
        row='link none'
    fi
    if [[ $mode == verify ]]; then
        regular "$bundle/manifest"
        cmp -s "$work/anchor" "$bundle/manifest" || fail 'manifest changed during replay'
        [[ $(grep '^link ' "$work/anchor") == "$row" ]] || fail 'link artifact bytes differ'
    fi
    printf '%s\n' "$row"
)

# The interface records transitive dependencies as well as the primary source.
# Revalidate every unit after all proof checks, including dependencies of units
# checked earlier. Persistent source drift must not seal a transaction.
revalidate_bundle_bindings() {
    local id target current
    for id in "${units[@]}"; do
        unit_args "$id"
        target="$bundle/units/$id"
        current=$("$emitter" --describe-build-unit "$target/evidence" "$target/interface" "$target/object.o" "$source_path" "$compiler" "$target/evidence.inventory") || fail "binding changed during transaction: $id"
        printf '%s\n' "$current" | cmp -s - "$work/binding.$id" || fail "binding changed during transaction: $id"
    done
}
# Translate only the explicit cppl-import-unit:<ID> marker; never expand a shell string.
# For a multi-unit plan, imports may only name previously captured units.
compile_unit() {
    local id=$1 flag dep found
    unit_args "$id"
    command_flags=()
    for flag in "${flags[@]+${flags[@]}}"; do
        if [[ $flag == cppl-import-unit:* ]]; then
            dep=${flag#cppl-import-unit:}; found=0
            for prior in "${compiled[@]+${compiled[@]}}"; do [[ $dep != "$prior" ]] || found=1; done
            [[ $found == 1 ]] || fail "unknown or forward import: $dep"
            command_flags+=("--cppl-import-interface=$bundle/units/$dep/interface")
        else command_flags+=("$flag"); fi
    done
    local target="$bundle/units/$id" before
    mkdir "$target"
    cp "$plan/$id.args" "$target/args"
    before=$(hash "$source_path")
    # Manifest v5 requires the standalone ErasureUnit record even when the
    # caller has enabled the separate scalar refinement workflow.
    CPPL_CAPTURE_REFINEMENT=0 CPPL_REPLAY_BUILD_INVENTORY=1 CPPL_REPLAY_BUILD_ERASURE=1 "$compiler" "${command_flags[@]+${command_flags[@]}}" -c "$source_path" -o "$target/object.o" \
        "--cppl-emit-evidence=$target/evidence" "--cppl-emit-interface=$target/interface" >&2
    [[ $(hash "$source_path") == "$before" ]] || fail 'primary source changed during compilation'
    for file in args object.o evidence evidence.inventory evidence.erasure evidence.source interface; do regular "$target/$file"; done
    compiled+=("$id")
}

# Link exactly the captured objects, using the existing interface/object
# closure check. Additional linker flags are part of the trusted plan; native
# libraries selected by them are not logical claims of the captured units.
link_build() {
    read_args "$plan/link.args"
    local flag id
    for flag in "${argv[@]+${argv[@]}}"; do
        case "$flag" in --|@*|-o|-o?*|--output*|-c|-E|-S|-fsyntax-only|-M*|--version|--help|-###|--cppl-*)
            fail "link plan cannot override capture mode: $flag" ;; esac
    done
    cp "$plan/link.args" "$bundle/link.args"
    local objects=() interfaces=()
    for id in "${units[@]}"; do
        objects+=("$bundle/units/$id/object.o")
        interfaces+=("--cppl-import-interface=$bundle/units/$id/interface")
    done
    "$compiler" "${objects[@]}" "${interfaces[@]}" "${argv[@]+${argv[@]}}" -o "$bundle/program" >&2
    regular "$bundle/program"
}

# Extracted byte lists can exceed the default process stack even for
# ordinary standard headers. Keep the hard cap, as in replay.sh, and
# allow only a small staged result from this single-verdict endpoint.
check_erasure() (
    local stack output
    stack=$(ulimit -H -s) || exit 2
    if [[ $stack == unlimited || $stack -gt 1048576 ]]; then stack=1048576; fi
    ulimit -S -s "$stack" || exit 2
    output=$(ulimit -S -f) || exit 2
    if [[ $output == unlimited || $output -gt 4 ]]; then ulimit -S -f 4 || exit 2; fi
    exec "$erasure_checker" --erasure-program "$1" "$2" "$3"
)

# Validate exact status sequence, count and successful completion. The
# metadata counts are not proofs; the independent checker must supply every
# verdict. No success is printed for a refused/incomplete build.
check_result() {
    local counts=$1 output=$2
    local total proven relative trusted extra
    read -r total proven relative trusted extra <<< "$counts"
    [[ -z $extra && $total =~ ^[0-9]+$ && $proven =~ ^[0-9]+$ && $relative =~ ^[0-9]+$ && $trusted =~ ^[0-9]+$ ]] || fail 'invalid binding counts'
    awk -v total="$total" -v proven="$proven" -v relative="$relative" -v trusted="$trusted" '
        complete { bad=1; next }
        /^PROVEN [0-9]+$/ { if ($2 != n+0) bad=1; p++; n++; next }
        /^RELATIVE [0-9]+ ".+"$/ { if ($2 != n+0) bad=1; r++; n++; next }
        /^TRUSTED [0-9]+ ".*"$/ { if ($2 != n+0) bad=1; t++; n++; next }
        /^COMPLETE [0-9]+$/ { if ($2 != n+0) bad=1; complete=1; next }
        { bad=1 }
        END { if (bad || !complete || n+0!=total || p+0!=proven || r+0!=relative || t+0!=trusted) exit 1 }
    ' "$output" || fail 'reference checker did not account for every listed claim'
}

# The manifest is regenerated from the independent expected unit list and
# current bytes. The separately retained hash is the trust anchor: a digest
# stored next to an untrusted manifest would not authenticate anything.
manifest() {
    local id target meta counts sources tail compiler_hash emitter_hash checker_hash plan_hash args_hash object_hash prefix
    compiler_hash=$(hash "$compiler"); emitter_hash=$(hash "$emitter"); checker_hash=$(hash "$checker"); plan_hash=$(hash "$plan/units.list")
    printf 'CPPL-BUILD-REPLAY 5\ncompiler %s\nemitter %s\nchecker %s\nplan %s\nunits %s\n' \
        "$compiler_hash" "$emitter_hash" "$checker_hash" "$plan_hash" "${#units[@]}"
    printf '%s\0' "$plan" > "$work/plan-path"
    local cwd_hash
    cwd_hash=$(hash "$work/plan-path")
    printf 'plan-directory %s\n' "$cwd_hash"
    local protocol
    protocol=$(protocol_hash) || fail 'cannot identify replay protocol'
    printf 'protocol %s\n' "$protocol"
    printf 'erasure-checker %s\n' "$(hash "$erasure_checker")"
    [[ -d $bundle/units && ! -L $bundle/units ]] || fail 'missing unit directory'
    local actual=0 entry
    # Include hidden entries: no unplanned unit may be smuggled in.
    shopt -s nullglob dotglob
    for entry in "$bundle/units"/*; do
        [[ -d $entry && ! -L $entry ]] || fail 'unexpected unit artifact'
        actual=$((actual+1))
    done
    (( actual == ${#units[@]} )) || fail 'missing or extra translation unit'
    for id in "${units[@]}"; do
        unit_args "$id"
        target="$bundle/units/$id"
        prefix=$(unit_snapshot "$id") || fail "cannot snapshot unit: $id"
        if [[ $mode == verify ]]; then
            local anchored_row
            anchored_row=$(anchored_unit "$id") || fail "unit missing or duplicated in trusted manifest: $id"
            [[ $anchored_row == "$prefix "* ]] || fail "artifact bytes differ: $id"
        fi
        check_erasure "$target/evidence.erasure" "$source_path" "$target/evidence.source" > "$work/erasure" || fail "erasure refused: $id"
        printf 'ERASURE-CERTIFIED\n' | cmp -s - "$work/erasure" || fail "invalid erasure result: $id"
        meta=$("$emitter" --describe-build-unit "$target/evidence" "$target/interface" "$target/object.o" "$source_path" "$compiler" "$target/evidence.inventory") || fail "invalid binding: $id"
        printf '%s\n' "$meta" > "$work/binding.$id"
        if [[ $mode == capture ]]; then
            cmp -s "$work/compiled-binding.$id" "$work/binding.$id" || fail "initial binding changed: $id"
        fi
        counts=${meta%%$'\n'*}; tail=${meta#*$'\n'}
        sources=${tail%%$'\n'*}
        [[ $tail == *$'\n'* ]] || fail 'missing expected judgment stream'
        printf '%s\n' "${tail#*$'\n'}" > "$work/expected"
        [[ $counts =~ ^COUNTS\ [0-9]+\ [0-9]+\ [0-9]+\ [0-9]+$ && $sources =~ ^SOURCES\ [0-9]+$ ]] || fail "malformed binding metadata: $id"
        printf '%s %s %s\n' "$prefix" "$counts" "$sources"
        "$root/tools/formal/replay.sh" "$target/evidence" "$emitter" "$checker" "$target/evidence.inventory" > "$work/result" || fail "reference replay failed: $id"
        check_result "${counts#COUNTS }" "$work/result"
        cmp -s "$work/expected" "$work/result" || fail "reference judgment sequence or premise identity differs: $id"
        # Preserve evidence trust classification in the human-readable report.
        printf 'UNIT %s\n' "$id" >> "$work/report"
        cat "$work/erasure" >> "$work/report"
        cat "$work/result" >> "$work/report"
    done
    if [[ -e $plan/link.args || -L $plan/link.args ]]; then
        regular "$plan/link.args"; size_at_most "$plan/link.args" 1048576
        regular "$bundle/link.args"; regular "$bundle/program"
        cmp -s "$plan/link.args" "$bundle/link.args" || fail 'link arguments differ'
        args_hash=$(hash "$bundle/link.args"); object_hash=$(hash "$bundle/program")
        printf 'link %s %s\n' "$args_hash" "$object_hash"
    else
        [[ ! -e $bundle/link.args && ! -L $bundle/link.args && ! -e $bundle/program && ! -L $bundle/program ]] || fail 'unexpected link artifacts'
        printf 'link none\n'
    fi
    printf 'END %s\n' "${#units[@]}"
}

work=$(mktemp -d "${TMPDIR:-/tmp}/cppl-build-replay.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 2' HUP INT TERM
: > "$work/report"
snapshot_inputs > "$work/inputs.initial"
if [[ $mode == capture ]]; then
    [[ ! -e $bundle && ! -L $bundle ]] || fail 'capture requires a new bundle directory'
    mkdir "$bundle"
    bundle=$(cd "$bundle" && pwd -P)
    mkdir "$bundle/units"
    compiled=()
    # All arguments run from the explicit plan directory, not the invocation cwd.
    cd "$plan"
    for unit in "${units[@]}"; do
        compile_unit "$unit"
        seal_compiled_unit "$unit"
    done
    check_compiled_units
    check_inputs
    if [[ -e $plan/link.args || -L $plan/link.args ]]; then link_build; fi
    check_compiled_units
    check_inputs
    snapshot_bundle > "$work/bundle.initial"
    manifest > "$work/manifest"
    revalidate_bundle_bindings
    check_inputs
    snapshot_bundle > "$work/bundle.current"
    cmp -s "$work/bundle.initial" "$work/bundle.current" || fail 'artifact changed during capture'
    [[ ! -e $bundle/manifest.pending && ! -L $bundle/manifest.pending && ! -e $bundle/manifest && ! -L $bundle/manifest ]] || fail 'unexpected manifest publication path'
    (set -o noclobber; cat "$work/manifest" > "$bundle/manifest.pending") || fail 'cannot stage manifest'
    mv "$bundle/manifest.pending" "$bundle/manifest"
    receipt=$(hash "$bundle/manifest")
    cat "$work/report" >&2
    printf '%s\n' "$receipt"
else
    [[ -d $bundle && ! -L $bundle ]] || fail 'missing bundle directory'
    bundle=$(cd "$bundle" && pwd -P)
    regular "$bundle/manifest"; size_at_most "$bundle/manifest" 4194304
    cp "$bundle/manifest" "$work/anchor"
    [[ $7 =~ ^[0-9a-f]{64}$ && $(hash "$work/anchor") == "$7" ]] || fail 'manifest does not match trusted digest'
    # Authenticate tools against the trusted receipt before running them.
    compiler_hash=$(hash "$compiler"); emitter_hash=$(hash "$emitter"); checker_hash=$(hash "$checker")
    [[ $(sed -n '1p' "$work/anchor") == 'CPPL-BUILD-REPLAY 5' &&
       $(sed -n '2p' "$work/anchor") == "compiler $compiler_hash" &&
       $(sed -n '3p' "$work/anchor") == "emitter $emitter_hash" &&
       $(sed -n '4p' "$work/anchor") == "checker $checker_hash" ]] || fail 'tool identity differs'
    [[ $(sed -n '5p' "$work/anchor") == "plan $(hash "$plan/units.list")" &&
       $(sed -n '6p' "$work/anchor") == "units ${#units[@]}" ]] || fail 'plan identity differs'
    printf '%s\0' "$plan" > "$work/plan-path"
    [[ $(sed -n '7p' "$work/anchor") == "plan-directory $(hash "$work/plan-path")" ]] || fail 'plan directory differs'
    protocol=$(protocol_hash) || fail 'cannot identify replay protocol'
    [[ $(sed -n '8p' "$work/anchor") == "protocol $protocol" ]] || fail 'replay protocol identity differs'
    [[ $(sed -n '9p' "$work/anchor") == "erasure-checker $(hash "$erasure_checker")" ]] || fail 'erasure checker identity differs'
    cd "$plan"
    snapshot_bundle > "$work/bundle.initial"
    manifest > "$work/manifest"
    revalidate_bundle_bindings
    check_inputs
    snapshot_bundle > "$work/bundle.current"
    cmp -s "$work/bundle.initial" "$work/bundle.current" || fail 'artifact changed during replay'
    cmp -s "$work/manifest" "$work/anchor" || fail 'manifest, plan or artifact bytes differ'
    cat "$work/report"
    printf 'BUILD-REPLAY COMPLETE %s\n' "${#units[@]}"
fi
