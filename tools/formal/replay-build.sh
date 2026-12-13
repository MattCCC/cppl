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
for tool in "$compiler" "$emitter" "$checker"; do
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
    CPPL_REPLAY_BUILD_INVENTORY=1 "$compiler" "${command_flags[@]+${command_flags[@]}}" -c "$source_path" -o "$target/object.o" \
        "--cppl-emit-evidence=$target/evidence" "--cppl-emit-interface=$target/interface" >&2
    [[ $(hash "$source_path") == "$before" ]] || fail 'primary source changed during compilation'
    for file in args object.o evidence evidence.inventory interface; do regular "$target/$file"; done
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
    local id target meta counts sources tail compiler_hash emitter_hash checker_hash plan_hash args_hash evidence_hash interface_hash object_hash inventory_hash
    compiler_hash=$(hash "$compiler"); emitter_hash=$(hash "$emitter"); checker_hash=$(hash "$checker"); plan_hash=$(hash "$plan/units.list")
    printf 'CPPL-BUILD-REPLAY 2\ncompiler %s\nemitter %s\nchecker %s\nplan %s\nunits %s\n' \
        "$compiler_hash" "$emitter_hash" "$checker_hash" "$plan_hash" "${#units[@]}"
    printf '%s\0' "$plan" > "$work/plan-path"
    local cwd_hash
    cwd_hash=$(hash "$work/plan-path")
    printf 'plan-directory %s\n' "$cwd_hash"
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
        [[ -d $target && ! -L $target ]] || fail "missing unit: $id"
        for file in args object.o evidence evidence.inventory interface; do regular "$target/$file"; done
        entries=("$target"/*); (( ${#entries[@]} == 5 )) || fail "unexpected files in unit $id"
        cmp -s "$plan/$id.args" "$target/args" || fail "arguments differ: $id"
        args_hash=$(hash "$target/args"); evidence_hash=$(hash "$target/evidence")
        interface_hash=$(hash "$target/interface"); object_hash=$(hash "$target/object.o")
        inventory_hash=$(hash "$target/evidence.inventory")
        if [[ $mode == verify ]]; then
            local anchored_row
            anchored_row=$(grep -F "unit $id " "$bundle/manifest") || fail "unit absent from trusted manifest: $id"
            [[ $anchored_row == "unit $id $args_hash $evidence_hash $interface_hash $object_hash $inventory_hash "* ]] || fail "artifact bytes differ: $id"
        fi
        meta=$("$emitter" --describe-build-unit "$target/evidence" "$target/interface" "$target/object.o" "$source_path" "$compiler" "$target/evidence.inventory") || fail "invalid binding: $id"
        counts=${meta%%$'\n'*}; tail=${meta#*$'\n'}
        sources=${tail%%$'\n'*}
        [[ $tail == *$'\n'* ]] || fail 'missing expected judgment stream'
        printf '%s\n' "${tail#*$'\n'}" > "$work/expected"
        [[ $counts =~ ^COUNTS\ [0-9]+\ [0-9]+\ [0-9]+\ [0-9]+$ && $sources =~ ^SOURCES\ [0-9]+$ ]] || fail "malformed binding metadata: $id"
        printf 'unit %s %s %s %s %s %s %s %s\n' "$id" "$args_hash" "$evidence_hash" \
            "$interface_hash" "$object_hash" "$inventory_hash" "$counts" "$sources"
        "$root/tools/formal/replay.sh" "$target/evidence" "$emitter" "$checker" > "$work/result" || fail "reference replay failed: $id"
        check_result "${counts#COUNTS }" "$work/result"
        cmp -s "$work/expected" "$work/result" || fail "reference judgment sequence or premise identity differs: $id"
        # Preserve evidence trust classification in the human-readable report.
        printf 'UNIT %s\n' "$id" >> "$work/report"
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
if [[ $mode == capture ]]; then
    [[ ! -e $bundle && ! -L $bundle ]] || fail 'capture requires a new bundle directory'
    mkdir "$bundle"
    bundle=$(cd "$bundle" && pwd -P)
    mkdir "$bundle/units"
    compiled=()
    # All arguments run from the explicit plan directory, not the invocation cwd.
    cd "$plan"
    for unit in "${units[@]}"; do compile_unit "$unit"; done
    if [[ -e $plan/link.args || -L $plan/link.args ]]; then link_build; fi
    manifest > "$bundle/manifest.pending"
    mv "$bundle/manifest.pending" "$bundle/manifest"
    receipt=$(hash "$bundle/manifest")
    cat "$work/report" >&2
    printf '%s\n' "$receipt"
else
    [[ -d $bundle && ! -L $bundle ]] || fail 'missing bundle directory'
    bundle=$(cd "$bundle" && pwd -P)
    regular "$bundle/manifest"; size_at_most "$bundle/manifest" 4194304
    [[ $7 =~ ^[0-9a-f]{64}$ && $(hash "$bundle/manifest") == "$7" ]] || fail 'manifest does not match trusted digest'
    # Authenticate tools against the trusted receipt before running them.
    compiler_hash=$(hash "$compiler"); emitter_hash=$(hash "$emitter"); checker_hash=$(hash "$checker")
    [[ $(sed -n '1p' "$bundle/manifest") == 'CPPL-BUILD-REPLAY 2' &&
       $(sed -n '2p' "$bundle/manifest") == "compiler $compiler_hash" &&
       $(sed -n '3p' "$bundle/manifest") == "emitter $emitter_hash" &&
       $(sed -n '4p' "$bundle/manifest") == "checker $checker_hash" ]] || fail 'tool identity differs'
    cd "$plan"
    manifest > "$work/manifest"
    cmp -s "$work/manifest" "$bundle/manifest" || fail 'manifest, plan or artifact bytes differ'
    cat "$work/report"
    printf 'BUILD-REPLAY COMPLETE %s\n' "${#units[@]}"
fi
