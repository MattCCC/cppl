#!/usr/bin/env bash
# Host transport checks; proof of parsing/execution remains in Coq.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
source "$root/tools/formal/native_source_lib.sh"
source_root=${1:-$root}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
checks=0
pass() { checks=$((checks+1)); }
reject() {
    if "$@" > "$work/rejection.log" 2>&1; then
        echo "unexpected transport success: $*" >&2; exit 1
    fi
    pass
}
fixture="$work/fixture"
mkdir -p "$fixture/kernel/src" "$fixture/kernel/include"
printf 'void f() {}\n' > "$fixture/kernel/src/f.cpp"
printf '#pragma once\n' > "$fixture/kernel/include/f.hpp"
{
    for path in kernel/include/f.hpp kernel/src/f.cpp; do
        printf '%s  %s\n' "$(git hash-object --no-filters "$fixture/$path")" "$path"
    done
} > "$work/manifest"
native_inventory "$fixture" "$work/manifest"; pass
printf '// drift\n' >> "$fixture/kernel/src/f.cpp"
reject native_inventory "$fixture" "$work/manifest"
printf 'void f() {}\n' > "$fixture/kernel/src/f.cpp"
touch "$fixture/kernel/src/added.cpp"; reject native_inventory "$fixture" "$work/manifest"
rm "$fixture/kernel/src/added.cpp" "$fixture/kernel/include/f.hpp"
reject native_inventory "$fixture" "$work/manifest"
ln -s ../src/f.cpp "$fixture/kernel/include/f.hpp"
reject native_inventory "$fixture" "$work/manifest"
# Byte-level transport: literal backslash, doubled quotes, empty line, LF.
printf 'a"b\n\n\\\n' > "$work/text"
native_coq_list sample "$work/text" > "$work/actual"
cat > "$work/expected" <<'COQ'
Definition sample : list string := [
  "a""b";
  "";
  "\"
].
COQ
cmp "$work/actual" "$work/expected"; pass
for bytes in 'a' 'a\r\n' '\377\n' '\000\n' '\t\n'; do
    printf '%b' "$bytes" > "$work/text"
    reject native_ascii "$work/text"
done
# All generated Coq certificates must be deterministic and keep their audit count.
for row in 'source 30' 'storage 8' 'layout 17' 'induction 7' 'builder 71' 'certificate 9' 'substitution 6' 'frames 59' 'typing 17' 'program 0'; do
    read -r mode count <<< "$row"
    bash "$native_tools/capture_native_sources.sh" "$mode" "$source_root" "$work/first.v"
    bash "$native_tools/capture_native_sources.sh" "$mode" "$source_root" "$work/second.v"
    cmp "$work/first.v" "$work/second.v"
    actual=$(grep -c '^Print Assumptions ' "$work/first.v" || true)
    if [[ $actual != "$count" ]]; then
        echo "$mode capture expected $count assumption audits, found $actual" >&2
        exit 1
    fi
    if grep -q '^@@' "$work/first.v"; then
        echo "$mode capture contains an unexpanded template marker" >&2
        exit 1
    fi
    pass
    # Each source file in the mode's dependency set must be pinned.
    case $mode in
        source) paths=(kernel/src/types.cpp kernel/include/cppl/kernel/types.hpp) ;;
        storage) paths=(kernel/include/cppl/kernel/box.hpp kernel/src/proposition.cpp) ;;
        layout) paths=(kernel/include/cppl/kernel/{types,term,proposition,proof}.hpp kernel/src/proof.cpp) ;;
        induction) paths=(kernel/src/proof.cpp kernel/include/cppl/kernel/{proof,proposition,substitution,term,types}.hpp) ;;
        builder) paths=(kernel/src/{linear.cpp,types.cpp,arithmetic.cpp,context.cpp,float_terms.cpp,term.cpp} kernel/include/cppl/kernel/{types,term,linear,context,floating,term_rebuild,ordered_table,builder_fuel,linear_arithmetic,linear_builder}.hpp) ;;
        certificate) paths=(kernel/src/{certificate.cpp,linear.cpp} kernel/include/cppl/kernel/{types,proof,context,linear,ordered_table,builder_fuel,linear_arithmetic,linear_builder}.hpp) ;;
        substitution) paths=(kernel/src/substitution.cpp kernel/include/cppl/kernel/{substitution,term,proposition,types,box,term_rebuild}.hpp) ;;
        frames) paths=(kernel/src/check.cpp kernel/include/cppl/kernel/{check,context,proof,proposition,types,term,box,substitution,frame_buffer}.hpp) ;;
        typing) paths=(kernel/src/{context,float_terms,term}.cpp kernel/include/cppl/kernel/{context,term,types,floating,term_rebuild}.hpp) ;;
        program) mapfile -t paths < <(awk '{print $2}' "$native_manifest") ;;
    esac
    for path in "${paths[@]}"; do
        mkdir -p "$work/copy/$(dirname "$path")"
        cp "$source_root/$path" "$work/copy/$path"
    done
    for path in "${paths[@]}"; do
        printf '// source drift outside the modeled fragment\n' >> "$work/copy/$path"
        reject bash "$native_tools/capture_native_sources.sh" "$mode" "$work/copy" "$work/mutation.v"
        cp "$source_root/$path" "$work/copy/$path"
    done
    rm -rf "$work/copy"
done
bash "$native_tools/capture_native_sources.sh" probe "$source_root" "$work/probe.cpp"
# Verify the disposable probe is identical except for the one access line.
awk '/^class Builder \{/ {inside=1} /^};$/ {inside=0}
     inside && /^  public:$/ {seen++; if(seen==2) $0="  private:"} {print}
     END {if(seen!=2) exit 1}' "$work/probe.cpp" > "$work/restored.cpp"
cmp "$work/restored.cpp" "$source_root/kernel/include/cppl/kernel/linear_builder.hpp"; pass
printf '%s\n' "$checks native source transport checks passed (Git/shell, no semantic proof implied)."
