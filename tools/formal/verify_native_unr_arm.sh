#!/usr/bin/env bash
# Optional drift check for the Apple arm64 check.cpp blocks in NativeUnrArm*.
# Run from the repository root. This is separate from the release gates.
set -euo pipefail

check_sources() {
    local blob path digest
    while read -r blob path digest; do
        [[ $(git hash-object -- "$path") == "$blob" ]] || {
            echo "Source differs from native-source.blobs at $path" >&2
            return 1
        }
        if [[ -n $digest ]]; then
            [[ $(shasum -a 256 "$path" | awk '{print $1}') == "$digest" ]] || return 1
        fi
    done < tools/formal/native-source.blobs
}

# Read the actual Rocq constants so an edit on either side is detected.
compare_range() {
    local module=$1 name=$2 unit=$3 offset=$4 count=$5 expected actual
    expected=$(awk -v key="$name" '
      $1=="Definition" && $2==key {active=1}
      active && /0x/ {print}
      active && /\]\./ {exit}
    ' "formal/rocq/$module.v" | grep -Eo '0x[0-9a-f]+' | cut -c3- | tr -d '\n')
    actual=$(od -An -v "-tx$unit" -j "$offset" -N "$count" "$object" | tr -d '[:space:]')
    [[ ${#expected} == $((2 * count)) && "$actual" == "$expected" ]] || {
        echo "$module.$name differs from the object at offset $offset" >&2
        return 1
    }
}

check_sources
mkdir -p tmp
object=$(mktemp tmp/unr-arm.XXXXXXXX)
clang++ -arch arm64 -O2 -DNDEBUG -std=c++23 -Ikernel/include -c kernel/src/check.cpp -o "$object"
nm -an "$object" | grep -F '00000000000001e8 T __ZN4cppl6kernel5checkERKNS0_7ContextERKNS0_11PropositionERKNS0_9ProofTermERKNS0_10CoreLimitsE' >/dev/null
nm -an "$object" | grep -Fx '000000000000cc95 s l_.str.6' >/dev/null
otool -rv "$object" | awk '
    $1=="00000370" && $5=="BR26" && $NF=="__Znwm" {call++}
    $1=="0000037c" && $5=="PAGE21" && $NF=="l_.str.6" {page++}
    $1=="00000380" && $5=="PAGOF12" && $NF=="l_.str.6" {lo++}
    END {exit !(call==1 && page==1 && lo==1)}
'
otool -l "$object" | awk '
    $1=="sectname" {s=$2}
    $1=="addr" {a=$2}
    $1=="offset" && s=="__text" && a=="0x0000000000000000" && $2==808 {text++}
    $1=="offset" && s=="__cstring" && a=="0x000000000000cc13" && $2==53051 {str++}
    END {exit !(text==1 && str==1)}
'
compare_range NativeUnrArmGuard guard_text 1 $((808 + 0x21c)) 12
compare_range NativeUnrArmDiagnostic allocation_text 1 $((808 + 0x36c)) 8
compare_range NativeUnrArmStores store_words 4 $((808 + 0x374)) 72
compare_range NativeUnrArmStores literal 1 $((53051 + 0xcc95 - 0xcc13)) 51
check_sources
echo "Matched check.cpp guard, allocation call, stores and literal in $object"
