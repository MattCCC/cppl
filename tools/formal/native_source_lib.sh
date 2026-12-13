#!/usr/bin/env bash
# Shared transport helpers. No source semantic decisions are made here.
# Git pins detect ordinary source drift, not an adversarial host or compiler.
export LC_ALL=C
native_tools=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
native_manifest="$native_tools/native-source.blobs"

native_error() { printf 'native source: %s\n' "$*" >&2; return 1; }

native_pin() {
    local root=$1 path=$2 manifest=${3:-$native_manifest} want got sha digest
    want=$(awk -v p="$path" '$2 == p {print $1; n++} END {if(n!=1) exit 1}' "$manifest") || {
        native_error "unknown or duplicate source: $path"; return 1;
    }
    [[ -f "$root/$path" && ! -L "$root/$path" ]] || { native_error "missing/non-regular source: $path"; return 1; }
    got=$(git hash-object --no-filters "$root/$path") || return 1
    [[ $want == "$got" ]] || { native_error "source identity changed: $path"; return 1; }
    sha=$(awk -v p="$path" '$2 == p {print $3}' "$manifest")
    if [[ -n $sha ]]; then
        if command -v sha256sum >/dev/null 2>&1; then
            digest=$(sha256sum < "$root/$path") || return 1
        else
            digest=$(shasum -a 256 < "$root/$path") || return 1
        fi
        [[ ${digest%% *} == "$sha" ]] || { native_error "SHA256 mismatch: $path"; return 1; }
    fi
}

native_inventory() {
    local root=$1 manifest=${2:-$native_manifest} expected actual hash path sha
    expected=$(awk '{print $2}' "$manifest" | sort) || return 1
    actual=$(cd "$root" && find kernel/src kernel/include \( -type f -o -type l \) -print | sort) || return 1
    [[ $actual == "$expected" ]] || { native_error 'kernel inventory changed (missing or additional source)'; return 1; }
    while read -r hash path sha; do
        native_pin "$root" "$path" "$manifest" || return 1
    done < "$manifest"
}

native_ascii() {
    # Reject all non-printable bytes except LF. In particular CR, TAB, NUL,
    # non-ASCII and a missing final LF must never be silently normalized.
    [[ $(tr -d '\040-\176\012' < "$1" | wc -c) -eq 0 ]] &&
        [[ $(tail -c 1 "$1" | wc -l) -eq 1 ]] || { native_error "not printable ASCII + LF: $1"; return 1; }
}

native_coq_list() {
    local name=$1 file=$2
    native_ascii "$file" || return 1
    printf 'Definition %s : list string := [\n' "$name"
    awk '{gsub(/"/, "\"\""); if(NR>1) printf ";\n"; printf "  \"%s\"", $0} END {printf "\n"}' "$file"
    printf '].\n'
}
