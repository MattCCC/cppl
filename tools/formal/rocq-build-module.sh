#!/usr/bin/env bash
# One full proof compilation. The DAG guarantees imports are complete first.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$here/rocq-build-hash.sh"
m=$1; shift
# A downstream key includes the actual imported .vo identity as well as its
# source/dependency key. A rebuild with a different object invalidates users.
key=$({
    printf '%s\n%s\n' "$CPPL_COQ_BUILD_FINGERPRINT" "$m"
    coq_hash_file "$m.v" || exit 1
    for d in "$@"; do
        [[ -s $d.key && -s $d.vo && -s $d.manifest ]] || { echo "missing compiled dependency: $d" >&2; exit 1; }
        printf '%s %s ' "$d" "$(cat "$d.key")"
        # The worker which has just completed this dependency checked the bytes.
        sed -n "1p" "$d.manifest"
    done
} | coq_hash_stream)
files=("$m.vo" "$m.glob" "$m.out" "$m.err")
manifest() {
    local dir=$1 f hash
    for f in "${files[@]}"; do
        [[ -f $dir/$f && ! -L $dir/$f ]] || return 1
        hash=$(coq_hash_file "$dir/$f") || return 1
        [[ $hash =~ ^[0-9a-f]{64}$ ]] || return 1
        printf '%s %s\n' "$hash" "$f"
    done
}
valid() {
    local dir=$1 actual
    [[ -s $dir/$m.vo && -f $dir/$m.key && -f $dir/$m.manifest ]] || return 1
    [[ $(cat "$dir/$m.key") == "$key" ]] || return 1
    actual=$(manifest "$dir") || return 1
    [[ $actual == "$(cat "$dir/$m.manifest")" ]]
}
mark() {
    printf '%s\t%s\t%s\n' "$1" "$2" "$m" > ".coq-visited.$m"
    printf 'Rocq %s: %s (%ss)\n' "$m" "$2" "$1"
}
if [[ $CPPL_COQ_BUILD_CLEAN == 0 ]] && valid .; then
    mark 0 local
    exit 0
fi
rm -f -- "$m.key" "$m.manifest" "$m.vo" "$m.vos" "$m.vok" "$m.glob" "$m.out" "$m.err"
cache=$CPPL_COQ_BUILD_CACHE
entry=''
if [[ -n $cache ]]; then
    entry="$cache/$key"
    if valid "$entry"; then
        # Revalidate after copying, before publishing a usable local key.
        for f in "${files[@]}" "$m.manifest"; do cp "$entry/$f" "$f"; done
        if restored=$(manifest .) && [[ $restored == "$(cat "$m.manifest")" ]]; then
            printf '%s\n' "$key" > "$m.key"
            mark 0 shared
            exit 0
        fi
        rm -f -- "$m.manifest" "${files[@]}"
    fi
fi
flags=(-q -Q . CppL)
if [[ $CPPL_COQ_BUILD_PROFILE == 1 ]]; then flags+=(-time); fi
printf 'Rocq %s: compiling\n' "$m"
TIMEFORMAT='%3R'
if { time "$CPPL_COQ_BUILD_COQC" "${flags[@]}" "$m.v" > "$m.out" 2> "$m.err"; } 2> "$m.seconds"; then
    [[ -s $m.vo ]] || { echo "coqc produced no full object for $m" >&2; exit 1; }
    manifest . > "$m.manifest"
    printf '%s\n' "$key" > "$m.key"
else
    mark "$(cat "$m.seconds")" failed
    cat "$m.out"; cat "$m.err" >&2
    echo "Rocq compilation failed: $m (logs: $PWD/$m.out, $PWD/$m.err)" >&2
    exit 1
fi
mark "$(cat "$m.seconds")" compiled
# Publish complete objects atomically. Concurrent writers do not wait and do
# not overwrite a published entry. A killed writer can only leave a cache miss.
if [[ -n $entry && ! -e $entry ]] && mkdir "$entry.lock" 2>/dev/null; then
    tmp=''
    release() { if [[ -n $tmp ]]; then rm -rf -- "$tmp"; fi; rmdir "$entry.lock" 2>/dev/null || true; }
    trap release EXIT
    if [[ ! -e $entry ]]; then
        tmp=$(mktemp -d "$cache/.tmp.XXXXXXXX")
        for f in "${files[@]}" "$m.manifest" "$m.key"; do cp "$f" "$tmp/$f"; done
        mv "$tmp" "$entry"
        tmp=''
    fi
fi
