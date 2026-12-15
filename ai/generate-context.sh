#!/bin/sh
# Emit an immutable, reproducible documentation bundle to stdout.
set -eu
if [ "$#" -gt 2 ]; then
    printf 'Usage: %s [quick|full] [git-revision]\n' "$0" >&2
    exit 2
fi
profile=${1:-quick}
case "$profile" in quick|full) ;; *) printf 'Invalid profile: %s\n' "$profile" >&2; exit 2;; esac
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
cd "$root"
revision=$(git rev-parse --verify --end-of-options "${2:-HEAD}^{commit}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
git show "$revision:ai/context-manifest.tsv" > "$tmp/manifest"
tab=$(printf '\t')
# Stage the whole output so a missing required file cannot yield a valid-looking partial bundle.
{
    printf '# C++L documentation context\n\nProfile: %s\nSource commit: %s\n\n' "$profile" "$revision"
    printf '%s\n' 'Non-normative aggregation. Original document authority and trust boundaries remain unchanged.'
    seen=0
    while IFS="$tab" read -r tier path; do
        case "$tier" in quick|full) ;; *) printf 'Invalid manifest tier: %s\n' "$tier" >&2; exit 1;; esac
        case "$path" in ''|/*|../*|*/../*|*/..|*:*|*\\*) printf 'Invalid manifest path: %s\n' "$path" >&2; exit 1;; esac
        if [ "$profile" = quick ] && [ "$tier" = full ]; then continue; fi
        printf '\n---\n\nSource: %s @ %s\n\n' "$path" "$revision"
        git show "$revision:$path"
        printf '\n'
        seen=$((seen + 1))
    done < "$tmp/manifest"
    test "$seen" -gt 0
} > "$tmp/context"
cat "$tmp/context"
