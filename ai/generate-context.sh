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
# Never let a revision select arbitrary Git objects. Check the mode before
# reading any bytes, including those of the manifest itself.
document() {
    case "$(git --literal-pathspecs ls-tree "$revision" -- "$1")" in
        "100644 blob "*) git cat-file blob "$revision:$1" ;;
        *) printf 'Missing or invalid document: %s\n' "$1" >&2; return 1 ;;
    esac
}
document ai/context-manifest.tsv > "$tmp/manifest"
awk -F '\t' 'NF != 2 || $1 !~ /^(quick|full)$/ || seen[$2]++ {exit 1}' "$tmp/manifest"
tab=$(printf '\t')
# Stage the whole output so a missing required file cannot yield a valid-looking partial bundle.
{
    printf '# C++L documentation context\n\nProfile: %s\nSource commit: %s\n\n' "$profile" "$revision"
    printf '%s\n' 'Non-normative aggregation. Original document authority and trust boundaries remain unchanged.'
    seen=0
    while IFS="$tab" read -r tier path || [ -n "$tier$path" ]; do
        case "$tier/$path" in
            quick/llms.txt|\
            quick/docs/QUICKSTART.md|\
            quick/ai/README.md|\
            quick/skills/README.md|\
            quick/skills/cppl-write-code/SKILL.md|\
            quick/skills/cppl-prove-code/SKILL.md|\
            quick/skills/cppl-write-code/references/patterns.md|\
            full/skills/cppl-migrate-code/SKILL.md|\
            full/skills/cppl-review-code/SKILL.md|\
            full/skills/cppl-build-code/SKILL.md|\
            full/skills/EVALS.md|\
            full/tools/cppl-dev/README.md|\
            full/tools/cppl-mcp/README.md|\
            full/docs/COOKBOOK.md|\
            full/docs/TROUBLESHOOTING.md|\
            full/docs/STATUS.md|\
            full/docs/DEVELOPER_GUIDE.md|\
            full/docs/SPEC.md|\
            full/docs/GRAMMAR.md|\
            full/docs/TRUST.md|\
            full/docs/COMPATIBILITY.md|\
            full/docs/INSTALL.md|\
            full/docs/FOUNDATIONS.md|\
            full/docs/KERNEL.md) ;;
            *) printf 'Unlisted context entry: %s\n' "$path" >&2; exit 1 ;;
        esac
        if [ "$profile" = quick ] && [ "$tier" = full ]; then continue; fi
        printf '\n---\n\nSource: %s @ %s\n\n' "$path" "$revision"
        document "$path"
        printf '\n'
        seen=$((seen + 1))
    done < "$tmp/manifest"
    test "$seen" -gt 0
} > "$tmp/context"
cat "$tmp/context"
