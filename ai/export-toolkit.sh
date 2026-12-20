#!/bin/sh
# Writes the toolkit, the skills and the documentation of one committed revision
# as a tar archive, for use without the repository or a network. Git records the
# commit in the archive (`git get-tar-commit-id`).
set -eu
if [ "$#" -eq 1 ] && [ "$1" = --list ]; then
    list=true
elif [ "$#" -eq 2 ]; then
    list=false
    ref=$1
    case "$2" in /*) output=$2;; *) output=$PWD/$2;; esac
else
    printf 'Usage: sh ai/export-toolkit.sh --list | REVISION NEW_ARCHIVE.tar\n' >&2
    exit 2
fi
# Literal leaf paths only. A pathspec that becomes a directory at another
# revision would otherwise include all its descendants.
set -- \
    LICENSE.md \
    README.md \
    SECURITY.md \
    ai/README.md \
    ai/benchmark/README.md \
    ai/benchmark/tasks/cases.json \
    ai/check-examples.sh \
    ai/context-manifest.tsv \
    ai/examples/bounded-ok.cpp \
    ai/examples/bounded-refused.cpp \
    ai/examples/call-ok.cpp \
    ai/examples/call-refused.cpp \
    ai/examples/law-ok.cpp \
    ai/examples/law-refused.cpp \
    ai/export-toolkit.sh \
    ai/generate-context.sh \
    ai/showcase/README.md \
    ai/showcase/addition-fixed.cpp \
    ai/showcase/addition-plain.cpp \
    ai/showcase/addition-refused.cpp \
    ai/showcase/clamp-fixed.cpp \
    ai/showcase/clamp-plain.cpp \
    ai/showcase/clamp-refused.cpp \
    ai/showcase/division-fixed.cpp \
    ai/showcase/division-plain.cpp \
    ai/showcase/division-refused.cpp \
    ai/showcase/withdraw-fixed.cpp \
    ai/showcase/withdraw-plain.cpp \
    ai/showcase/withdraw-refused.cpp \
    ai/starter-cmake/CMakeLists.txt \
    ai/starter-cmake/README.md \
    ai/starter-cmake/check-runtime.cmake \
    ai/starter-cmake/create.sh \
    ai/starter-cmake/verify.cmake \
    ai/starter/.gitignore \
    ai/starter/AGENTS.md \
    ai/starter/Makefile \
    ai/starter/README.md \
    ai/starter/main.cpp \
    ai/tests/self-test.sh \
    docs/COMPATIBILITY.md \
    docs/COOKBOOK.md \
    docs/DEVELOPER_GUIDE.md \
    docs/FAQ.md \
    docs/FOUNDATIONS.md \
    docs/GRAMMAR.md \
    docs/INSTALL.md \
    docs/KERNEL.md \
    docs/QUICKSTART.md \
    docs/SPEC.md \
    docs/STATUS.md \
    docs/TROUBLESHOOTING.md \
    docs/TRUST.md \
    llms.txt \
    skills/EVALS.md \
    skills/README.md \
    skills/cppl-build-code/SKILL.md \
    skills/cppl-migrate-code/SKILL.md \
    skills/cppl-prove-code/SKILL.md \
    skills/cppl-review-code/SKILL.md \
    skills/cppl-write-code/SKILL.md \
    skills/cppl-write-code/references/patterns.md \
    tools/cppl-dev/README.md \
    tools/cppl-mcp/README.md
if [ "$list" = true ]; then
    printf '%s\n' "$@" NOTICE.md
    exit 0
fi
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
cd "$root"
revision=$(git rev-parse --verify --end-of-options "$ref^{commit}")
if [ -e "$output" ] || [ -L "$output" ]; then
    printf 'Already exists: %s\n' "$output" >&2
    exit 2
fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
# Older revisions predate the separate project notice.
if git cat-file -e "$revision:NOTICE.md" 2>/dev/null; then
    set -- "$@" NOTICE.md
fi
git --literal-pathspecs ls-tree "$revision" -- "$@" > "$tmp/tree"
awk '$1 !~ /^100(644|755)$/ || $2 != "blob" {exit 1}' "$tmp/tree"
test "$(wc -l < "$tmp/tree")" -eq "$#"
git --literal-pathspecs archive --format=tar --prefix=cppl-toolkit/ "$revision" -- "$@" > "$tmp/toolkit.tar"
# Attributes such as export-ignore must not silently drop a required file.
printf 'cppl-toolkit/%s\n' "$@" | LC_ALL=C sort > "$tmp/wanted"
tar -tf "$tmp/toolkit.tar" > "$tmp/inventory"
sed '/\/$/d' "$tmp/inventory" | LC_ALL=C sort > "$tmp/actual"
cmp "$tmp/wanted" "$tmp/actual"
# Written only once it is whole, and never over a file that appeared meanwhile.
(set -C; cat "$tmp/toolkit.tar" > "$output")
printf 'Exported the toolkit of %s\n' "$revision" >&2
