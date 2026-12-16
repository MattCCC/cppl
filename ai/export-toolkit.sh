#!/bin/sh
# Writes the toolkit, the skills and the documentation of one committed revision
# as a tar archive, for use without the repository or a network. Git records the
# commit in the archive (`git get-tar-commit-id`).
set -eu
if [ "$#" -ne 2 ]; then
    printf 'Usage: sh ai/export-toolkit.sh REVISION NEW_ARCHIVE.tar\n' >&2
    exit 2
fi
case "$2" in /*) output=$2;; *) output=$PWD/$2;; esac
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
cd "$root"
revision=$(git rev-parse --verify --end-of-options "$1^{commit}")
if [ -e "$output" ] || [ -L "$output" ]; then
    printf 'Already exists: %s\n' "$output" >&2
    exit 2
fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
# Named one by one, so nothing is exported that was not meant to be. Git fails
# when the revision lacks one, and reads no file of the working tree.
git archive --format=tar --prefix=cppl-toolkit/ "$revision" -- \
    LICENSE.md README.md SECURITY.md llms.txt skills ai \
    docs/COMPATIBILITY.md docs/COOKBOOK.md docs/DEVELOPER_GUIDE.md docs/FAQ.md \
    docs/FOUNDATIONS.md docs/GRAMMAR.md docs/INSTALL.md docs/KERNEL.md \
    docs/QUICKSTART.md docs/SPEC.md docs/STATUS.md docs/TROUBLESHOOTING.md \
    docs/TRUST.md tools/cppl-dev/README.md tools/cppl-mcp/README.md > "$tmp/toolkit.tar"
# Written only once it is whole, and never over a file that appeared meanwhile.
(set -C; cat "$tmp/toolkit.tar" > "$output")
printf 'Exported the toolkit of %s\n' "$revision" >&2
