#!/bin/sh
# Test harness mechanics, not the C++L compiler or its semantics.
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/mock-cppl" <<'MOCK'
#!/bin/sh
set -eu
case "$1" in
    prove) ;;
    check) case "$3" in *-plain.cpp) exit 0;; *) exit 1;; esac;;
    *) exit 1;;
esac
test "$2" = -std=c++20
test -f "$3"
case "$3" in
    *bounded-refused.cpp) claim=bounded;;
    *call-refused.cpp) claim=bump_zero;;
    *law-refused.cpp) claim=identity_returns_input;;
    */showcase/*-refused.cpp) claim=${3##*/}; claim=${claim%-refused.cpp};;
    *)
        if [ "${MODE:-normal}" = no-proof ]; then exit 0; fi
        printf '%s:1:1: PROVEN example [obligation 123]: test\n' "$3"
        exit 0;;
esac
case "${MODE:-normal}" in
    syntax-error) printf 'syntax error\n' >&2; exit 1;;
    wrong-claim) claim=unrelated;;
    accepted) printf 'accepted\n'; exit 0;;
esac
printf '%s:1:1: UNRESOLVED claim '\''%s'\'' [obligation 123]: test\n' "$3" "$claim"
exit 1
MOCK
chmod +x "$tmp/mock-cppl"
CPPL="$tmp/mock-cppl" sh "$root/check-examples.sh"
for mode in no-proof syntax-error wrong-claim accepted; do
    if MODE="$mode" CPPL="$tmp/mock-cppl" sh "$root/check-examples.sh" > "$tmp/log" 2>&1; then
        printf 'Harness accepted invalid mock mode: %s\n' "$mode" >&2
        exit 1
    fi
done
if CPPL="$tmp/missing" sh "$root/check-examples.sh" > "$tmp/log" 2>&1; then
    printf 'Harness accepted missing executable\n' >&2; exit 1
fi
# Test immutable context generation in an isolated synthetic Git repository.
mkdir -p "$tmp/repo/ai"
cp "$root/generate-context.sh" "$tmp/repo/ai/"
cd "$tmp/repo"
git init -q
printf 'quick\ta.md\nfull\tb.md\n' > ai/context-manifest.tsv
printf 'alpha\n' > a.md
printf 'beta\n' > b.md
git add .
git -c user.name=Test -c user.email=test@example.invalid commit -qm base
rev=$(git rev-parse HEAD)
printf 'dirty\n' > a.md
sh ai/generate-context.sh quick "$rev" > "$tmp/quick"
sh ai/generate-context.sh full "$rev" > "$tmp/full"
sh ai/generate-context.sh full "$rev" > "$tmp/full-again"
cmp "$tmp/full" "$tmp/full-again"
grep -qx alpha "$tmp/quick"
! grep -qx beta "$tmp/quick"
! grep -qx dirty "$tmp/full"
grep -qx beta "$tmp/full"
# Missing documents must fail without emitting partial content.
printf 'quick\ta.md\nquick\tmissing.md\n' > ai/context-manifest.tsv
git add ai/context-manifest.tsv
git -c user.name=Test -c user.email=test@example.invalid commit -qm missing
if sh ai/generate-context.sh quick HEAD > "$tmp/partial" 2> "$tmp/log"; then
    printf 'Context generator accepted missing document\n' >&2; exit 1
fi
test ! -s "$tmp/partial"
if sh ai/generate-context.sh unknown HEAD > "$tmp/partial" 2> "$tmp/log"; then
    printf 'Context generator accepted invalid profile\n' >&2; exit 1
fi
# The offline archive, from a revision that holds what it names and one that does not.
cp "$root/export-toolkit.sh" ai/
mkdir -p docs skills tools/cppl-dev tools/cppl-mcp
for path in LICENSE.md README.md SECURITY.md llms.txt skills/README.md \
    docs/COMPATIBILITY.md docs/COOKBOOK.md docs/DEVELOPER_GUIDE.md docs/FAQ.md \
    docs/FOUNDATIONS.md docs/GRAMMAR.md docs/INSTALL.md docs/KERNEL.md \
    docs/QUICKSTART.md docs/SPEC.md docs/STATUS.md docs/TROUBLESHOOTING.md \
    docs/TRUST.md tools/cppl-dev/README.md tools/cppl-mcp/README.md; do
    printf 'committed\n' > "$path"
done
git add .
git -c user.name=Test -c user.email=test@example.invalid commit -qm toolkit
printf 'dirty\n' > docs/SPEC.md
printf 'private\n' > ai/untracked
sh ai/export-toolkit.sh HEAD "$tmp/toolkit.tar" 2> "$tmp/log"
test "$(git get-tar-commit-id < "$tmp/toolkit.tar")" = "$(git rev-parse HEAD)"
mkdir "$tmp/extracted"
tar -xf "$tmp/toolkit.tar" -C "$tmp/extracted"
grep -qx committed "$tmp/extracted/cppl-toolkit/docs/SPEC.md"
test ! -e "$tmp/extracted/cppl-toolkit/ai/untracked"
test ! -e "$tmp/extracted/cppl-toolkit/a.md"
cp "$tmp/toolkit.tar" "$tmp/kept.tar"
if sh ai/export-toolkit.sh HEAD "$tmp/toolkit.tar" 2> "$tmp/log"; then
    printf 'Export replaced an archive\n' >&2; exit 1
fi
cmp "$tmp/toolkit.tar" "$tmp/kept.tar"
if sh ai/export-toolkit.sh "$rev" "$tmp/incomplete.tar" 2> "$tmp/log"; then
    printf 'Export accepted a revision without the toolkit\n' >&2; exit 1
fi
test ! -e "$tmp/incomplete.tar"
printf 'Toolkit self-tests passed (mock compiler only).\n'
