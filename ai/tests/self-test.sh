#!/bin/sh
# Test harness mechanics, not the CPPL compiler or its semantics.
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
git config --local commit.gpgSign false
mkdir docs
printf 'quick\tllms.txt\nfull\tdocs/SPEC.md\n' > ai/context-manifest.tsv
printf 'alpha\n' > llms.txt
printf 'beta\n' > docs/SPEC.md
git add .
git -c user.name=Test -c user.email=test@example.invalid commit -qm base
rev=$(git rev-parse HEAD)
printf 'dirty\n' > llms.txt
sh ai/generate-context.sh quick "$rev" > "$tmp/quick"
sh ai/generate-context.sh full "$rev" > "$tmp/full"
sh ai/generate-context.sh full "$rev" > "$tmp/full-again"
cmp "$tmp/full" "$tmp/full-again"
grep -qx alpha "$tmp/quick"
! grep -qx beta "$tmp/quick" || { echo "the quick context holds the text of the full one" >&2; exit 1; }
! grep -qx dirty "$tmp/full" || { echo "the context holds text that is not committed" >&2; exit 1; }
grep -qx beta "$tmp/full"
# Missing documents must fail without emitting partial content.
printf 'quick\tllms.txt\nquick\tdocs/QUICKSTART.md\n' > ai/context-manifest.tsv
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
# Construct every required leaf, then add tracked and untracked bystanders.
sh ai/export-toolkit.sh --list > "$tmp/list"
while IFS= read -r path; do
    case "$path" in
        ai/export-toolkit.sh|ai/generate-context.sh) continue ;;
        ai/context-manifest.tsv) cp "$root/context-manifest.tsv" ai/; continue ;;
    esac
    mkdir -p "$(dirname "$path")"
    printf 'committed\n' > "$path"
done < "$tmp/list"
printf 'local\n' > ai/.env
printf 'local\n' > skills/cppl-write-code/notes.md
mkdir skills/cppl-extra
printf 'local\n' > skills/cppl-extra/SKILL.md
git add .
git -c user.name=Test -c user.email=test@example.invalid commit -qm toolkit
sh ai/generate-context.sh full HEAD > "$tmp/complete"
grep -q 'Source: tools/cppl-mcp/README.md' "$tmp/complete"
printf 'dirty\n' > docs/SPEC.md
printf 'private\n' > ai/untracked
sh ai/export-toolkit.sh HEAD "$tmp/toolkit.tar" 2> "$tmp/log"
test "$(git get-tar-commit-id < "$tmp/toolkit.tar")" = "$(git rev-parse HEAD)"
mkdir "$tmp/extracted"
tar -xf "$tmp/toolkit.tar" -C "$tmp/extracted"
grep -qx committed "$tmp/extracted/cppl-toolkit/docs/SPEC.md"
test ! -e "$tmp/extracted/cppl-toolkit/ai/untracked"
test ! -e "$tmp/extracted/cppl-toolkit/ai/.env"
test ! -e "$tmp/extracted/cppl-toolkit/skills/cppl-write-code/notes.md"
test ! -e "$tmp/extracted/cppl-toolkit/skills/cppl-extra"
test -f "$tmp/extracted/cppl-toolkit/NOTICE.md"
test -f "$tmp/extracted/cppl-toolkit/skills/cppl-write-code/references/patterns.md"
cp "$tmp/toolkit.tar" "$tmp/kept.tar"
if sh ai/export-toolkit.sh HEAD "$tmp/toolkit.tar" 2> "$tmp/log"; then
    printf 'Export replaced an archive\n' >&2; exit 1
fi
cmp "$tmp/toolkit.tar" "$tmp/kept.tar"
if sh ai/export-toolkit.sh "$rev" "$tmp/incomplete.tar" 2> "$tmp/log"; then
    printf 'Export accepted a revision without the toolkit\n' >&2; exit 1
fi
test ! -e "$tmp/incomplete.tar"
printf 'quick\tai/.env\n' > ai/context-manifest.tsv
mv docs/SPEC.md docs/old.md
ln -s old.md docs/SPEC.md
git add .
git -c user.name=Test -c user.email=test@example.invalid commit -qm unexpected
if sh ai/generate-context.sh quick HEAD > "$tmp/partial" 2> "$tmp/log"; then
    printf 'Context generator accepted unrelated tracked input\n' >&2; exit 1
fi
test ! -s "$tmp/partial"
if sh ai/export-toolkit.sh HEAD "$tmp/linked.tar" 2> "$tmp/log"; then
    printf 'Export accepted a symbolic link\n' >&2; exit 1
fi
test ! -e "$tmp/linked.tar"
printf 'Toolkit self-tests passed (mock compiler only).\n'
