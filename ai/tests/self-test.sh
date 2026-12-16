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
printf 'Toolkit self-tests passed (mock compiler only).\n'
