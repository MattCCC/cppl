#!/bin/sh
# M6: canonical C++ evidence -> typed data -> independent extracted checker.
# No native proof acceptance, generated source compilation or Coq startup per input.
set -eu
if [ "$#" -ne 3 ] && [ "$#" -ne 4 ]; then
    echo 'usage: replay.sh <evidence-file> <cppl-coq-replay> <cppl-coq-checker> [expected-inventory]' >&2
    exit 2
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/cppl-coq-replay.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 2' HUP INT TERM
# Bound staged output while the child runs, not just after it exits.
# Keep a stricter inherited limit. POSIX shells use 512-byte blocks,
# some shells use KiB; the exact byte bound is checked below.
bounded_output() (
    current=$(ulimit -f) || exit 2
    case "$current" in
        unlimited) ulimit -f 262144 || exit 2 ;;
        *[!0-9]*|'') exit 2 ;;
        *) if [ "$current" -gt 262144 ]; then ulimit -f 262144 || exit 2; fi ;;
    esac
    # The extracted checker recurses along the wire's lists: a 64 MiB wire
    # overflows the usual 8 MiB stack. Allow up to 1 GiB, or the hard limit.
    stack=$(ulimit -H -s) || exit 2
    case "$stack" in
        unlimited) stack=1048576 ;;
        *[!0-9]*|'') exit 2 ;;
        *) if [ "$stack" -gt 1048576 ]; then stack=1048576; fi ;;
    esac
    ulimit -s "$stack" || exit 2
    exec "$@"
)
status=0
if [ "$#" -eq 4 ]; then
    bounded_output "$2" --with-inventory "$4" "$1" > "$work/evidence.wire" || status=$?
else
    bounded_output "$2" "$1" > "$work/evidence.wire" || status=$?
fi
case "$status" in
    0) ;;
    3) echo 'REFUSED'; exit 1 ;;
    *) exit 2 ;;
esac
[ "$(wc -c < "$work/evidence.wire")" -le 134217728 ] || exit 2
[ "$(tail -c 1 "$work/evidence.wire" | wc -l)" -eq 1 ] || exit 2
# Stage the complete report. A crashed checker must not leak a successful
# prefix, and only a fully completed rejection may publish its verdicts.
status=0
if [ "$#" -eq 4 ]; then
    bounded_output "$3" --inventory "$work/evidence.wire" > "$work/result" || status=$?
else
    bounded_output "$3" "$work/evidence.wire" > "$work/result" || status=$?
fi
case "$status" in
    0|1)
        bound=0
        if [ "$#" -eq 4 ]; then bound=1; fi
        [ "$(wc -c < "$work/result")" -le 134217728 ] || exit 2
        [ "$(tail -c 1 "$work/result" | wc -l)" -eq 1 ] || exit 2
        LC_ALL=C awk -v status="$status" -v bound="$bound" \
            -f "$(dirname "$0")/replay-names.awk" \
            -f "$(dirname "$0")/replay-report-check.awk" "$work/evidence.wire" "$work/result" || exit 2
        cat "$work/result"
        exit "$status" ;;
    *) exit 2 ;;
esac
