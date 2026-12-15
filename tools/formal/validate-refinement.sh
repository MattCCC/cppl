#!/bin/sh
# Stage the entire checker output, including independently generated goals.
# Neither a crash nor a successful-looking output prefix can publish a result.
set -eu
[ "$#" -eq 3 ] || { echo 'usage: validate-refinement.sh <checker> <mode> <wire-file>' >&2; exit 2; }
case "$2" in --observe|--certify-scalar|--goals) lines=1;; --emit-rocq|--rocq-scalar) lines=;; *) exit 2;; esac
[ -f "$3" ] && [ "$(wc -c < "$3")" -le 134217728 ] || exit 2
work=$(mktemp -d "${TMPDIR:-/tmp}/cppl-refinement.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 2' HUP INT TERM
status=0
(
    # File size and stack limits are inherited by the extracted checker.
    f=$(ulimit -f)
    case "$f" in unlimited) ulimit -f 262144;; *[!0-9]*|'') exit 2;; *) if [ "$f" -gt 262144 ]; then ulimit -f 262144; fi;; esac
    stack=$(ulimit -H -s)
    case "$stack" in unlimited) stack=1048576;; *[!0-9]*|'') exit 2;; *) if [ "$stack" -gt 1048576 ]; then stack=1048576; fi;; esac
    ulimit -s "$stack"
    exec "$1" "$2" "$3"
) > "$work/result" || status=$?
[ "$status" -eq 0 ] || exit "$status"
[ "$(wc -c < "$work/result")" -le 134217728 ] || exit 2
[ "$(tail -c 1 "$work/result" | wc -l)" -eq 1 ] || exit 2
case "$2" in
  --observe) LC_ALL=C grep -Ex 'OBSERVATION-MATCH claims=[0-9]+ proven=[0-9]+ relative=[0-9]+ trusted=[0-9]+' "$work/result" >/dev/null;;
  --certify-scalar) LC_ALL=C grep -Ex 'SCALAR-FRAGMENT-CERTIFIED claims=[0-9]+ functions=[0-9]+' "$work/result" >/dev/null;;
  --goals) [ "$(head -c 18 "$work/result")" = '(R RefinementGoals' ] || exit 2;;
  *) [ "$(head -n 1 "$work/result")" = '(* Untrusted observation; checked by Rocq, not by the exporter. *)' ] || exit 2;;
esac
[ -z "$lines" ] || [ "$(wc -l < "$work/result")" -eq "$lines" ] || exit 2
cat "$work/result"
