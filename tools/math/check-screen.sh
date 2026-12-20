#!/usr/bin/env bash
# Isolated negative controls, never candidates for admission.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${1:?scratch directory}/screen-test.XXXXXXXX")
printf 'Scratch %s\n' "$work" >&2
printf '%s\n' \
    'law math_guard(@Z x) expects ((x >= 0)) proves (((x + 1) > 0));' \
    'law math_lost(@Z x) proves (((x + 1) > 0));' \
    'law math_extra(@Z x, @Z y) expects (((x >= 0) && (y >= 0))) proves ((x >= 0));' \
    'law math_empty(@N x) expects ((x < 0)) proves ((x == 0));' \
    'law math_partial(@N x) proves (((x - 1) >= 0));' \
    'law math_div(@Z x) proves (((x == 0) ? true : ((x / x) == 1)));' \
    'law math_mod(@Z x) proves (((x % 3) == (x - (3 * (x / 3)))));' \
    'law math_undefined(@Z x) proves (((x / 0) == 2));' \
    'law math_cast(@Z x) proves ((@N(x) >= 0));' \
    'law math_choice(bool b) proves ((b || (!b)));' \
    'law math_set(@Set<@Z> s) proves (false);' \
    'law math_large(@Z x) proves (((x * 32000) <= 32000));' |
    awk -F'[ (]' '{print "test\t" $2 "\t" $0}' > "$work/input"
mode=${2:-cpu}
[[ $mode == compare || $mode == cpu ]] || exit 2
run=$(bash "$here/screen.sh" "$work/input" "$work" "$mode" 8)
printf '%s\n' sampled counterexample unwitnessed-guard no-witness sampled sampled sampled \
    no-witness sampled sampled unsupported sampled | cmp - <(cut -f3 "$run/results")
awk -F '\t' '
    NR==2 && $4!="x=-128" {exit 2}
    NR==3 && $5!=2 {exit 2}
    (NR==5 || NR==8 || NR==9 || NR==12) && $6!="partial" {exit 2}
    (NR==6 || NR==7 || NR==10) && $6!="complete-grid" {exit 2}
    END{if(NR!=12)exit 2}' "$run/results"
# Reject malformed dimensions, unsafe shifts, out-of-bounds branches and truncation.
for mutation in dimensions shift branch truncated; do
    cp "$run/programs" "$work/bad"
    case "$mutation" in
        dimensions) printf '\161\000\000\000' | dd of="$work/bad" conv=notrunc status=none ;;
        shift) printf '\001\040\010\000' | dd of="$work/bad" bs=1 seek=64 conv=notrunc status=none ;;
        branch) printf '\023\000\000\377' | dd of="$work/bad" bs=1 seek=72 conv=notrunc status=none ;;
        truncated) truncate -s -1 "$work/bad" ;;
    esac
    if "$run/cpu" < "$work/bad" > /dev/null 2> "$work/error"; then exit 2; fi
    grep -q '^screen: invalid' "$work/error"
done
echo "Screen controls passed"
