# Shared by the two D1 consumers. Authenticate all seven fields, including
# universe annotations, proof arguments, instance terms and proof edges.
# For a subset (or a mutated test), join against the full pinned partition.
decode_family() {
    [[ $# == 4 ]] || exit 2
    local ns=$1 digest=$2 input out=$4 common root work public reference
    common=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
    root=$(cd "$common/../../../.." && pwd)
    input=$(realpath -e "$3")
    [[ -f $input && $(wc -c < "$input") -le 8388608 ]] || exit 2
    mkdir -p -- "$(dirname "$out")"
    mkdir -m 700 -- "$out"
    out=$(cd "$out" && pwd)
    touch "$out"/{candidates,origins,rejected}.tsv
    [[ -s $input ]] || return 0
    mkdir -p "$root/tmp/families"
    work=$(mktemp -d "$root/tmp/families/d1.XXXXXXXX")
    head -c 8388609 "$input" > "$work/input"
    [[ $(wc -c < "$work/input") -le 8388608 ]] || exit 2
    reference=$work/input
    if [[ $(sort "$reference" | sha256sum | cut -d' ' -f1) != "$digest" ]]; then
        public=${CPPL_MATH_INPUT:-$root/tmp/math-input}/math-public.ir
        reference=$work/reference
        grep -a "^D1"$'\tlean\t'"$ns\\." "$public" | head -c 8388609 > "$reference"
        [[ $(sort "$reference" | sha256sum | cut -d' ' -f1) == "$digest" ]] || exit 2
    fi
    # mawk rejects next inside a function. Resume after the failed record
    # only on our explicit status, retaining duplicate checks across restarts.
    (
        cd "$out"
        local -a extra=()
        if [[ $ns == Multiset ]]; then
            extra=(-f "$common/divisibility.awk" -f "$common/composition.awk" -f "$common/folds.awk")
        else
            extra=(-f "$here/comparison.awk" -f "$here/effects.awk")
        fi
        local skip='function skip_record() { next }' offset=0 resume
        if ! awk "$skip" </dev/null 2>/dev/null; then
            skip='function skip_record() { print FNR > "resume"; exit 42 }'
        fi
        while true; do
            if awk -F '\t' -v ns="$ns" -v offset="$offset" -f /dev/stdin \
                -f "$common/d1.awk" "${extra[@]}" -f "$here/decode.awk" "$reference" "$work/input" <<< "$skip"; then
                break
            else
                [[ $? == 42 ]] || exit 2
            fi
            read -r resume < resume
            [[ $resume =~ ^[1-9][0-9]*$ && $resume -gt $offset ]] || exit 2
            offset=$resume
        done
    )
}
