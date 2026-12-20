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
    # Keep paths out of awk -v escape processing.
    (cd "$out" && awk -F '\t' -v ns="$ns" -f "$common/d1.awk" -f "$here/decode.awk" \
        "$reference" "$work/input")
}
