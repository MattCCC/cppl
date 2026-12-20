#!/usr/bin/env bash
# Read the compiler dump once and keep only the four records under test.
set -euo pipefail
parser=tools/formal/native_container_layout.awk
model=formal/rocq/NativeX86Containers.v
records=$(awk -v select=1 -f "$parser") || {
    echo 'Missing, duplicate or unrecognized Clang container layout.' >&2
    exit 1
}
matches() {
    awk -f "$parser" | cmp -s - "$model"
}
if ! matches <<< "$records"; then
    echo 'Clang container offsets differ from NativeX86Containers.v.' >&2
    exit 1
fi

rejected=0
reject() {
    local changed=$1
    if [[ $changed == "$records" ]] || matches <<< "$changed"; then
        echo "Container transport mutation $((rejected + 1)) was ineffective." >&2
        exit 1
    fi
    rejected=$((rejected + 1))
}

for field in data_ size_ capacity_ row first second left right parent height; do
    reject "$(sed -E "/ $field\$/s/^ *[0-9]+/999/" <<< "$records")"
done
reject "$(sed 's/sizeof=32/sizeof=40/g' <<< "$records")"
reject "$(sed 's/align=16/align=8/g' <<< "$records")"
reject "$(sed 's/const unsigned int first/const int first/' <<< "$records")"
reject "$(sed '/ data_$/d' <<< "$records")"
reject "$(sed '/ height$/p' <<< "$records")"
reject "$(sed '/FrameBuffer<.*Assumption>/d' <<< "$records")"
reject "$records"$'\n'"$records"
printf 'Container layout transport rejected all %d mutations.\n' "$rejected"
