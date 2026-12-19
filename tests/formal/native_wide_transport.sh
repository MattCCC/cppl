#!/usr/bin/env bash
# Feed the real disassembly and refused twins through the same extractor.
set -euo pipefail
symbol=$1
clone=$2
listing=$(cat)
matches() {
    awk -v symbol="$symbol" -v clone="$clone" -f tools/formal/native_wide.awk |
        cmp -s - formal/rocq/NativeX86Bytes.v
}
matches <<< "$listing" || { echo "native wide: unmodified object failed" >&2; exit 1; }
reject_edit() {
    local mutant
    mutant=$(sed "$1" <<< "$listing")
    [[ $mutant != "$listing" ]] || { echo "native wide: stale mutation $1" >&2; exit 1; }
    if matches <<< "$mutant" 2>/dev/null; then
        echo "native wide: accepted mutation $1" >&2
        exit 1
    fi
}
reject_edit 's/5cloneER/5cloneXX/'
reject_edit 's/0f 84 32 01/0f 84 33 01/'
reject_edit 's/49 89 d6/49 89 f6/'
reject_edit 's/48 c7 03 00/48 c7 03 01/'
reject_edit 's/0f 85 a9 00/0f 84 a9 00/'
reject_edit 's/48 83 c4 68/48 83 c4 60/'
reject_edit 's/48 89 43 10/48 89 43 18/'
reject_edit 's/c6 43 30 01/c6 43 30 00/'
reject_edit 's/49 8b 47 10/49 8b 47 18/'
reject_edit 's/0f 84 85 00/0f 84 84 00/'
reject_edit 's/49 1b 57 18/49 2b 57 18/'
reject_edit 's/0f 81 8e 00/0f 80 8e 00/'
reject_edit 's/linear.cpp:847$/linear.cpp:854/'
reject_edit '/48 89 50 18/d'
reject_edit '/49 1b 4e 18/p'
reject_edit 's/elf64-x86-64/elf32-i386/'
reject_edit '/linear.cpp:49$/p'
reject_edit '/49 2b 46 10/s/49 2b 46 10/R_X86_64_32/'
printf '%s\n' 'Wide byte transport rejected all eighteen mutations.'
