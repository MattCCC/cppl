#!/usr/bin/env bash
# Feed the real disassembly and refused twins through the same extractor.
set -euo pipefail
symbol=$1
clone=$2
listing=$(cat)
matches() {
    local candidate
    candidate=$(cat) || return 1
    awk -v symbol="$symbol" -v clone="$clone" -f tools/formal/native_wide.awk <<< "$candidate" |
        cmp -s - formal/rocq/NativeX86Bytes.v || return 1
    awk -v symbol="$symbol" -v clone="$clone" -v tree=1 -f tools/formal/native_wide.awk <<< "$candidate" |
        cmp -s - formal/rocq/NativeX86Traversal.v || return 1
    awk -v symbol="$symbol" -v clone="$clone" -v tree=2 -f tools/formal/native_wide.awk <<< "$candidate" |
        cmp -s - formal/rocq/NativeX86Diagnostics.v || return 1
    awk -v symbol="$symbol" -v clone="$clone" -v tree=3 -f tools/formal/native_wide.awk <<< "$candidate" |
        cmp -s - formal/rocq/NativeX86ErrorBytes.v
}
matches <<< "$listing" || { echo "native wide: unmodified object failed" >&2; exit 1; }
rejected=0
reject_edit() {
    local mutant
    mutant=$(sed "$1" <<< "$listing")
    [[ $mutant != "$listing" ]] || { echo "native wide: stale mutation $1" >&2; exit 1; }
    if matches <<< "$mutant" 2>/dev/null; then
        echo "native wide: accepted mutation $1" >&2
        exit 1
    fi
    rejected=$((rejected + 1))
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
reject_edit 's/linear_builder.hpp:859$/linear_builder.hpp:866/'
reject_edit 's/linear_builder.hpp:866$/linear_builder.hpp:859/'
reject_edit 's/6insertIRKj/6insertIRKl/'
reject_edit 's/6removeER/6removeEX/'
reject_edit '/R_X86_64_PLT32.*6insertIRKj/d'
reject_edit '/R_X86_64_PLT32.*6removeER/p'
reject_edit 's/48 8b 52 20/48 8b 52 28/'
reject_edit 's/48 09 d1/48 21 d1/'
reject_edit 's/49 8b 47 28/49 8b 47 20/'
reject_edit 's/4c 8b 79 30/4c 8b 79 28/'
reject_edit 's/74 ee/75 ee/'
reject_edit 's/eb 94/eb 95/'
reject_edit '/48 89 50 18/d'
reject_edit '/49 1b 4e 18/p'
reject_edit 's/elf64-x86-64/elf32-i386/'
reject_edit '/linear_builder.hpp:40$/p'
reject_edit '/49 2b 46 10/s/49 2b 46 10/R_X86_64_32/'
reject_edit 's/bf 35 00 00 00/bf 34 00 00 00/'
reject_edit 's/bf 38 00 00 00/bf 37 00 00 00/'
reject_edit 's/4c 89 74 24 20/4c 89 74 24 28/'
reject_edit 's/4c 8d 74 24 50/4c 8d 74 24 58/'
reject_edit 's/_Znwm-0x4/_Znam-0x4/'
reject_edit '/R_X86_64_PLT32.*_Znwm-0x4/d'
reject_edit '/R_X86_64_PLT32.*_Znwm-0x4/p'
reject_edit 's/67 65 72 73/67 65 72 72/'
reject_edit 's/c6 40 37 00/c6 40 37 01/'
reject_edit 's/c6 43 30 00/c6 43 30 01/'
reject_edit '/R_X86_64_PC32.*\.L.str.22/d'
reject_edit '/R_X86_64_PC32.*\.L.str.27/p'
reject_edit 's/\.L.str.27+0x1c/.L.str.27+0xc/'
reject_edit '/\.rodata.str1.1.*\.L.str.22$/d'
reject_edit '/\.rodata.str1.1.*\.L.str.27$/p'
reject_edit '/^Contents of section .rodata.str1.1:/,/^Disassembly/s/61726974\|72697468\|6974686d\|74686d65/00000000/g'
[[ $rejected == 45 ]] || { echo "native wide: missing transport check" >&2; exit 1; }
printf 'Wide byte transport rejected all %d mutations.\n' "$rejected"
