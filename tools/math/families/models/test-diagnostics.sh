#!/usr/bin/env bash
# Only replay metadata. Opaque row tokens are not mathematical statements.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
mkdir "${1:?new scratch directory}"
cd "$1"
mkdir part.work
printf '%s\n' $'a\tfirst\tA' $'b\tsecond\tB' $'c\tthird\tC' > part
printf '%s\n' $'kernel-rejection\tb\tsecond\tB' $'cpp-semantic\ta\tfirst\tA' \
    $'cpp-semantic\tc\tthird\tC' > part.work/diagnosed
sort part.work/diagnosed > rejected
printf "%s\n" "batch.cpp:2:1: error [kernel-rejection]: mathematical declaration 'second': unresolved" \
    > part.work/diagnostics.1
printf "%s\n" "batch.cpp:2:6: error [cpp-semantic]: unknown 'local'" \
    "batch.cpp:1:4: error [cpp-semantic]: unknown 'local'" \
    "batch.cpp:1:9: error [cpp-semantic]: unknown 'local'" > part.work/diagnostics.2
measure() {
    printf '%s\n' part.work/diagnosed | awk -f "$here/diagnostics.awk" "$1" - > actual
}
measure rejected
printf '%s\n' $'second\tunresolved\tpart.work/diagnostics.1' \
    "first"$'\t'"unknown 'local'"$'\tpart.work/diagnostics.2' \
    "third"$'\t'"unknown 'local'"$'\tpart.work/diagnostics.2' | cmp - actual
sed 's/third/first/' rejected > duplicated
if measure duplicated; then exit 1; fi
sed 's/third/altered/' rejected > missing
if measure missing; then exit 1; fi
sed 's/second/first/' part.work/diagnostics.1 > bad
cp bad part.work/diagnostics.1
if measure rejected; then exit 1; fi
printf '%s\n' "batch.cpp:4:1: error [kernel-rejection]: unresolved" > part.work/diagnostics.1
if measure rejected; then exit 1; fi
printf '%s\n' $'a\tfirst\tA' > part
printf '%s\n' $'resource-limit\ta\tfirst\tA' > part.work/diagnosed
: > part.work/diagnostics.1
measure part.work/diagnosed
printf '%s\n' $'first\tresource-limit\tpart.work/diagnostics.1' | cmp - actual
echo "diagnostic attribution and rejection mutations passed"
