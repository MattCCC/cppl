#!/usr/bin/env bash
# Drive a deterministic peer and the actual editor server. No latency thresholds.
set -euo pipefail
export LC_ALL=C

send_frame() {
    printf 'content-length: %d\r\n\r\n%s' "${#1}" "$1"
}

if [[ $1 == peer ]]; then
    [[ $2 == "one argument" ]]
    while IFS= read -r header; do
        bytes=${header#Content-Length: }
        IFS= read -r blank
        IFS= read -r -N "${bytes%$'\r'}" body
        case "$body" in
            *'"method":"exit"'*) exit 0 ;;
            *'"method":"initialized"'*)
                send_frame '{"jsonrpc":"2.0","method":"$/progress","params":{"token":"t","value":{"kind":"begin","title":"Index files"}}}'
                send_frame '{"jsonrpc":"2.0","method":"$/progress","params":{"token":"t","value":{"kind":"end"}}}'
                continue ;;
            *'"method":"textDocument/didOpen"'*)
                [[ $body == *'unit%20test.cpp'* ]]
                continue ;;
            *'"id":"config"'*)
                [[ $body == *'"result":[null,null]'* ]]
                continue ;;
        esac
        id=${body#*'"id":'}
        id=${id%%,*}
        result='[1]'
        case "$body" in
            *'"method":"initialize"'*)
                send_frame '{"jsonrpc":"2.0","id":"config","method":"workspace/configuration","params":{"items":[{},{}]}}'
                result='{"capabilities":{}}' ;;
            *'"method":"textDocument/hover"'*)
                [[ $body == *'"line":0,"character":9'* ]]
                result='{"contents":""}' ;;
            *'"method":"textDocument/definition"'*)
                send_frame '{"jsonrpc":"2.0","id":'"$id"',"error":{"code":-32601,"message":"unsupported"}}'
                continue ;;
            *'"method":"textDocument/completion"'*)
                [[ $body == *'"character":13'* ]]
                result='{"items":[]}' ;;
            *'"method":"shutdown"'*) result=null ;;
        esac
        send_frame '{"jsonrpc":"2.0","id":'"$id"',"result":'"$result"'}'
    done
    exit 2
fi

bench=$1
server=$2
work=$3
printf '/*😀*/   foo.bar();\n' > "$work/unit test.cpp"
args=(--workspace "$work" --file 'unit test.cpp' --at foo --complete-after foo. --timeout 0.02 --settle 0)
for i in 1 2; do
    "$bench" "${args[@]}" --name mock --runs 2 --json "$work/result" -- bash "$0" peer 'one argument' > "$work/table"
done
# A count is compared as a number: some `wc` pad it with spaces.
(($(wc -l < "$work/result") == 2))
grep -q '"diagnostics_ms":null' "$work/result"
grep -Eq '"indexed_ms":[0-9]' "$work/result"
for field in hover completion definition; do
    grep -Eq "\"$field\":\\{[^}]*\"n\":2,\"answered\":0" "$work/result"
done
grep -Eq '"references":\{[^}]*"n":2,"answered":2' "$work/result"
grep -q '^peak_resident_mib ' "$work/table"
for bad in 0 -1 nan; do
    if "$bench" "${args[@]}" --name bad --runs "$bad" -- false 2> "$work/error"; then exit 2; fi
    grep -Eq 'samples|invalid number' "$work/error"
done
if "$bench" "${args[@]}" --name broken --json "$work/failure" -- printf 'Content-Length: -1\r\n\r\n' 2> "$work/error"; then exit 2; fi
[[ ! -s $work/failure ]]
printf 'struct Box { int value; };\nint read(Box b) { return b.value; }\n' > "$work/main.cpp"
"$bench" --name cppl-lsp --workspace "$work" --file main.cpp --at Box --at value \
    --complete-after b. --runs 1 --timeout 1 --settle 0 --json "$work/live" -- "$server" > "$work/table"
grep -Eq '"hover":\{[^}]*"n":2' "$work/live"
grep -Eq '"workspace_symbol":\{[^}]*"n":1' "$work/live"
