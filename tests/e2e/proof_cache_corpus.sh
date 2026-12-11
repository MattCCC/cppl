#!/usr/bin/env bash
# The proof-search cache changes how long verification takes and nothing it
# decides (TRUST.md 32.4, TCB-CACHE-002).
#
# Every fixture of a group is compiled three times: without a cache, against a
# cache the group fills as it goes, and against that cache again once the
# fixture's own searches are in it. The three compiles must agree byte for byte
# on everything a compile produces: its exit status, its diagnostics, its trust
# report, its object file and its proof evidence, and outside the negative
# fixtures its JSON trust report and verification interface too. The warm compile must
# reuse every answer the cold one found, refuse and reject nothing, and search
# again exactly the goals no search could close.
#
# Usage: proof_cache_corpus.sh <cppl> <fixtures> <work> <root|subset|negative>
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
GROUP="$4"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/proof-cache-corpus.XXXXXX")
cache="$run/cache"

fail() {
    echo "$*" >&2
    exit 1
}

# Three groups, so that each runs within a test's time: the fixtures that
# mostly verify, whose JSON trust report and interface are compared too, and
# the negative fixtures, which mostly do not.
case "$GROUP" in
    root) fixtures=("$FIXTURES"/*.cpp "$FIXTURES"/v1_sweep/*.cpp "$FIXTURES"/cross_feature/*.cpp) ;;
    subset) fixtures=("$FIXTURES"/subset/*.cpp) ;;
    negative) fixtures=("$FIXTURES"/negative/*.cpp) ;;
    *) fail "unknown group '$GROUP'" ;;
esac

# Writes every output of one compile of $1 under the prefix $2.
compile() {
    local fixture="$1" out="$2" status=0
    shift 2
    local emitted=()
    if [ "$GROUP" != negative ]; then
        emitted=(--cppl-emit-trust-report="$out.json" --cppl-emit-interface="$out.interface")
    fi
    "$CPPL" -std=c++20 -c "$fixture" -o "$out.o" --cppl-trust-report --cppl-emit-evidence="$out.evidence" \
        ${emitted[@]+"${emitted[@]}"} "$@" > "$out.stdout" 2> "$out.stderr" || status=$?
    echo "$status" > "$out.status"
}

# The two compiles produced the same files with the same bytes.
same() {
    local kind
    for kind in status stdout stderr o evidence json interface; do
        if [ -e "$1.$kind" ] || [ -e "$2.$kind" ]; then
            [ -e "$1.$kind" ] && [ -e "$2.$kind" ] || fail "$3: only one compile wrote its .$kind"
            cmp -s "$1.$kind" "$2.$kind" || fail "$3: the .$kind differs: $(diff "$1.$kind" "$2.$kind" | head -n 20)"
        fi
    done
}

count() {
    sed -n "s/^$2 //p" "$1"
}

index=0
consulted=0
reused=0
for fixture in "${fixtures[@]}"; do
    index=$((index + 1))
    plain="$run/$index.plain"
    cold="$run/$index.cold"
    warm="$run/$index.warm"
    compile "$fixture" "$plain"
    compile "$fixture" "$cold" --cppl-proof-cache="$cache" --cppl-proof-cache-stats="$cold.stats"
    compile "$fixture" "$warm" --cppl-proof-cache="$cache" --cppl-proof-cache-stats="$warm.stats"
    same "$plain" "$cold" "$fixture against a cache being filled"
    same "$plain" "$warm" "$fixture against a filled cache"

    [ "$(count "$cold.stats" refused)" -eq 0 ] || fail "$fixture: a cache this compiler wrote was refused"
    [ "$(count "$cold.stats" rejected)" -eq 0 ] || fail "$fixture: a cache this compiler wrote was rejected"
    [ "$(count "$cold.stats" unrecorded)" -eq 0 ] || fail "$fixture: an answer could not be recorded"
    for field in refused rejected recorded unrecorded; do
        [ "$(count "$warm.stats" "$field")" -eq 0 ] ||
            fail "$fixture: the warm compile has $field $(count "$warm.stats" "$field"): $(cat "$warm.stats")"
    done
    # A goal the cold compile searched and found is reused; one no search
    # closed is searched again, and nothing else is.
    failed_searches=$(($(count "$cold.stats" absent) - $(count "$cold.stats" recorded)))
    [ "$(count "$warm.stats" absent)" -eq "$failed_searches" ] ||
        fail "$fixture: the warm compile searched again for other goals than the failed ones:" \
            "$(cat "$cold.stats" "$warm.stats")"
    [ "$(count "$warm.stats" reused)" -eq $(($(count "$cold.stats" reused) + $(count "$cold.stats" recorded))) ] ||
        fail "$fixture: the warm compile did not reuse every answer: $(cat "$cold.stats" "$warm.stats")"
    consulted=$((consulted + $(count "$warm.stats" consulted)))
    reused=$((reused + $(count "$warm.stats" reused)))
done

# The cache is exercised by this corpus, not by a handful of goals.
case "$GROUP" in
    root) [ "$reused" -ge 300 ] || fail "only $reused searches were answered from the cache" ;;
    subset) [ "$reused" -ge 50 ] || fail "only $reused searches were answered from the cache" ;;
    negative) [ "$consulted" -ge 1 ] || fail "no search consulted the cache" ;;
esac

# No partial entry outlives the compile that wrote it.
leftover=$(find "$cache" -name '*.partial-*' | head -n 1)
[ -z "$leftover" ] || fail "a partial entry was left behind: $leftover"

echo "$index fixtures compiled alike without the cache, filling it and from it;" \
    "$reused of $consulted searches answered from it"
