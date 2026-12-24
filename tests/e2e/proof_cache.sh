#!/usr/bin/env bash
# The proof-search cache (`--cppl-proof-cache=<dir>`, TRUST.md 32.4): what it
# reuses, what invalidates it, and that nothing in it is believed.
#
# A cold compile records an answer for every goal its search closes, and a warm
# one reuses each after the kernel accepts it again. An edit to a callee's
# contract invalidates the entries of its caller's searches that state it, and
# an edit to a function neither calls invalidates none of theirs. A corrupt,
# truncated, foreign, oversized or misplaced entry is refused and searched for
# again, a well-formed entry whose proof the kernel refuses is rejected and
# searched for again, and an unusable directory is no cache: in every case the
# compile writes what it writes without the cache. Compiles sharing one cache
# at once agree with one alone. Every entry is evidence cppl-recheck accepts.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$4"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/proof-cache.XXXXXX")

fail() {
    echo "$*" >&2
    exit 1
}

cat > "$run/v1.cpp" << 'EOF'
verified int callee(int x)
    expects (x >= 0 && x < 100)
    ensures (result > x)
{
    return x + 1;
}
verified int caller(int y)
    expects (y >= 0 && y < 50)
    ensures (result > y)
{
    return callee(y);
}
verified int unrelated(int z)
    expects (z >= 0 && z < 10)
    ensures (result >= z)
{
    return z + 2;
}
EOF
# An edit to a function neither of the others calls.
sed 's/return z + 2;/return z + 3;/' "$run/v1.cpp" > "$run/unrelated.cpp"
# An edit to the callee's contract, which the caller reasons from.
sed 's/ensures (result > x)/ensures (result >= x + 1)/' "$run/v1.cpp" > "$run/contract.cpp"
# The callee alone, and the callee with its caller, as each version has them.
head -n 6 "$run/v1.cpp" > "$run/callee.cpp"
head -n 12 "$run/v1.cpp" > "$run/pair.cpp"
head -n 6 "$run/contract.cpp" > "$run/callee_contract.cpp"
head -n 12 "$run/contract.cpp" > "$run/pair_contract.cpp"

# Compiles $1 with outputs under the prefix $2 and any further arguments.
compile() {
    local source="$1" out="$2" status=0
    shift 2
    "$CPPL" -std=c++20 -c "$source" -o "$out.o" --cppl-trust-report --cppl-emit-evidence="$out.evidence" "$@" \
        > "$out.stdout" 2> "$out.stderr" || status=$?
    echo "$status" > "$out.status"
}

same() {
    local kind
    for kind in status stdout stderr o evidence; do
        if [ -e "$1.$kind" ] || [ -e "$2.$kind" ]; then
            [ -e "$1.$kind" ] && [ -e "$2.$kind" ] || fail "$3: only one compile wrote its .$kind"
            cmp -s "$1.$kind" "$2.$kind" || fail "$3: the .$kind differs: $(diff "$1.$kind" "$2.$kind" | head -n 20)"
        fi
    done
}

count() {
    sed -n "s/^$2 //p" "$1"
}

# The stats of $1 have each named field at the given value: `field=value ...`.
expect() {
    local stats="$1" pair
    shift
    for pair in "$@"; do
        [ "$(count "$stats" "${pair%%=*}")" -eq "${pair#*=}" ] ||
            fail "expected ${pair%%=*} ${pair#*=} in $stats: $(cat "$stats")"
    done
}

entries() {
    find "$1" -maxdepth 1 -name '*.evidence' -type f | sed 's|.*/||' | LC_ALL=C sort
}

with_cache() {
    local source="$1" out="$2" cache="$3"
    compile "$source" "$out" --cppl-proof-cache="$cache" --cppl-proof-cache-stats="$out.stats"
}

# ---- options ---------------------------------------------------------------

refused_option() {
    local expected="$1" status=0
    shift
    "$CPPL" -std=c++20 -fsyntax-only "$run/v1.cpp" "$@" > "$run/option.out" 2>&1 || status=$?
    [ "$status" -eq 1 ] || fail "'$*' exited $status, not 1"
    grep -q "$expected" "$run/option.out" || fail "'$*' did not say '$expected': $(cat "$run/option.out")"
}
refused_option "'--cppl-proof-cache=' names no directory" --cppl-proof-cache=
refused_option "'--cppl-proof-cache' is given more than once" --cppl-proof-cache="$run/a" --cppl-proof-cache="$run/b"
refused_option "'--cppl-proof-cache-stats=' names no file" --cppl-proof-cache="$run/a" --cppl-proof-cache-stats=
refused_option "no '--cppl-proof-cache' names one" --cppl-proof-cache-stats="$run/stats"
for invalid in '' 0 -1 +1 4M 67108865 18446744073709551616; do
    refused_option 'needs a byte count' --cppl-proof-cache-memory="$invalid"
done
for invalid in '' 0 -1 +1 4M 18446744073709551616; do
    refused_option 'needs a positive byte count' --cppl-proof-cache="$run/a" --cppl-proof-cache-limit="$invalid"
done
refused_option 'needs a directory' --cppl-proof-cache-limit=1024
refused_option 'needs a directory' --cppl-proof-cache-memory=512 --cppl-proof-cache-limit=1024
refused_option 'given more than once' --cppl-proof-cache="$run/a" --cppl-proof-cache-limit=512 --cppl-proof-cache-limit=512
refused_option 'select different stores' --cppl-proof-cache-memory=512 --cppl-proof-cache="$run/a"
refused_option 'select different stores' --cppl-proof-cache="$run/a" --cppl-proof-cache-memory=512
refused_option 'given more than once' --cppl-proof-cache-memory=512 --cppl-proof-cache-memory=512

# ---- miss, then hit ----------------------------------------------------------

compile "$run/v1.cpp" "$run/plain"
[ "$(cat "$run/plain.status")" -eq 0 ] || fail "the sample does not verify: $(cat "$run/plain.stderr")"
with_cache "$run/v1.cpp" "$run/cold" "$run/cache"
same "$run/plain" "$run/cold" "a compile filling the cache"
expect "$run/cold.stats" consulted=6 reused=0 absent=6 refused=0 rejected=0 unkeyed=0 recorded=6 unrecorded=0
[ "$(entries "$run/cache" | wc -l)" -eq 6 ] || fail "the cache does not hold one entry per search: $(entries "$run/cache")"
with_cache "$run/v1.cpp" "$run/warm" "$run/cache"
same "$run/plain" "$run/warm" "a compile from the cache"
expect "$run/warm.stats" consulted=6 reused=6 absent=0 refused=0 rejected=0 recorded=0 unrecorded=0

# Each entry is proof evidence the kernel alone accepts again.
for entry in $(entries "$run/cache"); do
    "$RECHECK" "$run/cache/$entry" > "$run/recheck.out" 2>&1 || fail "entry $entry does not recheck: $(cat "$run/recheck.out")"
    grep -Eq '^cppl-recheck: (1 proven assumption-free, 0|0 proven assumption-free, 1) proven relative to trusted premises, 0 trusted, 0 rejected of 1 obligations' "$run/recheck.out" ||
        fail "entry $entry rechecked as $(tail -n 1 "$run/recheck.out")"
done

# Deterministic: the same compile fills another cache with the same bytes.
with_cache "$run/v1.cpp" "$run/again" "$run/cache-again"
diff -r "$run/cache" "$run/cache-again" > /dev/null || fail "two caches filled by one compile differ"

# ---- bounded directory, including pre-existing entries ---------------------

bytes=$(($(cat "$run/cache"/*.evidence | wc -c)))
limited() {
    local name="$1" dir="$2" limit="$3"
    compile "$run/v1.cpp" "$run/$name" --cppl-proof-cache-limit="$limit" --cppl-proof-cache="$dir" \
        --cppl-proof-cache-stats="$run/$name.stats"
    same "$run/plain" "$run/$name" "a directory budget ($name)"
}
limited short "$run/limited" "$((bytes - 1))"
expect "$run/short.stats" recorded=5 unrecorded=1
limited still-short "$run/limited" "$((bytes - 1))"
expect "$run/still-short.stats" reused=5 recorded=0 unrecorded=1
limited filled "$run/limited" "$bytes"
expect "$run/filled.stats" reused=5 recorded=1 unrecorded=0
limited reduced "$run/limited" 1
expect "$run/reduced.stats" reused=6 recorded=0
diff -r "$run/cache" "$run/limited" || fail "a smaller budget modified existing entries"
# Corrupt the contents of one file while keeping its exact size.
entry=$(entries "$run/limited" | sed -n '1p')
LC_ALL=C tr 'a-z' 'A-Z' < "$run/cache/$entry" > "$run/limited/$entry"
limited repaired "$run/limited" "$bytes"
expect "$run/repaired.stats" reused=5 refused=1 recorded=1 unrecorded=0
diff -r "$run/cache" "$run/limited" || fail "an equal-size replacement was not published"
# Another writer owns the limit. Reads continue, no marker is stolen.
mkdir -p "$run/busy/.cppl-proof-cache-writing"
cp "$run/cache/$entry" "$run/busy/"
limited busy "$run/busy" "$bytes"
expect "$run/busy.stats" reused=1 unrecorded=5 recorded=0
[[ -d "$run/busy/.cppl-proof-cache-writing" ]] || fail "the other writer lost its marker"
mkdir "$run/over"
cp "$run/cache/$entry" "$run/over/"
cat "$run/cache"/*.evidence > "$run/over/existing.evidence"
limited overfull "$run/over" "$bytes"
expect "$run/overfull.stats" reused=1 recorded=0 unrecorded=5
[[ -s "$run/over/existing.evidence" ]] || fail "an oversized directory was pruned"
[[ ! -e "$run/over/.cppl-proof-cache-writing" ]] || fail "an overfull directory stayed locked"
mkdir "$run/no-follow"
ln -s "$run/over/existing.evidence" "$run/no-follow/link.evidence"
mkfifo "$run/no-follow/pipe.evidence"
limited special "$run/no-follow" "$bytes"
expect "$run/special.stats" reused=0 recorded=6 unrecorded=0
[[ -L "$run/no-follow/link.evidence" && -p "$run/no-follow/pipe.evidence" ]] || fail "a non-entry was changed"
limited oversized "$run/busy-small" 1
expect "$run/oversized.stats" recorded=0 unrecorded=6
[[ ! -e "$run/busy-small/.cppl-proof-cache-writing" ]] || fail "the writer left a marker"

# ---- bounded memory, shared by units of one command only -------------------

cp "$run/v1.cpp" "$run/again.cpp"
memory_pair() {
    local budget="$1" second="$2" name="$3"
    "$CPPL" -std=c++20 -fsyntax-only "$run/v1.cpp" "$run/$second.cpp" --cppl-proof-cache-memory="$budget" \
        --cppl-proof-cache-stats="$run/$name.stats" > "$run/$name.report" 2>&1 ||
        fail "memory cache ($name): $(cat "$run/$name.report")"
}
memory_pair "$bytes" again exact
expect "$run/exact.stats" consulted=12 absent=6 reused=6 recorded=6 unrecorded=0
# The sixth insertion displaces the first. Repeating the same sequence
# misses at every position under FIFO, although every entry fits alone.
memory_pair "$((bytes - 1))" again evict
expect "$run/evict.stats" consulted=12 absent=12 reused=0 recorded=12 unrecorded=0
memory_pair 1 again tiny
expect "$run/tiny.stats" consulted=12 absent=12 reused=0 recorded=0 unrecorded=12
compile "$run/v1.cpp" "$run/memory" --cppl-proof-cache-memory=67108864 --cppl-proof-cache-stats="$run/memory.stats"
expect "$run/memory.stats" consulted=6 reused=0 recorded=6
same "$run/plain" "$run/memory" "a new command with a memory cache"
# Equivalent bodies in the same unit can ask the same question. A hit
# must leave the published evidence, trust report and object identical.
cat "$run/v1.cpp" > "$run/repeated.cpp"
sed 's/callee(/again(/' "$run/callee.cpp" >> "$run/repeated.cpp"
compile "$run/repeated.cpp" "$run/repeated-plain"
compile "$run/repeated.cpp" "$run/repeated-memory" --cppl-proof-cache-memory=1048576 \
    --cppl-proof-cache-stats="$run/repeated.stats"
[[ $(cat "$run/repeated-memory.status") == 0 ]] || fail "repeated contracts did not verify"
[[ $(count "$run/repeated.stats" reused) -ge 1 ]] || fail "equivalent bodies did not reuse a search"
same "$run/repeated-plain" "$run/repeated-memory" "a memory hit within one translation unit"

# ---- semantic invalidation -------------------------------------------------

# Fills a cache of its own with each program, for the keys its searches ask.
for program in callee pair callee_contract pair_contract unrelated contract; do
    with_cache "$run/$program.cpp" "$run/keys-$program" "$run/keys-$program"
    [ "$(cat "$run/keys-$program.status")" -eq 0 ] || fail "$program does not verify"
    [ "$(count "$run/keys-$program.stats" consulted)" -eq "$(entries "$run/keys-$program" | wc -l)" ] ||
        fail "$program asks one question more than once, so its entries cannot be counted by its searches"
done
caller_before=$(LC_ALL=C comm -23 <(entries "$run/keys-pair") <(entries "$run/keys-callee"))
caller_after=$(LC_ALL=C comm -23 <(entries "$run/keys-pair_contract") <(entries "$run/keys-callee_contract"))
[ -n "$caller_before" ] || fail "the caller asks no search of its own"
# An edit to the callee's contract leaves some of the caller's entries unused:
# those of the searches that state the contract.
stale=$(LC_ALL=C comm -23 <(echo "$caller_before") <(echo "$caller_after"))
[ -n "$stale" ] || fail "an edit to the callee's contract left every entry of its caller in use"

# Against the cache the first version filled, each edited program reuses
# exactly the entries of the questions it still asks and searches for the rest.
for edited in unrelated contract; do
    cp -R "$run/cache" "$run/cache-$edited"
    with_cache "$run/$edited.cpp" "$run/edited-$edited" "$run/cache-$edited"
    compile "$run/$edited.cpp" "$run/plain-$edited"
    same "$run/plain-$edited" "$run/edited-$edited" "the $edited edit against an earlier cache"
    new=$(($(LC_ALL=C comm -23 <(entries "$run/keys-$edited") <(entries "$run/cache") | wc -l)))
    kept=$(($(LC_ALL=C comm -12 <(entries "$run/keys-$edited") <(entries "$run/cache") | wc -l)))
    expect "$run/edited-$edited.stats" absent="$new" reused="$kept" recorded="$new" refused=0 rejected=0
    memory_pair 1048576 "$edited" "memory-$edited"
    expect "$run/memory-$edited.stats" absent="$((6 + new))" reused="$kept" recorded="$((6 + new))" refused=0 rejected=0
done
# An unrelated edit leaves every entry of the callee and its caller in use.
LC_ALL=C comm -23 <(entries "$run/keys-pair") <(entries "$run/keys-unrelated") | { grep -q . && cat > /dev/null; } &&
    fail "an edit to a function neither calls changed a question the callee or its caller asks"
[ "$(count "$run/edited-unrelated.stats" reused)" -ge "$(entries "$run/keys-pair" | wc -l)" ] ||
    fail "an unrelated edit did not reuse every entry of the callee and its caller"

# TEMPLATE-003. Both translation units use the same template and contract.
# The machine addition in the second specialization can cross the bound.
cat > "$run/small.cpp" <<'EOF'
template <unsigned Extra>
verified unsigned raised(unsigned x)
    expects (x < 10u)
    ensures (result < 12u)
{
    return x + Extra;
}
unsigned use(unsigned x) { return raised<2u>(x); }
EOF
sed 's/raised<2u>/raised<3u>/' "$run/small.cpp" > "$run/large.cpp"
with_cache "$run/small.cpp" "$run/small" "$run/specializations"
[ "$(cat "$run/small.status")" -eq 0 ] || fail "the bounded specialization did not verify"
[ "$(count "$run/small.stats" recorded)" -gt 0 ] || fail "the bounded specialization recorded no evidence"
compile "$run/large.cpp" "$run/large-plain"
with_cache "$run/large.cpp" "$run/large" "$run/specializations"
same "$run/large-plain" "$run/large" "a changed template argument"
[ "$(cat "$run/large.status")" -eq 1 ] && [ ! -e "$run/large.o" ] || fail "a false specialization verified"
grep -Eq "raised.*does not satisfy its contract" "$run/large.stderr" ||
    fail "the changed specialization was not refused at its contract"
[ "$(count "$run/large.stats" absent)" -gt 0 ] || fail "the changed specialization did not miss the cache"

# ---- refused entries -------------------------------------------------------

# Damages every entry of a copy of the filled cache with $2, compiles from it,
# and expects every entry refused, searched for again and rewritten whole.
damaged() {
    local name="$1" damage="$2" entry
    local cache="$run/damaged-$name"
    cp -R "$run/cache" "$cache"
    for entry in $(entries "$run/cache"); do
        "$damage" "$cache/$entry"
    done
    with_cache "$run/v1.cpp" "$run/damaged-$name" "$cache"
    same "$run/plain" "$run/damaged-$name" "a compile from a cache whose entries are $name"
    expect "$run/damaged-$name.stats" consulted=6 reused=0 refused=6 rejected=0 recorded=6
    with_cache "$run/v1.cpp" "$run/repaired-$name" "$cache"
    expect "$run/repaired-$name.stats" reused=6 refused=0
}
truncated() { head -c "$(($(wc -c < "$1") / 2))" "$1" > "$1.cut" && mv "$1.cut" "$1"; }
emptied() { : > "$1"; }
garbage() { printf 'not an entry\n' > "$1"; }
extended() { printf ' ' >> "$1"; }
foreign() { sed 's/:cppl-kernel-/:cppl-kerneX-/' "$1" > "$1.foreign" && mv "$1.foreign" "$1"; }
oversized() { : > "$1" && dd if=/dev/zero of="$1" bs=1 count=0 seek=67108865 2> /dev/null; }
fifo() { mv "$1" "$1.moved" && mkfifo "$1"; }
linked() { mv "$1" "$1.target" && ln -s "$(basename "$1").target" "$1"; }
damaged truncated truncated
damaged empty emptied
damaged garbage garbage
damaged extended extended
damaged foreign foreign
damaged oversized oversized
damaged fifo fifo
damaged linked linked

# Entries exchanged between keys: each is a well-formed entry, of another goal.
cp -R "$run/cache" "$run/damaged-exchanged"
names=()
while IFS= read -r name; do
    names+=("$name")
done < <(entries "$run/cache")
for index in "${!names[@]}"; do
    cp "$run/cache/${names[$index]}" "$run/damaged-exchanged/${names[$(((index + 1) % ${#names[@]}))]}"
done
with_cache "$run/v1.cpp" "$run/damaged-exchanged" "$run/damaged-exchanged"
same "$run/plain" "$run/damaged-exchanged" "a compile from a cache whose entries were exchanged"
expect "$run/damaged-exchanged.stats" reused=0 refused=6 rejected=0 recorded=6

# A directory where an entry belongs cannot be read or replaced.
cp -R "$run/cache" "$run/damaged-directory"
for entry in $(entries "$run/cache"); do
    rm "$run/damaged-directory/$entry"
    mkdir "$run/damaged-directory/$entry"
done
with_cache "$run/v1.cpp" "$run/damaged-directory" "$run/damaged-directory"
same "$run/plain" "$run/damaged-directory" "a compile from a cache whose entries are directories"
expect "$run/damaged-directory.stats" reused=0 refused=6 recorded=0 unrecorded=6

# ---- rejected entries ------------------------------------------------------

# Each entry still names its own goal over its own definitions, but its proof
# is one the kernel refuses for that goal.
cp -R "$run/cache" "$run/rejected"
for entry in $(entries "$run/cache"); do
    sed -E 's/\(premises\) \(proof .*$/(premises) (proof (refl)))))/' "$run/cache/$entry" > "$run/rejected/$entry"
    ! cmp -s "$run/cache/$entry" "$run/rejected/$entry" || fail "the proof of $entry was not replaced"
done
with_cache "$run/v1.cpp" "$run/rejected" "$run/rejected"
same "$run/plain" "$run/rejected" "a compile from a cache whose proofs the kernel refuses"
expect "$run/rejected.stats" consulted=6 reused=0 refused=0 rejected=6 recorded=6
with_cache "$run/v1.cpp" "$run/rejected-again" "$run/rejected"
expect "$run/rejected-again.stats" reused=6 rejected=0

# ---- an unusable directory -------------------------------------------------

printf 'a file, not a directory\n' > "$run/not-a-directory"
with_cache "$run/v1.cpp" "$run/unusable" "$run/not-a-directory"
same "$run/plain" "$run/unusable" "a compile whose cache is a file"
expect "$run/unusable.stats" consulted=6 reused=0 absent=6 recorded=0 unrecorded=6

# ---- a unit that does not verify -------------------------------------------

sed 's/ensures (result > y)/ensures (result > y + 1)/' "$run/v1.cpp" > "$run/false.cpp"
compile "$run/false.cpp" "$run/false-plain"
[ "$(cat "$run/false-plain.status")" -ne 0 ] || fail "a false contract verified"
with_cache "$run/false.cpp" "$run/false-cold" "$run/cache"
with_cache "$run/false.cpp" "$run/false-warm" "$run/cache"
same "$run/false-plain" "$run/false-cold" "a refused unit filling the cache"
same "$run/false-plain" "$run/false-warm" "a refused unit from the cache"
[ "$(count "$run/false-warm.stats" absent)" -ge 1 ] || fail "a goal no search closes was answered from the cache"
status=0
"$CPPL" -std=c++20 -fsyntax-only "$run/v1.cpp" "$run/false.cpp" --cppl-proof-cache-memory=1048576 \
    > "$run/memory-false.report" 2>&1 || status=$?
[[ $status == 1 ]] && grep -q 'false.cpp.*error' "$run/memory-false.report" ||
    fail "a changed false contract did not fail verification after a memory hit: $(cat "$run/memory-false.report")"

# ---- compiles sharing a cache at once --------------------------------------

# A pair of commands publishing different answers cannot each spend
# the full budget. Either one may win, and both must still verify.
pids=()
for unit in v1 contract; do
    "$CPPL" -std=c++20 -fsyntax-only "$run/$unit.cpp" --cppl-proof-cache="$run/race" \
        --cppl-proof-cache-limit="$bytes" > "$run/race-$unit.out" 2>&1 &
    pids+=("$!")
done
for pid in "${pids[@]}"; do
    wait "$pid"
done
published=$(cat "$run/race"/*.evidence | wc -c)
[[ $published -gt 0 && $published -le $bytes ]] || fail "limited writers published $published bytes with budget $bytes"
[[ ! -e "$run/race/.cppl-proof-cache-writing" ]] || fail "concurrent writers left a marker"

containers="$FIXTURES/containers.cpp"
compile "$containers" "$run/containers-plain"
pids=()
for index in 1 2 3; do
    with_cache "$containers" "$run/shared-$index" "$run/shared" &
    pids+=("$!")
    with_cache "$run/v1.cpp" "$run/shared-v1-$index" "$run/shared" &
    pids+=("$!")
done
for pid in "${pids[@]}"; do
    wait "$pid"
done
for index in 1 2 3; do
    same "$run/containers-plain" "$run/shared-$index" "compile $index of three sharing a cache"
    same "$run/plain" "$run/shared-v1-$index" "compile $index of three sharing a cache with another unit"
    expect "$run/shared-$index.stats" refused=0 rejected=0 unrecorded=0
done
with_cache "$containers" "$run/shared-after" "$run/shared"
expect "$run/shared-after.stats" absent=0 refused=0 rejected=0 recorded=0
[ "$(count "$run/shared-after.stats" reused)" -eq "$(count "$run/shared-after.stats" consulted)" ] ||
    fail "the compiles sharing a cache left it without an answer they found"
leftover=$(find "$run/shared" -name '*.partial-*' | head -n 1)
[ -z "$leftover" ] || fail "a partial entry was left behind: $leftover"

echo "the proof cache reused, invalidated, refused and rejected as it must, and changed no output"
