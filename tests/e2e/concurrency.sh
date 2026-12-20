#!/usr/bin/env bash
# SPEC: CONCUR-001
# TRUST.md TCB-CONCUR-005
#
# Ordinary concurrency keeps its C++ behavior (SPEC.md 34). A program whose
# threads share a mutex, a condition variable and an atomic counter calls
# verified functions from every thread. The verified bodies never name a
# synchronization primitive, which a verified body may not do
# (tests/negative/concurrency.sh); the atomic increment is in an unsafe block,
# which marks it as runtime execution and makes no proof fact of it. The
# program compiled by cppl prints what its hand erasure compiled by Clang
# alone prints, in every supported standard that has the primitives.
set -euo pipefail

CPPL="$1"
WORK="$3"
CLANG="$4"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/concurrency.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

prelude() {
    cat <<'CPP'
#include <atomic>
#include <condition_variable>
#include <cstdio>
#include <mutex>
#include <thread>
#include <vector>

std::atomic<unsigned> bumps{0u};
CPP
}

threads() {
    cat <<'CPP'
int main() {
    std::mutex guard;
    unsigned total = 0u;
    std::vector<std::thread> workers;
    for (unsigned id = 0u; id < 4u; ++id) {
        workers.emplace_back([&guard, &total, id] {
            for (unsigned i = 0u; i < 500u; ++i) {
                const unsigned next = bump(confined(id));
                std::lock_guard<std::mutex> lock(guard);
                total += twice(next);
            }
        });
    }
    for (std::thread& worker : workers) {
        worker.join();
    }

    std::condition_variable ready;
    bool handed = false;
    unsigned value = 0u;
    std::thread producer([&] {
        std::lock_guard<std::mutex> lock(guard);
        value = twice(21u);
        handed = true;
        ready.notify_one();
    });
    {
        std::unique_lock<std::mutex> lock(guard);
        ready.wait(lock, [&] { return handed; });
    }
    producer.join();
    std::printf("%u %u %u\n", bumps.load(), total, value);
    return 0;
}
CPP
}

{
    prelude
    cat <<'CPP'
// SPEC: CONCUR-002, CONSTRUCT-107
verified unsigned confined(unsigned x)
    ensures (result == x)
{
    thread_local unsigned last = 0u;
    unsigned pair[2] = {last, x};
    last = pair[1];
    return last;
}

verified unsigned bump(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    unsafe {
        bumps.fetch_add(1u, std::memory_order_relaxed);
    }
    return x + 1u;
}

verified unsigned twice(unsigned x)
    expects (x < 1000u)
    ensures (result == 2u * x)
{
    return 2u * x;
}

CPP
    threads
} > "$run/threads.cpp"

{
    prelude
    cat <<'CPP'
unsigned confined(unsigned x) {
    thread_local unsigned last = 0u;
    unsigned pair[2] = {last, x};
    last = pair[1];
    return last;
}

unsigned bump(unsigned x) {
    {
        bumps.fetch_add(1u, std::memory_order_relaxed);
    }
    return x + 1u;
}

unsigned twice(unsigned x) {
    return 2u * x;
}

CPP
    threads
} > "$run/threads.reference.cpp"

for standard in c++20 c++23 c++26; do
    report="$run/threads-$standard.report"
    "$CPPL" "-std=$standard" -pthread "$run/threads.cpp" -o "$run/threads-$standard" --cppl-trust-report > "$report"
    "$CLANG" "-std=$standard" -pthread "$run/threads.reference.cpp" -o "$run/reference-$standard"

    # All contracts are proven, and the one whose path passes through the
    # unsafe block says it relies on it.
    grep -Eq "^Function contracts proven: +3$" "$report" || { cat "$report" >&2; fail "$standard: contracts missing"; }
    grep -Eq "^  relying on unsafe code: +1$" "$report" || { cat "$report" >&2; fail "$standard: unsafe not stated"; }
    grep -Eq "^Unresolved obligations: +0$" "$report" || { cat "$report" >&2; fail "$standard: obligations left"; }

    output=$("$run/threads-$standard")
    reference=$("$run/reference-$standard")
    [ "$output" = "2000 10000 42" ] || fail "$standard: expected '2000 10000 42', got '$output'"
    [ "$output" = "$reference" ] || fail "$standard: cppl printed '$output', Clang '$reference'"
done

echo "threads, a mutex, a condition variable and an atomic keep their C++ behavior around verified calls"
