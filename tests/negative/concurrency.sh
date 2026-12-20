#!/usr/bin/env bash
# SPEC: CONCUR-003, COVERAGE-049, COVERAGE-050, COVERAGE-100
# TRUST.md TCB-CONCUR-005
#
# Concurrency in a verified body (SPEC.md 34, Annex Y.30 to Y.37). Verified
# code has no model of threads, atomics, locks or condition synchronization,
# so a verified body that uses one is refused by name at the use, reached or
# not, rather than by whichever part of the library's implementation the
# lowering would first fail on: no claim is made over storage another thread
# may change. Ordinary code around verified calls keeps its C++ behavior, and
# an unsafe block may still perform an atomic operation: tests/e2e/concurrency.sh.
set -euo pipefail

CPPL="$1"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/concurrency.XXXXXX")
unit="$run/concurrency.cpp"

fail() {
    echo "$1" >&2
    exit 1
}

cat > "$unit" <<'CPP'
#include <atomic>
#include <condition_variable>
#include <future>
#include <latch>
#include <mutex>
#include <shared_mutex>
#include <thread>

struct Counter {
    std::atomic<unsigned> count;
};
CPP

# refused <name> <use> <spelling> <what> <rule>: the verified function <name>
# follows on stdin. It is refused for its use of <spelling>, which is <what>
# of the model family <rule>, on the first of its lines that holds <use>.
expected=()
refused() {
    local name="$1" use="$2" spelling="$3" what="$4" rule="$5" first line column
    first=$(($(wc -l < "$unit") + 1))
    cat >> "$unit"
    line=$(awk -v from="$first" -v name=" $name(" 'NR >= from && index($0, name) { print NR; exit }' "$unit")
    column=$(awk -v at="$line" -v name=" $name(" 'NR == at { print index($0, name) + 1 }' "$unit")
    use=$(awk -v from="$first" -v use="$use" 'NR >= from && index($0, use) { print NR; exit }' "$unit")
    expected+=("concurrency.cpp:$line:$column: error [unsupported-semantics]: verified function '$name' has a body this implementation cannot state as a value: it uses '$spelling' at line $use, $what (SPEC.md $rule), and verified code has no model of concurrent execution: no claim is made over threads, atomics, locks or the storage they share (SPEC.md CONCUR-003)")
}

# SPEC: STDOBL-030, EDGECASE-046, EDGECASE-047, EDGECASE-060
# An atomic object, whatever the memory order: a relaxed load, an acquire load
# a handoff would rest on, a fence, an atomic reference to ordinary storage,
# and an atomic member of a record.
refused atomic_relaxed 'std::atomic<unsigned> a{x};' std::atomic 'an atomic object' STDOBL-030 <<'CPP'
verified unsigned atomic_relaxed(unsigned x)
    ensures (result == x)
{
    std::atomic<unsigned> a{x};
    return a.load(std::memory_order_relaxed);
}

CPP
refused atomic_handoff 'ready.load(' std::atomic 'an atomic object' STDOBL-030 <<'CPP'
verified unsigned atomic_handoff(const std::atomic<bool>& ready, const unsigned& data)
    ensures (true)
{
    if (ready.load(std::memory_order_acquire)) {
        return data;
    }
    return 0u;
}

CPP
refused atomic_fence 'std::atomic_thread_fence(' std::atomic_thread_fence 'an atomic operation' STDOBL-030 <<'CPP'
verified unsigned atomic_fence(unsigned x)
    ensures (result == x)
{
    std::atomic_thread_fence(std::memory_order_seq_cst);
    return x;
}

CPP
refused atomic_reference 'std::atomic_ref<unsigned>' std::atomic_ref 'an atomic reference' STDOBL-030 <<'CPP'
verified unsigned atomic_reference(unsigned& x)
    ensures (true)
{
    std::atomic_ref<unsigned> view(x);
    view.store(1u);
    return 0u;
}

CPP
refused atomic_member 'counter.count.load()' std::atomic 'an atomic object' STDOBL-030 <<'CPP'
verified unsigned atomic_member(const Counter& counter)
    ensures (true)
{
    return counter.count.load();
}

CPP

# SPEC: STDOBL-031, STDOBL-032, DEFINEDBEHAVIOR-022
# A mutex and the locks over it, exclusive and shared, so no verified body
# acquires, releases or destroys one, reached or not.
refused locked 'std::lock_guard<std::mutex>' std::lock_guard 'a lock' STDOBL-031 <<'CPP'
verified unsigned locked(std::mutex& m, unsigned x)
    ensures (result == x)
{
    std::lock_guard<std::mutex> lock(m);
    return x;
}

CPP
refused lock_unlock 'm.lock();' std::mutex 'a mutex' STDOBL-031 <<'CPP'
verified unsigned lock_unlock(std::mutex& m, unsigned x)
    ensures (result == x)
{
    m.lock();
    m.unlock();
    return x;
}

CPP
refused never_locked 'm.lock();' std::mutex 'a mutex' STDOBL-031 <<'CPP'
verified unsigned never_locked(std::mutex& m, unsigned x)
    ensures (result == x)
{
    if (x != x) {
        m.lock();
    }
    return x;
}

CPP
refused shared_reader 'std::shared_lock<std::shared_mutex>' std::shared_lock 'a shared lock' STDOBL-032 <<'CPP'
verified unsigned shared_reader(std::shared_mutex& m, const unsigned& x)
    ensures (true)
{
    std::shared_lock<std::shared_mutex> lock(m);
    return x;
}

CPP

# SPEC: STDOBL-033
# Condition synchronization: a condition variable and a latch.
refused notified 'c.notify_one();' std::condition_variable 'a condition variable' STDOBL-033 <<'CPP'
verified unsigned notified(std::condition_variable& c, unsigned x)
    ensures (result == x)
{
    c.notify_one();
    return x;
}

CPP
refused counted_down 'l.count_down();' std::latch 'a latch' COVERAGE-100 <<'CPP'
verified unsigned counted_down(std::latch& l, unsigned x)
    ensures (result == x)
{
    l.count_down();
    return x;
}

CPP

# SPEC: STDOBL-034, STDOBL-035
# Threads: one started and joined, the calling thread's own operations, and a
# joining thread asked to stop.
refused spawned 'std::thread worker' std::thread 'a thread' STDOBL-034 <<'CPP'
verified unsigned spawned(unsigned x)
    ensures (result == x)
{
    std::thread worker([] {});
    worker.join();
    return x;
}

CPP
refused yielded 'std::this_thread::yield();' std::this_thread::yield 'an operation of the calling thread' STDOBL-034 <<'CPP'
verified unsigned yielded(unsigned x)
    ensures (result == x)
{
    std::this_thread::yield();
    return x;
}

CPP
refused stoppable 'worker.request_stop();' std::jthread 'a joining thread' STDOBL-035 <<'CPP'
verified unsigned stoppable(std::jthread& worker, unsigned x)
    ensures (result == x)
{
    worker.request_stop();
    return x;
}

CPP

# SPEC: STDOBL-036, STDOBL-037
# Asynchronous results and their producers.
refused awaited 'return f.get();' std::future 'an asynchronous result' STDOBL-036 <<'CPP'
verified int awaited(std::future<int>& f)
    ensures (true)
{
    return f.get();
}

CPP
refused fulfilled 'p.set_value(x);' std::promise 'an asynchronous producer' STDOBL-037 <<'CPP'
verified unsigned fulfilled(std::promise<unsigned>& p, unsigned x)
    ensures (result == x)
{
    p.set_value(x);
    return x;
}

CPP

echo 'int main() { return 0; }' >> "$unit"
log="$run/concurrency.log"
status=0
(cd "$run" && "$CPPL" -std=c++20 -c concurrency.cpp -o concurrency.o) > "$log" 2>&1 || status=$?
# A refusal is an ordinary failure; a crash or a missing tool is not one.
[ "$status" -eq 1 ] || { cat "$log" >&2; fail "the unit ended with status $status, not a refusal"; }
[ ! -e "$run/concurrency.o" ] || fail "an object was written for the unit"
if grep -qE 'PROVEN|C\+\+L Trust Report' "$log"; then
    cat "$log" >&2
    fail "the unit was described as proven"
fi
for diagnostic in "${expected[@]}"; do
    grep -qxF -- "$diagnostic" "$log" || { cat "$log" >&2; fail "not refused for the stated reason: $diagnostic"; }
done
errors=$(grep -c 'error \[' "$log")
[ "$errors" -eq "${#expected[@]}" ] || { cat "$log" >&2; fail "$errors errors for ${#expected[@]} refused cases"; }

# SPEC: CONCUR-002, MEM-006. Check calls, implicit destruction and escape.
cat > "$run/confinement.cpp" <<'CPP'
unsigned again();
struct Guard { ~Guard(); };
verified unsigned initializer() {
    thread_local unsigned value = 0u;
    unsigned pair[2] = {value, again()};
    return pair[0];
}
verified unsigned cleanup() {
    thread_local unsigned value = 0u;
    Guard guards[2];
    return value;
}
verified unsigned exposed() {
    thread_local unsigned value = 0u;
    unsigned pair[2] = {value, 1u};
    unsigned& alias = value;
    return alias;
}
CPP
if "$CPPL" -std=c++20 -c "$run/confinement.cpp" -o "$run/confinement.o" > "$run/errors" 2>&1 ||
    [ -e "$run/confinement.o" ]; then
    fail "unconfined thread storage was accepted"
fi
for reason in "initializer.*makes a call" "cleanup.*declares a local array" "exposed.*could reach another thread"; do
    grep -Eq "$reason" "$run/errors" || { cat "$run/errors" >&2; fail "$reason"; }
done

echo "${#expected[@]} verified bodies using a thread, an atomic, a lock or a condition were refused by name"
