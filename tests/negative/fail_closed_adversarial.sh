#!/usr/bin/env bash
# SPEC: FAILCLOSED-004, CONCUR-003, STDMODEL-001
#
# The families a verified body may not use, reached by another name (SPEC.md
# 34, Annex Y, Z.22 to Z.34). Each is refused by name where the body uses it;
# each program here hides the use behind a typedef, an alias template, a
# member, `auto`, a base class, an inline namespace, a using-declaration,
# argument-dependent lookup, a lambda or a function template, and each is still
# refused by name, writes no program and is never described as proven:
# concurrency, the standard library families with no model, reference
# results, calls that may throw from a function declared not to, pointer casts
# and byte copies, and side effects in specifications and ghost initializers.
# The direct uses are `negative/concurrency.sh`, `negative/unmodeled_library.sh`,
# `negative/reference_results.sh`, `negative/noexcept_bodies.sh`,
# `negative/casts.sh` and `negative/specification_admissibility.sh`.
set -euo pipefail

CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/fail-closed-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

# refuse <name> <diagnostic>...: the program on standard input, refused in
# C++17 and C++20 with every diagnostic.
refuse() {
    local name="$1"
    shift
    {
        cat
        printf '\nint main() {\n    return 0;\n}\n'
    } > "$run/$name.cpp"
    local standard status diagnostic log
    for standard in c++17 c++20; do
        log="$run/$name.$standard.log"
        status=0
        "$CPPL" "-std=$standard" --cppl-trust-report "$run/$name.cpp" -o "$run/$name.$standard" > "$log" 2>&1 ||
            status=$?
        [ "$status" -ne 0 ] || fail "$name was accepted in $standard" "$log"
        [ ! -e "$run/$name.$standard" ] || fail "a program was produced for $name in $standard"
        if grep -qE "PROVEN|C\+\+L Trust Report" "$log"; then
            fail "$name was described as proven in $standard" "$log"
        fi
        for diagnostic in "$@"; do
            grep -qF -- "$diagnostic" "$log" || fail "$name was not refused in $standard with: $diagnostic" "$log"
        done
    done
}

# uses <function> <entity>: the start of a refusal by name, up to the line.
uses() {
    echo "verified function '$1' has a body this implementation cannot state as a value: it uses '$2' at line"
}
concurrent=", and verified code has no model of concurrent execution: no claim is made over threads, atomics, locks or the storage they share (SPEC.md CONCUR-003)"
reference() {
    echo "'$1' returns the reference '$2', which is not modeled: a reference result is an alias of storage that must outlive the call (SPEC.md CONTRACTCOMP-012, EDGECASE-005)"
}

# SPEC: CONCUR-003, STDOBL-030, STDOBL-031
refuse concurrency "$(uses typedef_atomic std::atomic)" "$(uses alias_atomic std::atomic)" \
    "$(uses member_atomic std::atomic)" "$(uses auto_atomic std::atomic)" "$(uses fetch_atomic std::atomic_fetch_add)" \
    "$(uses load_it std::atomic)" "$(uses derived_mutex std::mutex)" "$(uses Guarded::get std::lock_guard)" \
    "$(uses namespaced_mutex std::mutex)" ", an atomic object (SPEC.md STDOBL-030)$concurrent" \
    ", an atomic operation (SPEC.md STDOBL-030)$concurrent" ", a mutex (SPEC.md STDOBL-031)$concurrent" \
    ", a lock (SPEC.md STDOBL-031)$concurrent" <<'CPP'
#include <atomic>
#include <mutex>

using Counter = std::atomic<unsigned>;

template <class T>
using Shared = std::atomic<T>;

struct Cell {
    std::atomic<unsigned> a;
};

verified unsigned typedef_atomic(unsigned x)
    ensures (result == x)
{
    Counter c{x};
    return c.load();
}

verified unsigned alias_atomic(unsigned x)
    ensures (result == x)
{
    Shared<unsigned> c{x};
    return c.load();
}

verified unsigned member_atomic(Cell& cell)
    ensures (result == result)
{
    return cell.a.load();
}

verified unsigned auto_atomic(Cell& cell)
    ensures (result == result)
{
    auto& r = cell.a;
    return r.load();
}

verified unsigned fetch_atomic(std::atomic<unsigned>& a)
    ensures (result == result)
{
    return std::atomic_fetch_add(&a, 1u);
}

template <class T>
verified unsigned load_it(T& t)
    ensures (result == result)
{
    return t.load();
}

verified unsigned loaded(std::atomic<unsigned>& a)
    ensures (result == result)
{
    return load_it(a);
}

struct Lock : std::mutex {};

verified unsigned derived_mutex(Lock& m, unsigned v)
    ensures (result == v)
{
    m.lock();
    m.unlock();
    return v;
}

struct Guarded {
    std::mutex m;
    unsigned v;

    verified unsigned get()
        ensures (result == v)
    {
        std::lock_guard<std::mutex> guard(m);
        return v;
    }
};

namespace mine {
inline namespace v1 {
using std::mutex;
}
} // namespace mine

verified unsigned namespaced_mutex(mine::mutex& m, unsigned v)
    ensures (result == v)
{
    m.lock();
    m.unlock();
    return v;
}
CPP

# SPEC: STDMODEL-001, STDOBL-043, STDOBL-024, STDOBL-025, STDOBL-027, STDOBL-039
refuse library "$(uses adl_sort std::sort)" "$(uses using_sort std::sort)" "$(uses lambda_sort std::sort)" \
    "$(uses first_sorted std::sort)" "$(uses largest std::max_element)" "$(uses auto_unique std::unique_ptr)" \
    "$(uses typedef_shared std::shared_ptr)" "$(uses typedef_function std::function)" \
    "$(uses aliased_chrono std::chrono::duration)" \
    ", a standard algorithm (SPEC.md STDOBL-043), which this implementation does not model" \
    ", a unique owning pointer (SPEC.md STDOBL-024), which this implementation does not model" \
    ", a shared owning pointer (SPEC.md STDOBL-025), which this implementation does not model" \
    ", a type-erased callable (SPEC.md STDOBL-027), which this implementation does not model" \
    ", a clock, duration or time point (SPEC.md STDOBL-039), which this implementation does not model" <<'CPP'
#include <algorithm>
#include <chrono>
#include <functional>
#include <memory>
#include <vector>

namespace ch = std::chrono;
using std::sort;
using Shared = std::shared_ptr<unsigned>;
using Function = std::function<unsigned(unsigned)>;

// Found by argument-dependent lookup, unqualified.
verified unsigned adl_sort(unsigned x)
    ensures (result == x)
{
    std::vector<unsigned> v{x, 3u};
    sort(v.begin(), v.end());
    return v[0];
}

verified unsigned using_sort(unsigned x)
    ensures (result == x)
{
    std::vector<unsigned> v{x, 3u};
    ::sort(v.begin(), v.end());
    return v[0];
}

verified unsigned lambda_sort(unsigned x)
    ensures (result == x)
{
    std::vector<unsigned> v{x, 3u};
    auto s = [](std::vector<unsigned>& w) { std::sort(w.begin(), w.end()); };
    s(v);
    return v[0];
}

template <class T>
verified unsigned first_sorted(T v)
    ensures (result == result)
{
    std::sort(v.begin(), v.end());
    return v[0];
}

verified unsigned sorted_first(unsigned x)
    ensures (result == result)
{
    std::vector<unsigned> v{x, 3u};
    return first_sorted(v);
}

verified unsigned largest(unsigned x)
    ensures (result == x)
{
    unsigned a[2] = {x, 3u};
    return *std::max_element(a, a + 2);
}

verified unsigned auto_unique(unsigned x)
    ensures (result == x)
{
    auto p = std::make_unique<unsigned>(x);
    auto raw = p.get();
    return *raw;
}

verified unsigned typedef_shared(unsigned x)
    ensures (result == x)
{
    Shared p = std::make_shared<unsigned>(x);
    auto raw = p.get();
    return *raw;
}

verified unsigned typedef_function(unsigned x)
    ensures (result == x + 1u)
{
    Function f = [](unsigned v) { return v + 1u; };
    return f(x);
}

verified unsigned aliased_chrono(unsigned x)
    ensures (result == x)
{
    ch::seconds s{x};
    return static_cast<unsigned>(s.count());
}
CPP

# SPEC: CONTRACTCOMP-012, EDGECASE-005
# A reference result through a typedef, a template argument, a member and an
# rvalue reference.
refuse references "$(reference pick 'unsigned int &')" "$(reference chosen 'unsigned int &')" \
    "$(reference Box::get 'unsigned int &')" "$(reference pass 'unsigned int &&')" <<'CPP'
#include <utility>

using Ref = unsigned&;

verified Ref pick(unsigned& a)
    ensures (result == a)
{
    return a;
}

template <class T>
verified T chosen(T a)
    ensures (result == a)
{
    return a;
}

verified unsigned choose(unsigned x)
    ensures (result == x)
{
    unsigned v = x;
    chosen<unsigned&>(v) = 5u;
    return v;
}

struct Box {
    unsigned v;

    verified unsigned& get()
        ensures (result == v)
    {
        return v;
    }
};

verified unsigned&& pass(unsigned&& a)
    ensures (result == a)
{
    return std::move(a);
}
CPP

# SPEC: EXCEPTCONCUR-002, DEFINEDBEHAVIOR-026
# A call that may throw, as a member of a library container and as a
# conversion the language inserts.
refuse noexcept_calls \
    "verified function 'pushed' has a body this implementation cannot state as a value: it calls 'push_back' at line" \
    "verified function 'convert' has a body this implementation cannot state as a value: it calls 'operator unsigned int' at line" \
    ", which is not declared not to throw, and 'pushed' is declared not to throw: an exception reaching its end would end the program through std::terminate, which is not an exit any path models (SPEC.md DEFINEDBEHAVIOR-026, EXCEPTCONCUR-002)" \
    ", which is not declared not to throw, and 'convert' is declared not to throw" <<'CPP'
#include <vector>

verified unsigned pushed(unsigned v) noexcept
    ensures (result == 1u)
{
    std::vector<unsigned> w;
    w.push_back(v);
    return static_cast<unsigned>(w.size());
}

struct Thrower {
    unsigned v;

    operator unsigned() const {
        throw 1;
    }
};

verified unsigned convert(Thrower t) noexcept
    ensures (result == result)
{
    unsigned u = t;
    return u;
}
CPP

# SPEC: DEFINEDBEHAVIOR-012, DEFINEDBEHAVIOR-024
# A pointer cast through a typedef'd functional cast, and a byte copy found
# through a using-declaration.
refuse bytes \
    "verified function 'typedef_cast' has a body this implementation cannot state as a value: a cast from 'const unsigned int *' to 'Pointer' at line" \
    ", which forms a pointer to, or a value from, storage of another type: it proves no alignment, provenance or type access (SPEC.md DEFINEDBEHAVIOR-012, EDGECASE-023)" \
    "verified function 'copied' has a body this implementation cannot state as a value: it calls 'memcpy' at line" \
    ", which reads or writes an object's bytes: an object's bytes are not its value (SPEC.md DEFINEDBEHAVIOR-024, EDGECASE-024)" <<'CPP'
#include <cstring>

using Pointer = unsigned*;
using std::memcpy;

verified unsigned typedef_cast(unsigned x)
    ensures (result == 7u)
{
    const unsigned k = 5u;
    Pointer p = Pointer(&k);
    *p = 7u;
    return k + 0u * x;
}

verified unsigned copied(unsigned x)
    ensures (result == 0u)
{
    unsigned a = x;
    unsigned b = 0u;
    memcpy(&b, &a, sizeof(a));
    return b;
}
CPP

# SPEC: DOMAIN-004
# A write in a loop clause, in a lambda a postcondition calls, and in an entry
# value.
refuse specifications \
    "verified function 'invariant_write' has a body this implementation cannot state as a value: it writes 'i' with '+=' at line" \
    "verified function 'measure_write' has a body this implementation cannot state as a value: it writes 'i' with '++' at line" \
    ", and evaluating a specification has no side effects (SPEC.md DOMAIN-004)" <<'CPP'
verified unsigned invariant_write(unsigned x)
    expects (x < 10u)
    ensures (result == x)
{
    unsigned i = 0u;
    while (i < x)
        invariant ((i += 0u) <= x)
        decreases (x - i)
    {
        ++i;
    }
    return i;
}

verified unsigned measure_write(unsigned x)
    expects (x < 10u)
    ensures (result == x)
{
    unsigned i = 0u;
    while (i < x)
        invariant (i <= x)
        decreases (x - i++)
    {
        ++i;
    }
    return i;
}
CPP

refuse postcondition_lambda \
    "the postcondition of verified function 'lambda_write' is not modeled by this implementation: it writes 'result' with '++' at line" <<'CPP'
verified unsigned lambda_write(unsigned x)
    expects (x < 10u)
    ensures ([&] { return result++; }() == x)
{
    return x;
}
CPP

refuse entry_write \
    "the postcondition of verified function 'entry_increment' is not modeled by this implementation: it writes 'r' with '++' at line" <<'CPP'
verified void entry_increment(unsigned& r)
    expects (r < 100u)
    ensures (r == old(r++) + 1u)
{
    r = r + 1u;
}
CPP

# SPEC: GHOST-001
# A ghost initializer is erased, so a write in it would be one the program
# never makes: through a call, a lambda, a comma, a container member and a
# statement expression that jumps.
refuse ghosts "the initializer of ghost 'called' calls 'bump', which is not pure" \
    "the initializer of ghost 'captured' has code of its own" "the initializer of ghost 'listed' has an assignment" \
    "the initializer of ghost 'pushed' calls 'push_back', which is not pure" \
    "the initializer of ghost 'jumped' has code of its own" <<'CPP'
#include <vector>

verified unsigned bump(unsigned& r)
    expects (r < 100u)
    ensures (result == r && r == old(r) + 1u)
{
    r = r + 1u;
    return r;
}

verified unsigned ghost_writes(unsigned x)
    expects (x < 10u)
    ensures (result == x + 1u)
{
    ghost unsigned called = bump(x);
    ghost unsigned captured = [&] {
        x = 7u;
        return 0u;
    }();
    ghost unsigned listed = (x += 3u, 0u);
    std::vector<unsigned> v;
    ghost unsigned pushed = (v.push_back(x), 0u);
    unsigned r = x;
    ghost unsigned jumped = ({
        if (x < 100u) {
            goto out;
        }
        0u;
    });
    r = 99u;
out:
    return r;
}
CPP

echo 'concurrency, unmodeled library families, reference results, throwing calls, byte views and specification effects reached by another name are refused by name'
