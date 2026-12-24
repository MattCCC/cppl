#!/usr/bin/env bash
# SPEC: STDMODEL-001, FAILCLOSED-004
# TRUST.md TCB-LIB-001, TCB-LIB-005
#
# The standard library families verified code has no model of (SPEC.md Annex
# Y): a verified body that uses one is refused by name at the use, rather than
# by whichever part of the library's implementation the lowering would first
# fail on. Each family's model obligations -- its states, its callbacks' effects,
# the lifetimes it depends on -- are then never assumed away: no claim is made.
# The modeled families are std::vector, std::basic_string, std::span,
# std::array, std::optional, std::variant and std::expected
# (tests/e2e/containers.sh, tests/e2e/sum_type_operations.sh); concurrency is
# refused in tests/negative/concurrency.sh.
set -euo pipefail

CPPL="$1"
WORK="$3"
CLANG="$4"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/unmodeled-library.XXXXXX")

source "$(dirname "$0")/../support/libcxx.sh"

fail() {
    echo "$1" >&2
    exit 1
}

# begin <unit> <standard>: a unit of refused cases, compiled in <standard>.
unit=""
standard=""
expected=()
stdlib=()
begin() {
    unit="$1"
    standard="$2"
    expected=()
    stdlib=()
    cat > "$run/$unit.cpp"
}

# refused <name> <use> <spelling> <what> <rule>: the verified function <name>
# follows on stdin. It is refused for its use of <spelling>, which is <what>
# of the model family <rule>, on the first of its lines that holds <use>.
refused() {
    local name="$1" use="$2" spelling="$3" what="$4" rule="$5" first line column
    first=$(($(wc -l < "$run/$unit.cpp") + 1))
    cat >> "$run/$unit.cpp"
    line=$(awk -v from="$first" -v name=" $name(" 'NR >= from && index($0, name) { print NR; exit }' "$run/$unit.cpp")
    column=$(awk -v at="$line" -v name=" $name(" 'NR == at { print index($0, name) + 1 }' "$run/$unit.cpp")
    use=$(awk -v from="$first" -v use="$use" 'NR >= from && index($0, use) { print NR; exit }' "$run/$unit.cpp")
    expected+=("$unit.cpp:$line:$column: error [unsupported-semantics]: verified function '$name' has a body this implementation cannot state as a value: it uses '$spelling' at line $use, $what (SPEC.md $rule), which this implementation does not model")
}

check() {
    local log="$run/$unit.log" status=0 diagnostic errors
    echo 'int main() { return 0; }' >> "$run/$unit.cpp"
    (cd "$run" && "$CPPL" "-std=$standard" ${stdlib[@]+"${stdlib[@]}"} -c "$unit.cpp" -o "$unit.o") > "$log" 2>&1 || status=$?
    # A refusal is an ordinary failure; a crash or a missing tool is not one.
    [ "$status" -eq 1 ] || { cat "$log" >&2; fail "unit '$unit' ended with status $status, not a refusal"; }
    [ ! -e "$run/$unit.o" ] || fail "an object was written for unit '$unit'"
    if grep -qE 'PROVEN|C\+\+L Trust Report' "$log"; then
        cat "$log" >&2
        fail "unit '$unit' was described as proven"
    fi
    for diagnostic in "${expected[@]}"; do
        grep -qxF -- "$diagnostic" "$log" || { cat "$log" >&2; fail "not refused for the stated reason: $diagnostic"; }
    done
    errors=$(grep -c 'error \[' "$log")
    [ "$errors" -eq "${#expected[@]}" ] || { cat "$log" >&2; fail "unit '$unit': $errors errors for ${#expected[@]} cases"; }
    echo "unit '$unit': ${#expected[@]} verified bodies refused by name"
}

begin library c++20 <<'CPP'
#include <algorithm>
#include <chrono>
#include <deque>
#include <filesystem>
#include <forward_list>
#include <functional>
#include <list>
#include <map>
#include <memory>
#include <memory_resource>
#include <queue>
#include <ranges>
#include <set>
#include <stack>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

int compared = 0;
struct Counting {
    bool operator()(int a, int b) const {
        ++compared;
        return a < b;
    }
};
struct Constant {
    unsigned long operator()(int) const { return 0ul; }
};
struct Unequal {
    bool operator()(int, int) const { return false; }
};
struct Noisy {
    void operator()(int* p) const {
        ++compared;
        delete p;
    }
};
CPP

# SPEC: STDOBL-002, STDOBL-003, STDOBL-004, STDOBL-011, STDOBL-012, STDOBL-013
# Sequences other than std::vector and std::basic_string, and the adaptors.
refused segmented 'std::deque<int> d;' std::deque 'a segmented dynamic sequence' STDOBL-002 <<'CPP'
verified int segmented(int x)
    ensures (result == x)
{
    std::deque<int> d;
    d.push_back(x);
    return d.front();
}

CPP
refused linked 'std::list<int> l;' std::list 'a linked sequence' STDOBL-003 <<'CPP'
verified int linked(int x)
    ensures (result == x)
{
    std::list<int> l;
    l.push_back(x);
    return l.front();
}

CPP
refused singly_linked 'std::forward_list<int> l;' std::forward_list 'a singly linked sequence' STDOBL-004 <<'CPP'
verified int singly_linked(int x)
    ensures (result == x)
{
    std::forward_list<int> l;
    l.push_front(x);
    return l.front();
}

CPP
refused stacked 'std::stack<int> s;' std::stack 'a container adaptor' STDOBL-011 <<'CPP'
verified int stacked(int x)
    ensures (result == x)
{
    std::stack<int> s;
    s.push(x);
    return s.top();
}

CPP
refused queued 'std::queue<int> q;' std::queue 'a container adaptor' STDOBL-012 <<'CPP'
verified int queued(int x)
    ensures (result == x)
{
    std::queue<int> q;
    q.push(x);
    return q.front();
}

CPP
refused heaped 'std::priority_queue<int> q;' std::priority_queue 'a heap adaptor' STDOBL-013 <<'CPP'
verified int heaped(int x)
    ensures (result == x)
{
    std::priority_queue<int> q;
    q.push(x);
    return q.top();
}

CPP

# SPEC: STDOBL-005, STDOBL-006, STDOBL-007, STDOBL-008, STDMODEL-008, COVERAGE-097, EDGECASE-054
# Ordered associative containers, one ordered by a comparator with an effect.
refused mapped 'std::map<int, int> m;' std::map 'an ordered associative map' STDOBL-005 <<'CPP'
verified int mapped(int x)
    ensures (result == x)
{
    std::map<int, int> m;
    m[0] = x;
    return m[0];
}

CPP
refused multimapped 'std::multimap<int, int> m;' std::multimap 'an ordered multi-map' STDOBL-006 <<'CPP'
verified unsigned long multimapped(int x)
    ensures (true)
{
    std::multimap<int, int> m;
    m.insert({x, x});
    return m.count(x);
}

CPP
refused counted_set 'std::set<int, Counting> s;' std::set 'an ordered associative set' STDOBL-007 <<'CPP'
verified unsigned long counted_set(int x)
    ensures (true)
{
    std::set<int, Counting> s;
    s.insert(x);
    return s.size();
}

CPP
refused ordered_multi 'std::multiset<int> s;' std::multiset 'an ordered multi-set' STDOBL-008 <<'CPP'
verified unsigned long ordered_multi(int x)
    ensures (true)
{
    std::multiset<int> s;
    s.insert(x);
    return s.count(x);
}

CPP

# SPEC: STDOBL-009, STDOBL-010, COVERAGE-098, EDGECASE-053, EDGECASE-055
# Hashed containers, one with a hash and an equality that disagree.
refused hashed 'std::unordered_map<int, int> m;' std::unordered_map 'a hashed associative map' STDOBL-009 <<'CPP'
verified int hashed(int x)
    ensures (result == x)
{
    std::unordered_map<int, int> m;
    m[x] = x;
    return m[x];
}

CPP
refused inconsistent_hash 'std::unordered_set<int, Constant, Unequal> s;' std::unordered_set 'a hashed set' STDOBL-010 <<'CPP'
verified unsigned long inconsistent_hash(int x)
    ensures (true)
{
    std::unordered_set<int, Constant, Unequal> s;
    s.insert(x);
    return s.count(x);
}

CPP

# SPEC: STDOBL-018, COVERAGE-090
refused viewed 'std::string_view v' std::basic_string_view 'a non-owning character view' STDOBL-018 <<'CPP'
verified unsigned long viewed()
    ensures (true)
{
    std::string_view v = "abc";
    return v.size();
}

CPP

# SPEC: STDOBL-024, STDOBL-025, STDOBL-026, COVERAGE-091, COVERAGE-092, COVERAGE-093, EDGECASE-010, EDGECASE-011, EDGECASE-057
# Smart pointers: a deleter with an effect, an aliasing shared pointer, and a
# weak pointer locked after it may have expired.
refused owned 'std::unique_ptr<int, Noisy> p' std::unique_ptr 'a unique owning pointer' STDOBL-024 <<'CPP'
verified int owned(int x)
    ensures (result == x)
{
    std::unique_ptr<int, Noisy> p(new int(x));
    return *p;
}

CPP
refused aliased 'std::shared_ptr<int> whole' std::shared_ptr 'a shared owning pointer' STDOBL-025 <<'CPP'
verified int aliased(int x)
    ensures (result == x)
{
    std::shared_ptr<int> whole = std::make_shared<int>(x);
    std::shared_ptr<int> alias(whole, whole.get());
    return *alias;
}

CPP
refused observed 'std::weak_ptr<int> w;' std::weak_ptr 'a non-owning shared observer' STDOBL-026 <<'CPP'
verified bool observed()
    ensures (true)
{
    std::weak_ptr<int> w;
    return w.lock() != nullptr;
}

CPP

# SPEC: STDOBL-027, STDOBL-029, STDMODEL-009, COVERAGE-099
# Type-erased callables and reference wrappers.
refused erased 'return f(x);' std::function 'a type-erased callable' STDOBL-027 <<'CPP'
verified int erased(const std::function<int(int)>& f, int x)
    ensures (true)
{
    return f(x);
}

CPP
refused wrapped 'std::ref(y)' std::reference_wrapper 'a reference-like wrapper' STDOBL-029 <<'CPP'
verified int wrapped(int x)
    ensures (result == x)
{
    int y = x;
    std::reference_wrapper<int> r = std::ref(y);
    return r.get();
}

CPP

# SPEC: STDOBL-038, STDOBL-039, STDOBL-041
# A filesystem path, a duration and a memory resource.
refused pathed 'std::filesystem::path p' std::filesystem::path 'a filesystem facility' STDOBL-038 <<'CPP'
verified bool pathed()
    ensures (true)
{
    std::filesystem::path p("a");
    return p.empty();
}

CPP
refused timed 'std::chrono::seconds s' std::chrono::duration 'a clock, duration or time point' STDOBL-039 <<'CPP'
verified long timed(long x)
    ensures (true)
{
    std::chrono::seconds s{x};
    return s.count();
}

CPP
refused resourced 'std::pmr::get_default_resource()' std::pmr::memory_resource 'a memory resource' STDOBL-041 <<'CPP'
verified bool resourced()
    ensures (true)
{
    return std::pmr::get_default_resource() != nullptr;
}

CPP

# SPEC: STDOBL-042, STDOBL-043, COVERAGE-095, COVERAGE-096, EDGECASE-051, EDGECASE-054
# A lazy view of a local, an algorithm given a comparator with an effect, and
# a ranges algorithm.
refused lazy 'std::views::take(' std::ranges::take_view 'a ranges library facility' STDOBL-042 <<'CPP'
verified unsigned long lazy(unsigned long n)
    ensures (true)
{
    std::vector<int> v{1, 2, 3};
    auto first = v | std::views::take(n);
    return 0ul;
}

CPP
refused sorted 'std::sort(' std::sort 'a standard algorithm' STDOBL-043 <<'CPP'
verified int sorted(int x)
    ensures (true)
{
    std::vector<int> v{x, 1};
    std::sort(v.begin(), v.end(), Counting{});
    return v[0];
}

CPP
refused ranges_sorted 'std::ranges::sort(' std::ranges 'a ranges library facility' STDOBL-042 <<'CPP'
verified int ranges_sorted(int x)
    ensures (true)
{
    std::vector<int> v{x, 1};
    std::ranges::sort(v);
    return v[0];
}

CPP
refused larger 'std::max(' std::max 'a standard algorithm' STDOBL-043 <<'CPP'
verified int larger(int x)
    ensures (true)
{
    return std::max(x, 0, Counting{});
}

CPP
check

# Choose a real standard-library implementation of each C++23 facility.
# Clang's language version does not imply the installed libstdc++ provides
# every C++23 header. Probe the actual type, not just header existence.
# A missing facility is a setup failure, never a successful refusal or skip.
select_cxx23_library() {
    local facility="$1" probe="$2"
    stdlib=()
    if printf '%s\n' "$probe" | "$CLANG" -std=c++23 -x c++ -fsyntax-only - \
        > "$run/$facility.default.log" 2>&1; then
        return
    fi
    if printf '%s\n' "$probe" | "$CLANG" -std=c++23 -stdlib=libc++ -x c++ -fsyntax-only - \
        > "$run/$facility.libcxx.log" 2>&1; then
        stdlib=(-stdlib=libc++)
        return
    fi
    cat "$run/$facility.default.log" "$run/$facility.libcxx.log" >&2
    fail "no installed C++23 standard library implements $facility"
}

# SPEC: STDOBL-016
begin library23_mdspan c++23 <<'CPP'
#include <mdspan>
CPP
select_cxx23_library mdspan '#include <mdspan>
using M = std::mdspan<int, std::extents<int, 2, 2>>;
static_assert(sizeof(M) > 0);'
refused dimensioned 'std::mdspan<' std::mdspan 'a non-owning multidimensional view' STDOBL-016 <<'CPP'
verified int dimensioned(int x)
    ensures (true)
{
    int cells[4] = {x, 0, 0, 0};
    std::mdspan<int, std::extents<int, 2, 2>> m(cells);
    return 0;
}

CPP
check

# SPEC: STDOBL-028
# libc++ has no std::move_only_function.
if [ -z "$(libcxx_binding "$CLANG" -std=c++23)" ]; then
begin library23_move_only c++23 <<'CPP'
#include <functional>
CPP
select_cxx23_library move_only_function '#include <functional>
using F = std::move_only_function<int(int)>;
static_assert(sizeof(F) > 0);'
refused moved_callable 'return f(x);' std::move_only_function 'a move-only type-erased callable' STDOBL-028 <<'CPP'
verified int moved_callable(std::move_only_function<int(int)>& f, int x)
    ensures (true)
{
    return f(x);
}

CPP
check
fi
