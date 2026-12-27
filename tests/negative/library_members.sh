#!/usr/bin/env bash
# SPEC: EXPR-002, CONSTRUCT-112, STDMODEL-001, STDMODEL-003, STDMODEL-005
# Refuse an unreadable payload and uses of library objects outside the model.
set -euo pipefail
CPPL="$1"
mkdir -p "$3"
run=$(mktemp -d "$3/library-members.XXXXXX")

# SPEC: STDMODEL-003, STDOBL-022, STDOBL-023, CONSTRUCT-044
for standard in c++17 c++20 c++23 c++26; do
    if "$CPPL" "-std=$standard" "$2/negative/library_order.cpp" -o "$run/order" > "$run/order.log" 2>&1 ||
        [ -e "$run/order" ] || grep -Eq 'PROVEN|internal error' "$run/order.log"; then
        cat "$run/order.log" >&2
        exit 1
    fi
    for name in wrong_first wrong_later wrong_engagement wrong_both_empty; do
        grep -Eq "error \[(proof-failure|kernel-rejection)\]: (verified function|return path) '$name( path [0-9]+)?' does not satisfy its contract" "$run/order.log"
    done
    grep -Fq "error [unsupported-semantics]: verified function 'custom_order'" "$run/order.log"
    grep -Fq 'ordering requires built-in integer or bool components' "$run/order.log"
done

refused() {
    local name="$1" kind="$2" reason="$3"
    {
        printf '#include <%s>\n' expected optional tuple utility
        cat
        echo 'int main() { return 0; }'
    } > "$run/$name.cpp"
    if "$CPPL" -std=c++23 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        [ -e "$run/$name" ] || grep -Eq 'PROVEN|internal error' "$run/$name.log" ||
        ! grep -F "error [$kind]" "$run/$name.log" | { grep -Fq "$reason" && cat > /dev/null; }; then
        echo "expected $name to be refused for $reason" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

refused unguarded kernel-rejection "call-site precondition for 'read -> std::expected::operator*' is not proven" <<'CPP'
struct Response {
    std::expected<int, unsigned> status;
    int count;
};
verified int read(const Response& r)
    ensures (result == (r.status.has_value() ? *r.status : r.count))
{
    return *r.status;
}
CPP

refused unordered_pair unsupported-semantics "C++ does not order the two" <<'CPP'
verified int bump(int& x) ensures (result == 1 && x == 1) { x = 1; return x; }
verified int two(int x) ensures (result == 1) {
    std::pair<int, int> p(bump(x), bump(x));
    return p.first;
}
CPP

refused optional_ctor unsupported-semantics "a member constructor must have a verified local definition" <<'CPP'
struct Box {
    std::optional<int> item;
    verified Box(int n) ensures (item.has_value()) : item(n) {}
};
CPP

refused product_temporary unsupported-semantics "is constructed from its components only where it initializes a local or a member" <<'CPP'
verified int first(int n) ensures (result == n) {
    return std::get<0>(std::make_pair(n, 2));
}
CPP

refused sum_bindings unsupported-semantics "structured binding 'first' names a member or element" <<'CPP'
struct Box { std::optional<int> value; int other; };
verified int second(int n) ensures (result == n) {
    Box b{1, n};
    auto [first, last] = b;
    return last;
}
CPP

refused sum_braces unsupported-semantics "is given a braced list for its payload" <<'CPP'
struct Point { int x; int y; };
struct Box { std::optional<Point> value; int other; };
verified int second(int n) ensures (result == n) {
    Box b{{{1, 2}}, n};
    return b.other;
}
CPP

refused tie_pair unsupported-semantics "std::tuple::operator=" <<'CPP'
verified int first(int n) ensures (result == n) {
    int answer = 0;
    int other = 0;
    std::tie(answer, other) = std::make_pair(n, 2);
    return answer;
}
CPP

refused default_nonconstant unsupported-semantics "default member initializer names more than constants" <<'CPP'
int choose();
struct Box { std::optional<int> value = choose(); int other; };
verified int second(int n) ensures (result == n) {
    Box b;
    b.other = n;
    return b.other;
}
CPP
