#!/usr/bin/env bash
# A refinement written as a template argument of a standard class is its base
# type in the specialization, and nothing charges its predicate there.
#
# SPEC: STDMODEL-003, STDMODEL-004, STDMODEL-005, STDMODEL-020
#
# Each refused program is refused where the refinement is written, naming it and
# the class; its accepted twin holds the base type.
set -euo pipefail
CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/refined-payloads.XXXXXX")

source_of() {
    {
        printf '#include <%s>\n' array expected optional span tuple utility variant vector
        echo 'type Index = unsigned where (self < 10u);'
        cat
        echo 'int main() { return 0; }'
    } > "$run/$1.cpp"
}

# refused NAME CLASS: refused for `Index` written as an argument of CLASS.
refused() {
    local name="$1"
    source_of "$name"
    if "$CPPL" -std=c++23 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1; then
        echo "a refined argument was accepted: $name" >&2
        exit 1
    fi
    test ! -e "$run/$name"
    if grep -q PROVEN "$run/$name.log" ||
        ! grep -qF "refinement 'Index' is written as a template argument of '$2'" "$run/$name.log"; then
        echo "$name was not refused for its refined argument" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

accepted() {
    source_of "$1"
    if ! "$CPPL" -std=c++23 "$run/$1.cpp" -o "$run/$1" > "$run/$1.log" 2>&1; then
        echo "valid source was refused: $1" >&2
        cat "$run/$1.log" >&2
        exit 1
    fi
}

refused optional_local std::optional <<'CPP'
verified unsigned held(unsigned x) ensures (result == x) {
    std::optional<Index> at = x;
    return *at;
}
CPP
accepted optional_local_at_the_base_type <<'CPP'
verified unsigned held(unsigned x) ensures (result == x) {
    std::optional<unsigned> at = x;
    return *at;
}
CPP
refused optional_alias std::optional <<'CPP'
using Slot = std::optional<Index>;
verified unsigned held(unsigned x) ensures (result == x) {
    Slot at = x;
    return *at;
}
CPP
refused optional_parameter std::optional <<'CPP'
verified bool held(std::optional<Index> at) ensures (result == result) { return at.has_value(); }
CPP
refused optional_reference std::optional <<'CPP'
verified bool held(const std::optional<Index>& at) ensures (result == result) { return at.has_value(); }
CPP
refused optional_pointer std::optional <<'CPP'
verified bool held(std::optional<Index>* at) ensures (result == (at == nullptr)) { return at == nullptr; }
CPP
refused optional_result std::optional <<'CPP'
verified std::optional<Index> made(unsigned x) ensures (true) { return x; }
verified unsigned held(unsigned x) ensures (result == result) {
    auto at = made(x);
    return at.has_value() ? 1u : 0u;
}
CPP
refused optional_constructed std::optional <<'CPP'
verified std::optional<unsigned> made(unsigned x) ensures (true) { return std::optional<Index>(x); }
CPP
refused optional_member std::optional <<'CPP'
struct Cell { std::optional<Index> at; };
verified unsigned held(unsigned x) ensures (result == x) {
    Cell cell{x};
    return x;
}
CPP
refused optional_member_of_the_implicit_object std::optional <<'CPP'
class Cell {
public:
    verified bool held() const ensures (result == result) { return at.has_value(); }
private:
    std::optional<Index> at;
};
CPP
refused variant_local std::variant <<'CPP'
verified bool held(unsigned x) ensures (result == result) {
    std::variant<bool, Index> either = true;
    return std::holds_alternative<bool>(either);
}
CPP
refused expected_value std::expected <<'CPP'
verified bool held(std::expected<Index, int> got) ensures (result == result) { return got.has_value(); }
CPP
refused expected_error std::expected <<'CPP'
verified bool held(std::expected<int, Index> got) ensures (result == result) { return got.has_value(); }
CPP
accepted expected_at_the_base_types <<'CPP'
verified bool held(std::expected<unsigned, int> got) ensures (result == result) { return got.has_value(); }
CPP
refused vector_member std::vector <<'CPP'
struct Row { std::vector<Index> cells; };
verified unsigned held(Row row, unsigned x) ensures (result == x) { return row.cells.empty() ? x : x; }
CPP
refused vector_pointer std::vector <<'CPP'
verified bool held(std::vector<Index>* row) ensures (result == (row == nullptr)) { return row == nullptr; }
CPP
refused span_pointer std::span <<'CPP'
verified bool held(std::span<Index>* row) ensures (result == (row == nullptr)) { return row == nullptr; }
CPP
refused optional_of_a_pair std::optional <<'CPP'
verified bool held(std::optional<std::pair<Index, int>> at) ensures (result == result) { return at.has_value(); }
CPP
refused pair_of_an_optional std::optional <<'CPP'
verified int held(std::pair<std::optional<Index>, int> both) ensures (result == both.second) { return both.second; }
CPP
refused array_of_pairs std::pair <<'CPP'
verified unsigned held(std::array<std::pair<Index, int>, 2> row, unsigned x) ensures (result == x) { return x; }
CPP
