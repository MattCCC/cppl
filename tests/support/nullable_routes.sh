#!/usr/bin/env bash
# SPEC: VERIFIED-046. Both operations, all four clause spellings and the
# eight tests. In the refused twin only the arm of the access changes.
nullable_routes() {
    local mode=$1 kind clause test name access on_true next=0 calls=''
    for kind in readable writable; do
        for clause in "p == nullptr || $kind(p)" "nullptr == p || $kind(p)" \
                      "p != nullptr ==> $kind(p)" "nullptr != p ==> $kind(p)"; do
            for test in 'p != nullptr' 'nullptr != p' '!(p == nullptr)' '!(nullptr == p)' \
                        'p == nullptr' 'nullptr == p' '!(p != nullptr)' '!(nullptr != p)'; do
                name="route_$next"
                on_true=$((next % 8 < 4))
                if [[ $mode == refused ]]; then
                    on_true=$((1 - on_true))
                fi
                if [[ $kind == readable ]]; then
                    access='return p[0] % 8u;'
                    calls+="if ($name(nullptr) || $name(&value) != 4u) return 1;"
                else
                    access='p[0] = 4u; return 4u;'
                    calls+="value = 12u; if ($name(nullptr) || $name(&value) != 4u || value != 4u) return 2;"
                fi
                printf 'verified unsigned %s(unsigned* p) expects (%s) ensures (result < 8u) {\n' "$name" "$clause"
                if ((on_true)); then
                    printf '    if (%s) { %s } return 0u;\n' "$test" "$access"
                else
                    printf '    if (%s) return 0u; %s\n' "$test" "$access"
                fi
                printf '}\n'
                next=$((next + 1))
            done
        done
    done
    printf 'int main() { unsigned value = 12u; %s return 0; }\n' "$calls"
}
