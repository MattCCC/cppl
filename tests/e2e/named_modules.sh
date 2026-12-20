#!/usr/bin/env bash
# SPEC: MODULE-001, MODULE-002, TUBOUND-004, TU-004, TRUSTED-002, COVERAGE-074
# Exercise real BMIs and object-bound evidence together. The global module
# linkage of step permits a matching declaration in a different named module.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
CLANG="$4"
mkdir -p "$3"
cd "$(mktemp -d "$3/modules.XXXXXX")"
cat > service.cpp <<'CPP'
export module service;
export extern "C++" verified unsigned step(unsigned x) expects (x < 100u) ensures (result == x + 1u) { return x + 1u; }
#include "relative.cpp"
CPP
cat > application.cpp <<'CPP'
export module application;
import service;
extern "C++" verified unsigned step(unsigned x) expects (x < 100u) ensures (result == x + 1u);
export verified unsigned use(unsigned x) expects (x < 100u) ensures (result == x + 1u) { return step(x); }
#include "relative_trusting.cpp"
CPP
cat > missing.cpp <<'CPP'
export module missing;
import service;
#include "relative_user.cpp"
CPP
cat > main.cpp <<'CPP'
import application;
int main() { return use(17u) != 18u; }
CPP
cat > api.cpp <<'CPP'
export module api;
export verified unsigned inc(unsigned x) expects (x < 100u) ensures (result == x + 1u) { return x + 1u; }
law identity(unsigned x) proves (x == x);
CPP
cat > consumer.cpp <<'CPP'
module api;
verified unsigned inc(unsigned x) expects (x < 100u) ensures (result == x + 1u);
verified unsigned use(unsigned x) expects (x < 100u) ensures (result == x + 1u) { return inc(x); }
CPP

refuse() {
    local name="$1" reason="$2"
    shift 2
    if "$CPPL" "${flags[@]}" "$@" -c "$name.cpp" -o "$name.rejected.o" > "$name.log" 2>&1 ||
        [[ -e "$name.rejected.o" ]] || ! grep -Fq "$reason" "$name.log"; then
        cat "$name.log" >&2
        echo "wrong module outcome for $name" >&2
        exit 1
    fi
}

for standard in c++20 c++23 c++26; do
    flags=("-std=$standard" -fprebuilt-module-path=. "-I$FIXTURES/law_exchange")
    for unit in api service; do
        "$CPPL" "${flags[@]}" -c "$unit.cpp" -Xclang -emit-module-interface -o "$unit.pcm"
        "$CPPL" "${flags[@]}" -c "$unit.cpp" -o "$unit.o" "--cppl-emit-interface=$unit.cppli"
        grep -Fxq 'status proven' "$unit.cppli"
    done
    "$CPPL" "${flags[@]}" -c consumer.cpp -o consumer.o --cppl-import-interface=api.cppli --cppl-trust-report > consumer.report
    grep -Eq '^Function contracts imported: +1$' consumer.report
    refuse consumer 'no imported verification interface records its contract'
    refuse missing "rests on trusted law 'assumed_seven'" --cppl-import-interface=service.cppli

    "$CPPL" "${flags[@]}" -c application.cpp -o application.o --cppl-import-interface=service.cppli \
        --cppl-emit-interface=application.cppli --cppl-trust-report > report
    grep -Eq '^Laws proven: +2$' report
    grep -Eq '^Proof declarations proven: +1$' report
    grep -Eq '^Trust-dependent claims: +3$' report
    grep -Eq 'rests on assumed_seven .*through a proof it uses' report
    grep -Eq '^Function contracts imported: +1$' report
    grep -Eq 'relying on imported contracts: +1$' report
    grep -Fq 'imported from service.cppli, entry ' report
    grep -Eq '^Unresolved obligations: +0$' report
    [[ "$(grep -c '^law ' application.cppli)" == 2 ]]
    "$CPPL" "${flags[@]}" -c application.cpp -Xclang -emit-module-interface -o application.pcm \
        --cppl-import-interface=service.cppli
    "$CLANG" "${flags[@]}" main.cpp application.o service.o -o native
    ./native

    sed 's/return step(x);/return x;/' application.cpp > false.cpp
    refuse false "verified function 'use' does not satisfy its contract" --cppl-import-interface=service.cppli
    sed 's/x < 100u/x < 101u/' consumer.cpp > changed.cpp
    refuse changed "is not the one 'api.cppli' records as verified" --cppl-import-interface=api.cppli
done
