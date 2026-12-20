#!/usr/bin/env bash
# SPEC: CONSTRUCT-001, CONSTRUCT-151, FAILCLOSED-004
# RFC 0022: the V1 verified C++ subset, one row for each construct of SPEC.md
# Annex X.
#
# `fixtures/subset/manifest.tsv` classifies every construct Annex X lists:
#
#   verified  a verified body may use the construct, and it is modeled:
#             `subset/<fixture>` is proven with nothing unresolved and runs
#             as its `main` expects, and its refused twin
#             `negative/subset/<fixture>`, the same program with one thing
#             false, is refused with the diagnostic the row names;
#   refused   a verified body that uses the construct is refused:
#             `negative/subset/<fixture>` is refused with the diagnostic the
#             row names.
#
# A row may name, in a sixth column, the options both halves are compiled
# with: a construct whose semantics the options establish, as `float` and
# `double` are established by `-ffp-contract=off` (SPEC.md FLOAT-004).
#
# Either way a refused program writes no object. The manifest names each
# construct of Annex X once. boundaries.tsv retains additional refusals for
# supported constructs, so a construct the specification adds is not verified until it is
# classified here, and no fixture is left out of the matrix.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
SPEC="$FIXTURES/../../docs/SPEC.md"
MANIFEST="$FIXTURES/subset/manifest.tsv"
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"


mkdir -p "$WORK"
run=$(mktemp -d "$WORK/safety-subset.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

rows() {
    grep -v -e '^#' -e '^$' "$MANIFEST"
}

boundaries() {
    grep -v -e '^#' -e '^$' "$FIXTURES/subset/boundaries.tsv"
}

# Each construct of Annex X once, and nothing else.
grep -oE '\[CONSTRUCT-[0-9]{3}\]' "$SPEC" | tr -d '[]' | sort > "$run/specified"
rows | cut -f1 | sort > "$run/classified"
if ! diff -u "$run/specified" "$run/classified" > "$run/coverage.diff"; then
    cat "$run/coverage.diff" >&2
    fail "manifest.tsv does not classify each construct of SPEC.md Annex X exactly once"
fi
[ "$(wc -l < "$run/specified" | tr -d ' ')" = 151 ] || fail "SPEC.md Annex X no longer lists 151 constructs"
[[ "$(rows | awk -F '\t' '$3 == "verified" { n++ } END { print n+0 }')" == 151 ]] ||
    fail "every Annex X construct requires a verified form and a refused twin"

# Every fixture belongs to a row.
{ rows; boundaries; } | cut -f3,4 | while IFS=$'\t' read -r verdict fixture; do
    printf 'negative/subset/%s\n' "$fixture"
    if [ "$verdict" = verified ]; then
        printf 'subset/%s\n' "$fixture"
    fi
done | sort > "$run/listed"
(cd "$FIXTURES" && find subset negative/subset -name '*.cpp' | sort) > "$run/present"
if ! diff -u "$run/listed" "$run/present" > "$run/fixtures.diff"; then
    cat "$run/fixtures.diff" >&2
    fail "the fixtures of the matrix are not exactly those manifest.tsv names"
fi

# compile <source> <stem> [options...]: succeeds when the compiler accepts
# the program.
compile() {
    local source="$1" stem="$2"
    shift 2
    "$CPPL" -std=c++23 "$@" -c "$source" -o "$run/$stem.o" --cppl-trust-report > "$run/$stem.report" \
        2> "$run/$stem.err"
}

# MODULE-002. Clang consumes the BMI. Verification independently requires
# the contract bound to the object. Prepare both before parallel imports.
module_provider() {
    local name="$1" source="$FIXTURES/subset/$2"
    "$CPPL" -std=c++23 -c "$source" -Xclang -emit-module-interface -o "$run/$name.pcm"
    compile "$source" "$name" "--cppl-emit-interface=$run/$name.cppli" ||
        { cat "$run/$name.err" >&2; fail "module $name did not compile"; }
    grep -Eq '^Function contracts proven: +1$' "$run/$name.report" || fail "missing proof for $name"
    grep -Eq '^Unresolved obligations: +0$' "$run/$name.report" || fail "unresolved obligations for $name"
    grep -Fxq 'status proven' "$run/$name.cppli" || fail "missing contract for $name"
}

module_provider exported x139_export_block.cpp
if compile "$FIXTURES/subset/x138_import_contract.cpp" missing "-fprebuilt-module-path=$run"; then
    fail "a BMI supplied a contract without verification metadata"
fi
[[ ! -e "$run/missing.o" ]] && grep -Fq 'no imported verification interface records its contract' "$run/missing.err" ||
    { cat "$run/missing.err" >&2; fail "missing interface did not fail closed"; }
if [[ "${4:-}" != --boundaries-only ]]; then
    module_provider annex x137_named_interface.cpp
fi

# row <id> <construct> <verdict> <fixture> <diagnostic> [options]: the row's
# fixtures, as the manifest classifies them. Each row is a case of its own, in
# files of its own, so the rows are checked side by side (support/parallel.sh).
row() {
    local id="$1" construct="$2" verdict="$3" fixture="$4" diagnostic="$5"
    local stem="${fixture%.cpp}"
    local -a options=()
    [ -z "${6:-}" ] || read -ra options <<< "$6"
    case "$verdict" in
        verified)
            local source="$FIXTURES/subset/$fixture" module=
            local -a objects=()
            case "$id" in
                CONSTRUCT-137) module=annex ;;
                CONSTRUCT-139) module=exported ;;
                CONSTRUCT-138)
                    options+=("-fprebuilt-module-path=$run" "--cppl-import-interface=$run/exported.cppli")
                    objects+=("$run/exported.o")
                    ;;
            esac
            if [[ -n "$module" ]]; then
                source="$FIXTURES/modules/${module}_main.cpp"
                objects+=("$run/$module.o")
                options+=("-fprebuilt-module-path=$run")
            elif ! compile "$source" "$stem" "${options[@]}"; then
                cat "$run/$stem.err" >&2
                fail "$id ($construct): subset/$fixture is refused"
            fi
            grep -Eq '^Unresolved obligations: +0$' "$run/${module:-$stem}.report" ||
                fail "$id ($construct): subset/$fixture leaves an obligation unresolved"
            if [[ "$id" == CONSTRUCT-138 ]]; then
                grep -Eq '^Function contracts imported: +1$' "$run/$stem.report" || fail "missing imported contract"
                grep -Eq 'relying on imported contracts: +1$' "$run/$stem.report" || fail "missing import dependency"
            fi
            "$CPPL" -std=c++23 "${options[@]}" "$source" "${objects[@]}" -o "$run/$stem" 2> "$run/$stem.link.err" ||
                fail "$id ($construct): subset/$fixture does not link"
            "$run/$stem" || fail "$id ($construct): subset/$fixture does not run as its main expects"
            ;;
        exported)
            # Keep the original module sources intact. Verify each export
            # and require rejection when its actual result violates the Law.
            local original="$FIXTURES/negative/subset/$fixture"
            compile "$original" "$stem" "--cppl-emit-interface=$run/$diagnostic.cppli" ||
                { cat "$run/$stem.err" >&2; fail "unverified export in $fixture"; }
            grep -Eq '^Function contracts proven: +1$' "$run/$stem.report" || fail "missing export proof"
            grep -Fxq 'status proven' "$run/$diagnostic.cppli" || fail "missing exported contract"
            sed 's/return x;/return x + 1u;/' "$original" > "$run/$stem.false.cpp"
            if compile "$run/$stem.false.cpp" "$stem.false" || [[ -e "$run/$stem.false.o" ]] ||
                ! grep -Fq "verified function 'probe' does not satisfy its contract" "$run/$stem.false.err"; then
                cat "$run/$stem.false.err" >&2
                fail "$id ($construct): incorrect handling of a false exported contract"
            fi
            return
            ;;
        refused)
            # Only its refused twin, below.
            ;;
        *)
            fail "$id ($construct): unknown verdict '$verdict'"
            ;;
    esac
    if compile "$FIXTURES/negative/subset/$fixture" "$stem.refused" "${options[@]}"; then
        fail "$id ($construct): negative/subset/$fixture is accepted"
    fi
    [ ! -e "$run/$stem.refused.o" ] || fail "$id ($construct): negative/subset/$fixture wrote an object"
    if ! grep -Eq -- "$diagnostic" "$run/$stem.refused.err"; then
        cat "$run/$stem.refused.err" >&2
        fail "$id ($construct): negative/subset/$fixture is refused, but not with '$diagnostic'"
    fi
}

cases_begin "$run/cases"
verified=0
refused=0
if [[ "${4:-}" != --boundaries-only ]]; then
    while IFS=$'\t' read -r id construct verdict fixture diagnostic options; do
        case "$verdict" in
            verified) verified=$((verified + 1)) ;;
            refused) refused=$((refused + 1)) ;;
        esac
        case_run row "$id" "$construct" "$verdict" "$fixture" "$diagnostic" "$options"
    done < <(rows)
fi
additional=0
while IFS=$'\t' read -r id construct verdict fixture diagnostic options; do
    [[ ( "$verdict" == refused || "$verdict" == exported ) && -n "$diagnostic" ]] || fail "invalid boundary for $id"
    grep -Eq "^$id[[:space:]].*[[:space:]]verified[[:space:]]" "$MANIFEST" ||
        fail "boundary for unverified construct $id"
    additional=$((additional + 1))
    case_run row "$id" "$construct" "$verdict" "$fixture" "$diagnostic" "$options"
done < <(boundaries)
cases_end

echo "safety subset: $verified constructs verified, $refused refused, $additional additional refusals"
