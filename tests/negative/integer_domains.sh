#!/usr/bin/env bash
# What the proof-only mathematical integers @Z and @N cannot let through
# (SPEC.md 19.1, WORD-004, RFC 0026).
#
# A domain has no runtime representation, no implicit conversion relates it to a
# machine integer in either direction, @N owes that every value it forms is a
# natural number, and division owes a nonzero divisor. Each program here
# crosses one of those lines and must be refused for that reason. The accepted
# programs are in `fixtures/integer_domains.cpp`, driven by
# `e2e/integer_domains.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/integer-domains.XXXXXX")

refuse() {
    local name="$1"
    shift
    local status=0
    "$CPPL" -std=c++20 --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    local diagnostic
    for diagnostic in "$@"; do
        if ! grep -qF "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

meaning() {
    echo "error [unsupported-semantics]: law '$1' cannot be given formal meaning: $2"
}

# SPEC: CXXTYPE-008
refuse domain_macro "law 'signed_is_not_natural' is not proven"
mkdir -p "$run/twins"
refuse twins/domain_argument "law 'domain_argument' is not proven" "law 'domain_branch' is not proven"
cat > "$run/pick.hpp" <<'CPP'
#define SECOND(first, second, ...) second
#define PICK(argument) SECOND(argument, 0, 0)
#define USE_Z PICK(@Z)
CPP
cat > "$run/pick.cpp" <<'CPP'
law consumed() proves (USE_Z == 1);
int main() { return 0; }
CPP
refuse_consumed() {
    local name=$1 diagnostic=$2
    shift 2
    local status=0
    "$CPPL" -std=c++20 --cppl-trust-report '-DZ=0,1' "$@" -o "$run/$name" > "$run/$name.log" 2>&1 || status=$?
    if [ "$status" != 1 ] || [ -e "$run/$name" ] || grep -qE 'PROVEN|C\+\+L Trust Report' "$run/$name.log" ||
       ! grep -Fq "$diagnostic" "$run/$name.log"; then
        cat "$run/$name.log" >&2
        exit 1
    fi
}
bad="law 'consumed' is not proven"
cat "$run/pick.hpp" "$run/pick.cpp" | refuse_consumed stream "$bad" -x c++ /dev/stdin
{
    printf '%s\n' '#define SECOND(a,b,...) b' '#define PICK(x) SECOND(x,0,0)'
    printf '%s\n' 'law consumed() proves (PICK(@\  ' 'Z) == 1);' 'int main() { return 0; }'
} > "$run/splice.cpp"
refuse_consumed splice "$bad" "$run/splice.cpp"
echo '#define FOUND_HEADER 1' > "$run/@Z"
cat > "$run/header-name.cpp" <<'CPP'
#include "pick.hpp"
%:if __has_include(<@Z>) && !PICK(@Z)
law consumed() proves (0 == 1);
#else
law consumed() proves (1 == 1);
#endif
int main() { return 0; }
CPP
refuse_consumed header_name "$bad" "-I$run" "$run/header-name.cpp"
refuse_consumed forced "$bad" "--imacros=$run/pick.hpp" "$run/pick.cpp"
options=('-DPICK(x)=SECOND(x,0,0)' '-DSECOND(a,b,...)=b' "$run/pick.cpp")
refuse_consumed named "$bad" '--define-macro=USE_Z=PICK(@Z)' "${options[@]}"
refuse_consumed forwarded "$bad" '-Wp,-DUSE_Z=PICK(@Z)' "${options[@]}"
refuse_consumed separate "$bad" -Xpreprocessor -D -Xpreprocessor 'USE_Z=PICK(@Z)' "${options[@]}"
printf '%s\n' '-DUSE_Z=PICK(@Z)' > "$run/hidden.cfg"
refuse_consumed config 'a Clang configuration defines a macro containing a mathematical domain' \
    "--config=$run/hidden.cfg" "${options[@]}"
# SPEC: CXXTYPE-008. The macro discards the entire argument, including
# the domain sigil. The caller's preprocessing can change the input bytes.
opaque="cannot check mathematical domain tokens with Clang option"
cat > "$run/trigraph.cpp" <<'CPP'
#define SECOND(first, second, ...) second
#define PICK(argument) SECOND(argument, 0, 0)
law consumed() proves (PICK(@??/
Z) == 1);
int main() { return 0; }
CPP
refuse_consumed trigraph "$bad" -trigraphs "$run/trigraph.cpp"
refuse_consumed default_trigraph "$bad" -std=c++14 "$run/trigraph.cpp"
printf '%s\n' '-Xclang -ftrigraphs' > "$run/trigraph.cfg"
refuse_consumed config_trigraph "$bad" "--config=$run/trigraph.cfg" "$run/trigraph.cpp"
printf '%s\n' 'int main() { return 0; }' > "$run/virtual.cpp"
cat "$run/pick.hpp" "$run/pick.cpp" > "$run/actual.cpp"
cat > "$run/overlay.json" <<JSON
{"version":0,"roots":[{"type":"file","name":"$run/virtual.cpp","external-contents":"$run/actual.cpp"}]}
JSON
refuse_consumed overlay "$opaque" -vfsoverlay "$run/overlay.json" "$run/virtual.cpp"
refuse_consumed remap "$opaque" -Xclang -remap-file -Xclang "$run/virtual.cpp;$run/actual.cpp" "$run/virtual.cpp"
# Each is sought for the option itself, also where the driver reads no
# configuration file of its own.
refuse_consumed overlay_alone "$opaque" --no-default-config -vfsoverlay "$run/overlay.json" "$run/virtual.cpp"
refuse_consumed remap_alone "$opaque" --no-default-config -Xclang -remap-file -Xclang \
    "$run/virtual.cpp;$run/actual.cpp" "$run/virtual.cpp"
# One a macro puts together names whatever the macros make of it.
refuse domain_assembled \
    "protecting mathematical domain tokens (SPEC.md CXXTYPE-008): the domain at " \
    "domain_assembled.cpp:8:" \
    "does not come from an '@' and a name written together"

# SPEC: CXXTYPE-004, CXXTYPE-013
# Where the program run has text, a domain is refused at each place it is written.
refuse domain_runtime_use \
    "domain_runtime_use.cpp:4:5: error [unsupported-semantics]: @Z is a mathematical domain, which has no runtime representation: it is written only where a specification is, such as a Law or proof parameter, a quantifier binder or a contract (SPEC.md CXXTYPE-004)" \
    "domain_runtime_use.cpp:4:12: error [unsupported-semantics]: @Z is a mathematical domain"

# SPEC: CXXTYPE-007
# No implicit conversion in either direction, and a conversion into a domain is
# written only as @Z(x) or @N(x).
refuse domain_implicit_conversion \
    "domain_implicit_conversion.cpp:4:33: $(meaning mixed "there is no implicit conversion between a machine integer and a mathematical domain; write @Z(x) or @N(x) (SPEC.md 19.1)")"
refuse domain_back_to_machine \
    "domain_back_to_machine.cpp:4:13: $(meaning back "a value of @Z has no conversion back to a machine integer: relate the two by stating that the machine value equals it, as @Z(x) == e (SPEC.md CXXTYPE-007)")"
refuse domain_cast_into \
    "domain_cast_into.cpp:4:13: $(meaning cast_into "a conversion into @Z is written @Z(x) (SPEC.md 19.1)")"

# SPEC: CXXTYPE-012
# Nor does one relate @N and @Z, and Clang's refusal names the domains as written.
refuse domain_mixed_operands \
    "domain_mixed_operands.cpp:4:37: error [cpp-semantic]: invalid operands to binary expression ('@Z' and '@N')"

# SPEC: CXXTYPE-004
# @Z has no bits: no shift or bit operation is declared for it.
refuse domain_bit_operation \
    "domain_bit_operation.cpp:5:15: error [cpp-semantic]: invalid operands to binary expression ('@Z' and 'int')" \
    "domain_bit_operation.cpp:8:16: error [cpp-semantic]: invalid operands to binary expression ('@Z' and '@Z')"

# SPEC: CXXTYPE-012
# @N: a negative literal is not one, and subtraction and @N(x) owe a natural
# result, which nothing here shows.
refuse domain_negative_natural \
    "domain_negative_natural.cpp:4:34: $(meaning below_zero "a negative value is not a valid @N literal (SPEC.md 19.1)")"
refuse domain_natural_subtraction \
    "domain_natural_subtraction.cpp:3:5: error [kernel-rejection]: law 'natural_predecessor' is not proven" \
    "note: goal: forall z. (Eq<u1>(le:z(0:z, #0), 1:u1) -> (Eq<u1>(le:z(1:z, #0), 1:u1) && Eq<u1>(lt:z(sub_wrap:z(#0, 1:z), #0), 1:u1)))"
refuse domain_natural_conversion \
    "domain_natural_conversion.cpp:3:5: error [kernel-rejection]: law 'natural_of_int' is not proven" \
    "note: goal: forall i32. (Eq<u1>(le:i32(0:i32, #0), 1:u1) && Eq<u1>(ge:z(convert:z(#0), 0:z), 1:u1))"
refuse domain_ghost_natural \
    "domain_ghost_natural.cpp:6:23: error [kernel-rejection]: an operation in verified function 'same' is not shown to have defined behavior: negative natural number: 'x' is not shown to be nonnegative, so @N(x) is not a natural number" \
    "note: @N(x) is the value of x as a natural number, which requires proof that it is nonnegative (SPEC.md 19.1)"
refuse domain_natural_instantiation \
    "domain_natural_instantiation.cpp:11:5: error [proof-failure]: the arguments of 'nonneg' are not shown to be defined" \
    "note: their application requires Eq<u1>(le:z(0:z, #0), 1:u1)"

# SPEC: CXXTYPE-011
# Division owes a nonzero divisor, and it truncates toward zero.
refuse domain_division_by_zero \
    "domain_division_by_zero.cpp:3:5: error [kernel-rejection]: law 'divided' is not proven" \
    "note: goal: forall z. forall z. (Eq<u1>(eq:z(#0, 0:z), 0:u1) && Eq<z>(quot:z(#1, #0), quot:z(#1, #0)))"
refuse domain_truncating_quotient \
    "domain_truncating_quotient.cpp:3:5: error [kernel-rejection]: law 'floored' is not proven"

# SPEC: CXXTYPE-014
# The core's integers stop at magnitude 2^127 - 1: past it a check is
# rejected, never wrapped.
refuse domain_magnitude_bound \
    "domain_magnitude_bound.cpp:5:5: error [kernel-rejection]: law 'past_the_bound' is not proven" \
    "normalization budget exhausted: an integer of @Z leaves the magnitude 2^127 - 1 the core holds"

# SPEC: CXXTYPE-005, WORD-004
# The domain spellings are closed. Collection constructors must be applied to
# their type arguments; a bare @Seq does not denote a mathematical type.
refuse domain_sequence_unimplemented \
    "error [cpp-semantic]"
refuse domain_unknown_spelling \
    "domain_unknown_spelling.cpp:4:21: error [cppl-syntax]: '@Q' is not a C++L mathematical domain: the domains are @N, @Z, @Seq, @Set and @Map (SPEC.md CXXTYPE-005)"
refuse domain_reserved_name \
    "domain_reserved_name.cpp:3:5: error [cppl-syntax]: '\$Z' is how C++L writes @Z for Clang, so a program cannot name it" \
    "domain_reserved_name.cpp:9:12: error [cppl-syntax]: '\$Z' is how C++L writes @Z for Clang, so a program cannot name it"

# SPEC: PROOF-008, PROOF-016
# What a written proof over ranged parameters cannot do: name a premise behind
# one its law writes, use evidence outside its parameter's type, suppose a
# premise whose operation is undefined, or rewrite an element at another index.
refuse collection_proofs_claims \
    "error [proof-failure]: 'nonempty' does not name the premise this goal supposes" \
    "error [proof-failure]: 'bounded' establishes the goal only under premises not proven here" \
    "error [proof-failure]: an operation in the goal of proof 'unchecked_division' is not shown to be defined here" \
    "note: what the goal states requires Eq<u1>(eq:u32(#0, 0:u32), 0:u1)" \
    "error [kernel-rejection]: proof 'another_index' does not establish what it claims"

# SPEC: CASE-007, INDUCT-004
# A collection is an opaque value: it has no cases, no components and no
# induction principle of its own.
refuse domain_collection_structure \
    "error [unsupported-semantics]: proof decomposition is not defined for '@Seq<int>'" \
    "error [unsupported-semantics]: proof decomposition is not defined for '@Map<@Z, int>'" \
    "error [proof-failure]: induction over 's' has no principle: its type '@Set<@N>' is not @N or an unsigned machine integer type"

# CXXTYPE-006: observing the same undefined lookup twice is not a proof.
refuse domain_sequence_unchecked_at "not proven"
refuse domain_map_unchecked_at "not proven"
refuse domain_collection_runtime "has no runtime representation"
refuse domain_refined_key "law 'bad' is not proven"
refuse indexed_collections "law 'wrong_key' is not proven" "law 'wrong_value' is not proven" \
    "law 'wrong_set' is not proven" "law 'outside' is not proven" "law 'wrong_eq' is not proven" \
    "law 'wrong_nested' is not proven" "law 'wrong_quantified' is not proven" "law 'wrong_exists' is not proven" \
    "law 'wrong_namespace' is not proven" "law 'wrong_bound_key' is not proven" "law 'wrong_bound_value' is not proven" \
    "law 'wrong_bound_eq' is not proven" "law 'shadowed' is not proven" "law 'wrong_bound_exists' is not proven"
# SPEC: CXXTYPE-016
# Containment one way, equality of a prefix and equality of the keys alone are
# not equality, and a sequence is read at another index.
refuse collection_laws_claims \
    "law 'subset_is_equal' is not proven" \
    "law 'prefix_is_equal' is not proven" \
    "law 'same_keys_are_equal' is not proven" \
    "law 'another_index' is not proven" \
    "law 'unseen_boundary' is not proven" \
    "law 'any_present_keys_agree' is not proven" \
    "law 'length_identifies_sequence' is not proven"
refuse domain_refined_value "law 'bad' is not proven"

echo 'every use of a mathematical domain past its boundary is refused'
