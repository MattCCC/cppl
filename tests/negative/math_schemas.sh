#!/usr/bin/env bash
# SPEC: SCHEMA-001 SCHEMA-002 SCHEMA-005 SCHEMA-007 SCHEMA-015 SCHEMA-016
# SCHEMA-018 SCHEMA-021 SCHEMA-023 SCHEMA-026 SCHEMA-027 SCHEMA-029
# SPEC: FORALL-003
set -euo pipefail
cppl=$1
fixtures=$(cd "$2/negative/math_schemas" && pwd)
mkdir -p "$3"
cd "$(mktemp -d "$3/math-syntax.XXXXXXXX")"

reject() {
    local reason=$1
    cat > bad.cpp
    if "$cppl" -std=c++20 -c bad.cpp -o bad.o --cppl-emit-evidence=bad.ev > log 2>&1; then
        cat bad.cpp >&2
        exit 1
    fi
    grep -F 'error [' log | grep -F -- "$reason" || { cat log >&2; exit 1; }
    test ! -e bad.o
    test ! -s bad.ev
}

reject "expected an identifier before 'as'" <<'CPP'
law keyword(@Type A,A as) proves(as==as);
CPP
grep -Fq 'bad.cpp:1:23: error [cppl-syntax]' log
reject "expected an identifier before 'proves'" <<'CPP'
law keyword(@Type T,T x) expects(proves : x==x) proves(x==x);
CPP
reject "expected an identifier before 'law'" <<'CPP'
law alias(@Type T,T x,T y) expects(law : x==y) proves(x==y);
CPP
reject "expected an identifier before 'match'" <<'CPP'
@structure S(@Type T) { T match; }
law test(@Type T,@Instance<S<T>> d) proves(true);
CPP
reject "expected an identifier before 'true'" <<'CPP'
@inductive List { Nil; Cons(List); }
law test(List t) proves(match(t){Nil=>true,Cons(true)=>true});
CPP
reject 'ambiguous intrinsic' <<'CPP'
law ambiguous(@Type A,@Fn<A,A> size,A x) proves(size(x)==size(x));
CPP
reject 'cppl-syntax' <<'CPP'
law mismatch(@Level u,@Type<u> T,@Family<@Type> F,F(T) x) proves(x==x);
CPP
reject 'cppl-syntax' <<'CPP'
law binder(@Type T,T x) proves(forall(T x){x==x});
CPP
reject 'cppl-syntax' <<'CPP'
law wrong(@Type A,A a,A b,A c) proves(a==b==c);
CPP
reject 'cppl-syntax' <<'CPP'
law partial(@Type A,@Fn<A,A,A> op,A a) proves(op(a)==op(a));
CPP
reject 'cppl-syntax' <<'CPP'
law product(@Type T,T x) proves(x + x * x == x);
CPP
reject 'kernel-rejection' <<'CPP'
law grouping(@Prop P,@Prop Q) proves((P ==> Q ==> P) ==> ((P ==> Q) ==> P));
CPP
# SCHEMA-034 SCHEMA-035. Concrete operations still owe definedness.
reject 'kernel-rejection' <<'CPP'
law empty(@Seq<@Seq<@Z>> s) proves(size(at(s,size(s)))==size(at(s,size(s))));
CPP
reject 'kernel-rejection' <<'CPP'
law partial(@Z a,@Z b) proves(a % b == a % b);
CPP
reject 'kernel-rejection' <<'CPP'
law grouped(@Z a,@Z b,@Z c) proves(a - b - c == a - (b - c));
CPP
# FORALL-003: `==>` and `<==>` are the only connectives; `->` is no token of
# a mathematical unit, so `-` meets a `>` where an operand must start, and
# the error stands at that `>`, inside the C++ token `->`.
reject "mathematical declaration 'imp': expected name before '>'" <<'CPP'
law imp(@Prop P, @Prop Q) proves((P ==> Q) -> (P ==> Q));
CPP
grep -Fq 'bad.cpp:1:45: error [cppl-syntax]' log
reject "mathematical declaration 'same': expected name before '>'" <<'CPP'
law same(@Prop P, @Prop Q) expects(P <==> Q, Q <-> P) proves(P ==> Q);
CPP
grep -Fq 'bad.cpp:1:50: error [cppl-syntax]' log

# GRAMMAR.md 3.1, one production at a time. Each unit written out under
# fixtures/negative/math_schemas is a unit the compiler accepts with one
# production violated; its first lines name the production and the accepted
# form. It is refused for that alone.
#
# refuse NAME DIAGNOSTIC...: the unit NAME.cpp is refused with exactly the
# errors among the DIAGNOSTICs, each printed once, and writes no object and no
# evidence. A DIAGNOSTIC is what the compiler prints after the file name, from
# the line and column on: `3:11: error [cppl-syntax]: ...`, or `3:1: note: ...`
# for the note under an error. One that starts at `error [` or `note:` leaves
# the position out. The compiler may say more after the text given here, such
# as the rule it applies.
refuse() {
    local name=$1 expected printed found errors=0
    shift
    cp "$fixtures/$name.cpp" .
    echo "$name" >> refused
    if "$cppl" -std=c++20 -c "$name.cpp" -o "$name.o" --cppl-emit-evidence="$name.ev" > "$name.log" 2>&1; then
        echo "$name was accepted" >&2
        exit 1
    fi
    for expected in "$@"; do
        found=0
        while IFS= read -r printed; do
            printed=${printed#  }
            if [[ $printed != "$name.cpp:"* ]]; then
                continue
            fi
            printed=${printed#"$name.cpp:"}
            if [[ $expected != [0-9]* ]]; then
                printed=${printed#*: }
            fi
            if [[ $printed == "$expected"* ]]; then
                found=$((found + 1))
            fi
        done < "$name.log"
        if [ "$found" -ne 1 ]; then
            echo "$name: expected once: $expected" >&2
            cat "$name.log" >&2
            exit 1
        fi
        if [[ $expected == "error ["* || ${expected#*: } == "error ["* ]]; then
            errors=$((errors + 1))
        fi
    done
    if [ "$(grep -c ': error \[' "$name.log")" -ne "$errors" ]; then
        echo "$name: expected $errors error(s)" >&2
        cat "$name.log" >&2
        exit 1
    fi
    test ! -e "$name.o"
    test ! -s "$name.ev"
}

m="error [cppl-syntax]: mathematical declaration"

# unit, params, constructor.
refuse unit_joined_declaration "3:17: $m 'twice': expected a stand-alone mathematical declaration"
refuse params_missing "3:11: $m 'zero': expected '(' before ':'"
refuse constructor_two_fields "3:34: $m 'Tree': expected ')' before ','"

# type-keyword: `@Seq`, `@Map`, `@Fn`, `@Sized`, `@Fin`, `@Subtype`, `@Sigma`
# and `@Pi`, each with a part missing or of the wrong kind.
refuse type_seq_without_element "2:28: $m 'sequence': expected '<' before 's'"
refuse type_map_without_value "3:27: $m 'keyed': expected ',' before '>'"
refuse type_fn_without_result "3:27: $m 'applied': expected ',' before '>'"
refuse type_sized_without_length "3:26: $m 'sized': expected ',' before '>'"
refuse type_fin_without_bound "2:23: $m 'finite': expected name before '>'"
refuse type_subtype_without_predicate "3:28: $m 'refined': expected '{' before 'q'"
refuse type_sigma_two_binders "3:5: $m 'paired': expected one domain binder at '@Sigma'"
refuse type_pi_result_expression "3:40: $m 'mapped': expected '}' before '+'"

# index, type-arg, arg.
refuse index_relation "3:26: $m 'indexed': expected '>' before '=='"
refuse type_arg_relation "4:35: $m 'held': expected '>' before '=='"
refuse arg_missing "2:58: $m 'applied': expected name before ')'"

# expr (the choice), disjunction, conjunction, comparison, unary. Relations do
# not chain: `a < b < c` is grammatical and fails typing.
refuse conditional_without_else "2:51: $m 'choice': expected ':' before ')'"
refuse disjunction_without_operand "2:59: $m 'either': expected name before ')'"
refuse conjunction_without_operand "2:64: $m 'both': expected name before ')'"
refuse comparison_without_operand "2:41: $m 'bounded': expected name before ')'"
refuse comparison_chain "3:5: $m 'chain': expected equal numeric domains at 'chain'"
refuse unary_plus "2:36: $m 'negated': expected name before '+'"

# postfix, receiver.
refuse postfix_empty_index "3:65: $m 'first': expected an index before ']'"
refuse postfix_member_without_name "4:51: $m 'held': expected name before '=='"
refuse receiver_literal "2:40: $m 'literal': expected ')' before '['"
refuse receiver_conversion "3:43: $m 'converted': expected ')' before '.'"

# atom: lambda, family, match. The Law that reads the refused definition
# `flip` is not reported.
refuse lambda_without_braces "4:67: $m 'atoms': expected '{' before 'f'"
refuse lambda_without_binder "4:5: $m 'atoms': empty mathematical binding list at 'lambda'"
refuse family_expression_body "4:67: $m 'families': expected '}' before '+'"
refuse match_without_arm "4:41: $m 'flip': expected name before '}'"

# concrete-unit, concrete-law, formula.
refuse concrete_unit_block_law \
    "4:5: error [unsupported-semantics]: law 'local' is declared outside namespace scope and class scope" \
    "4:5: note: Laws and proofs stand at namespace scope, or directly in a class declared there (GRAMMAR.md 36)"
refuse concrete_law_without_conclusion \
    "3:1: error [cppl-syntax]: law 'ordered' states no proposition" \
    "3:1: note: a law requires exactly one proves clause"
refuse concrete_law_premise_after_conclusion \
    "3:48: error [cppl-syntax]: 'expects' must precede the conclusion clause (the order is every 'expects', then 'invariant', then every 'ensures' or the 'proves', then 'decreases') (SPEC.md CONTRACT-003, CONTRACT-024)"
refuse formula_empty "3:41: error [cppl-syntax]: 'proves' requires an expression"
refuse formula_chain \
    "3:69: error [unsupported-semantics]: law 'chain' cannot be given formal meaning: there is no implicit conversion between a machine integer and a mathematical domain; write @Z(x) or @N(x) (SPEC.md 19.1)"

# carrier, sequence-element, scalar. A Law that names a premise is checked as
# a mathematical declaration, which refuses a set of sequences, a map to
# sequences and a sequence of sets; without a named premise the same
# parameters are mathematical domains of GRAMMAR.md 20. A reference is an
# element in neither reading (the compiler gives that error the same column
# in every Law, so its position is not checked), and the scalars are closed
# (SPEC.md CXXTYPE-005).
refuse carrier_set_of_sequences "3:5: $m 'same': invalid collection element at 'same'"
refuse carrier_map_value_sequence "3:5: $m 'keyed': invalid map value at 'keyed'"
refuse sequence_element_set "3:5: $m 'nested': invalid collection element at 'nested'"
refuse sequence_element_reference \
    "error [unsupported-semantics]: law 'listed' has a parameter of type '@Seq<@Z &>', which is not modeled" \
    "note: a collection element cannot be a reference (SPEC.md CXXTYPE-005)"
refuse scalar_unknown_domain \
    "2:14: error [cppl-syntax]: '@Q' is not a C++L mathematical domain: the domains are @N, @Z, @Seq, @Set and @Map (SPEC.md CXXTYPE-005)" \
    "2:14: note: write the complete mathematical domain name immediately after '@'"

# SCHEMA-018. Accepted units with one declaration more, which no Law reaches.
# That is the reason given, at the declaration itself: also where only a typed
# Law could state its type, and where every Law of the unit is read as C++. Of
# two such declarations it is the one that no other names.
unused="unused declaration (SCHEMA-018)"
refuse unused_pair_result "4:1: $m 'whole': $unused at 'whole'"
refuse unused_after_use "5:1: $m 'fourfold': $unused at 'fourfold'"
refuse unused_inductive "4:1: $m 'Light': $unused at 'Light'"
refuse unused_beside_concrete_law "4:1: $m 'twice': $unused at 'twice'"
refuse unused_quotient_beside_concrete_law "4:1: $m 'Level': $unused at 'Level'"

# Every unit written out for this suite is one of the cases above.
for unit in "$fixtures"/*.cpp; do
    basename "$unit" .cpp
done | sort > written
if ! sort refused | diff written - > unlisted; then
    echo "the units under $fixtures and the cases above differ:" >&2
    cat unlisted >&2
    exit 1
fi
echo "$(wc -l < refused | tr -d ' ') written-out units, each refused for the one production it violates"
