#!/usr/bin/env bash
# SPEC: UNSAFE-003, UNSAFE-005, VERIFIED-042, VERIFIED-043, TUBOUND-003
# TRUST.md TCB-UNSAFE-002, TCB-UNSAFE-004
#
# A call of a verified function that runs an unsafe block changes what the block
# may: every place code outside the caller can write, and every object whose
# address unsafe code was left with, whichever way the call runs. A contract
# false by one is refused with a note that names the call and the block. What no
# unsafe code can reach keeps its value, and the accepted programs run.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"

# shellcheck source=../support/fixture_outcomes.sh
source "$(dirname "$0")/../support/fixture_outcomes.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/unsafe-reach.XXXXXX")

unmet() {
    printf '%s' "return path '$1 path $2' does not satisfy its contract"
}

# told <log> <place> <note>: the error at a place carries the note, which names
# a file by its name alone here.
told() {
    if ! sed -E 's#(^| )[^ ]*/([a-z_]+\.cpp)#\1\2#g' "$run/$1.log" | grep -F -- "$2: note: " | { grep -qF -- "$3" && cat > /dev/null; }; then
        echo "$1 has no note at $2: $3" >&2
        cat "$run/$1.log" >&2
        exit 1
    fi
}

accept unsafe_reach

refuse unsafe_reach/calls \
    114 "$(unmet in_a_statement 1)" 120 "$(unmet through_another_function 1)" 129 "$(unmet in_an_initializer 2)" \
    134 "$(unmet in_a_return 1)" 144 "$(unmet inside_an_expression 2)" 150 "$(unmet beside_a_read 1)" \
    157 "$(unmet in_a_condition 1)" 159 "$(unmet in_a_condition 2)" 164 "$(unmet in_a_selected_operand 1)" \
    177 "$(unmet in_the_condition_of_a_loop 1)" 177 "$(unmet in_the_condition_of_a_loop 2)" \
    188 "$(unmet in_the_body_of_a_loop 1)" 201 "$(unmet in_a_range 1)" 216 "$(unmet in_a_default_argument 2)" \
    225 "$(unmet in_a_constructor 2)" 233 "$(unmet Beside::Beside 1)" 241 "$(unmet in_a_destructor 1)" \
    250 "$(unmet at_the_end_of_a_block 1)" 258 "$(unmet in_the_destructor_of_a_member 1)" \
    266 "$(unmet in_an_operator 1)" 268 "$(unmet in_an_operator 2)" 276 "$(unmet in_a_conversion 1)" \
    278 "$(unmet in_a_conversion 2)" 284 "$(unmet in_a_template 1)" 291 "$(unmet in_a_closure 1)" \
    301 "$(unmet in_a_try_block 1)" 318 "$(unmet before_a_handler 2)" 320 "$(unmet before_a_handler 1)" \
    328 "$(unmet in_a_thrown_value 1)" 336 "$(unmet earlier_in_a_list 1)" 344 "$(unmet in_a_library_argument 1)" \
    350 "$(unmet in_an_index 1)" 366 "$(unmet after_another_call 1)" 381 "$(unmet between_two_reads 1)" \
    387 "$(unmet behind_a_cast 1)" 408 "$(unmet out_of_a_thrown_value 2)"

rules='(SPEC.md VERIFIED-042, TRUST.md TCB-UNSAFE-004)'
told "calls-${standards[0]}" calls.cpp:114:2 \
    "the call of 'tick' at calls.cpp:113 may change 'r': 'tick' holds the unsafe block at calls.cpp:17 $rules"
told "calls-${standards[0]}" calls.cpp:120:2 "the call of 'relay' at calls.cpp:119 may change 'r': 'relay' runs \
'tick', which holds the unsafe block at calls.cpp:17 $rules"
told "calls-${standards[0]}" calls.cpp:241:2 "the call of 'Exit::~Exit' at calls.cpp:"

unproven="law 'an_index element index' is not proven"
refuse unsafe_reach/places \
    49:5 "$(unmet a_reference 1)" 60:14 "$unproven" 70 "$(unmet Counter::own_member 1)" \
    76:9 "$(unmet Counter::constant_function 1)" 86:5 "$(unmet a_constant_member 1)" \
    94:5 "law 'elements element index' is not proven" 102:5 "$(unmet a_string 1)" 110:5 "$(unmet a_state 1)" \
    118:5 "$(unmet an_alternative 1)" 125:5 "this value is not shown to satisfy refinement type 'Small'" \
    125:5 "$(unmet a_refined_reference 1)" 134:5 "$(unmet behind_a_reference 1)" 143:14 "$(unmet a_class_parameter 1)" \
    152:30 "$(unmet a_moved_container 1)" 152:12 "$(unmet a_moved_container 2)" \
    160:12 "$(unmet an_optional_parameter 1)" 167:14 "$(unmet a_mutable_member 1)" \
    179:14 "$(unmet by_its_own_block 1)" 194:12 "$(unmet beside_an_unmodeled_member 1)" \
    215:14 "$(unmet an_object_handed_over 1)" 227:12 "$(unmet beside_a_name 1)"
told "places-${standards[0]}" places.cpp:70:6 "the call of 'tick' at places.cpp:69 may change 'this->value'"
told "places-${standards[0]}" places.cpp:179:14 "the unsafe block at places.cpp:"

refuse unsafe_reach/kept \
    99:12 "$(unmet by_reference 1)" 109:12 "$(unmet by_a_pointer 1)" 121:12 "$(unmet by_a_block 1)" \
    131:14 "$(unmet as_the_object 1)" 139:14 "$(unmet as_the_object_made 1)" \
    149:12 "$(unmet beside_what_was_handed 1)" 159:12 "$(unmet through_a_reference 1)" \
    169:12 "$(unmet by_a_capture 1)" \
    176:5 "loop invariant 'in_an_earlier_round loop at line 176 invariant 2' is not preserved by an iteration" \
    194:12 "$(unmet on_one_path 1)" 204:12 "$(unmet elements_of_a_constant 1)" 215:12 "$(unmet moved_on 1)" \
    226:14 "$(unmet returned 1)" 234:5 "$(unmet behind_a_destructor 1)" 242:5 "$(unmet read_by_a_constructor 1)" \
    264:16 "$(unmet before_an_exception 2)" 285:12 "$(unmet beside_a_handed_name 1)" \
    298:5 "law 'moved_over element index' is not proven" 298:12 "$(unmet moved_over 1)" \
    316:17 "$(unmet a_temporary_in_a_list 1)" \
    337:10 "call-site precondition for 'the_element_before -> Tail::~Tail' is not proven"

# A capability of the contract ends at the call as it does at a block.
owed() {
    printf '%s' "calling '$1' requires the memory capability its contract states of '$2', which no longer holds after" \
        " the call of '$3' at "
}
refuse unsafe_reach/capabilities \
    62:19 "reading 'p' requires 'readable(p)', which no longer holds after the call of 'release' at " \
    70:15 "writing through 'p' requires 'writable(p)', which no longer holds after the call of 'release' at " \
    78:19 "$(owed first_of p release)" 86:19 "$(owed value_of p release)" 95:19 "$(owed first_of p drop)" \
    102:19 "$(owed first_of p release)" 117:19 "$(owed Offset::from p release)" \
    126:19 "$(owed value_or_zero p release)" 134:19 "$(owed first_of p release)" \
    158:19 "$(owed first_of p release_or_throw)"

# Another unit's interface says whether a contract of it rests on a block.
units="$FIXTURES/unsafe_reach_units"
for standard in "${standards[0]}" "${standards[${#standards[@]} - 1]}"; do
    made="$run/units-$standard"
    mkdir "$made"
    imports=(--cppl-import-interface="$made/provider.cppli" --cppl-import-interface="$made/middle.cppli")
    if ! {
        "$CPPL" "-std=$standard" -c "$units/provider.cpp" -o "$made/provider.o" \
            --cppl-emit-interface="$made/provider.cppli" &&
            "$CPPL" "-std=$standard" -c "$units/middle.cpp" -o "$made/middle.o" "${imports[0]}" \
                --cppl-emit-interface="$made/middle.cppli" &&
            "$CPPL" "-std=$standard" "$units/client.cpp" "$made/provider.o" "$made/middle.o" "${imports[@]}" \
                -o "$made/client"
    } > "$made/accepted.log" 2>&1; then
        echo "the units were refused in $standard" >&2
        cat "$made/accepted.log" >&2
        exit 1
    fi
    "$made/client"

    status=0
    log="client-$standard"
    "$CPPL" "-std=$standard" -c "$FIXTURES/negative/unsafe_reach/client.cpp" -o "$made/refused.o" "${imports[@]}" \
        > "$run/$log.log" 2>&1 || status=$?
    if [ "$status" -ne 1 ] || [ -e "$made/refused.o" ] || [ "$(grep -c ': error \[' "$run/$log.log")" -ne 3 ]; then
        echo "the client was not refused as stated in $standard: status $status" >&2
        cat "$run/$log.log" >&2
        exit 1
    fi
    told "$log" client.cpp:14:2 "the call of 'poke' at client.cpp:13 may change 'r': 'poke' rests on the unsafe block \
at provider.cpp:10, as the interface of its unit records $rules"
    told "$log" client.cpp:20:2 "the call of 'outer' at client.cpp:19 may change 'r': 'outer' rests on"
    told "$log" client.cpp:28:14 "the call of 'outer' at client.cpp:26 may change 'p.first': 'outer' rests on"
done

# Views need C++20.
standards=(c++20 c++23 c++26)
accept unsafe_reach_views
refuse unsafe_reach/views \
    53:19 "reading an element of 's' requires 'readable(s)', which no longer holds after the call of 'tick' at " \
    62:19 "$(owed first_of s tick)" 71:19 "$(owed lowest s tick)" \
    81:19 "'s' views the storage of 'v', which may have been reallocated or ended by the call of 'tick' at " \
    97:12 "$(unmet kept_through_a_view 1)" 108:12 "$(unmet kept_through_a_view_held_in_a_local 1)"

echo "a call that runs an unsafe block changes what the block may: ok"
