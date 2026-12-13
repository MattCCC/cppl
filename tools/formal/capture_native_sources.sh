#!/usr/bin/env bash
# Capture only raw source lines, with the formal checks living in Coq.
# No C++ parser or trusted semantic translator is implemented in shell.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/native_source_lib.sh"
[[ $# == 3 ]] || { echo "usage: $0 {source|storage|layout|builder|certificate|substitution|frames|typing|probe} ROOT OUTPUT" >&2; exit 2; }
mode=$1
root=$(cd "$2" && pwd)
output=$3
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

pin() {
    native_pin "$root" "$1"
    native_ascii "$root/$1"
}
# Ranges are zero-based, end-exclusive, matching the Gallina source positions.
slice() { sed -n "$(($2+1)),${3}p" "$root/$1"; }
whole() { native_coq_list "$1" "$root/$2"; }
fragment() {
    slice "$2" "$3" "$4" > "$work/fragment"
    [[ $(wc -l < "$work/fragment") -eq $(($4-$3)) ]]
    native_coq_list "$1" "$work/fragment"
}

case $mode in
    source)
        pin kernel/src/types.cpp; pin kernel/include/cppl/kernel/types.hpp
        template=NativeSourceInput.v.in ;;
    storage)
        pin kernel/include/cppl/kernel/box.hpp; pin kernel/src/proposition.cpp
        template=NativeStorageInput.v.in ;;
    layout)
        for name in types term proposition proof; do pin "kernel/include/cppl/kernel/$name.hpp"; done
        pin kernel/src/proof.cpp
        template=NativeLayoutInput.v.in ;;
    substitution)
        for path in kernel/src/substitution.cpp kernel/include/cppl/kernel/{substitution,term,proposition,types,box}.hpp; do pin "$path"; done
        template=NativeSubstitutionInput.v.in ;;
    frames)
        for path in kernel/src/check.cpp kernel/include/cppl/kernel/{check,context,proof,proposition,types,term,box,substitution}.hpp; do pin "$path"; done
        template=NativeCheckerFrameInput.v.in ;;
    typing)
        for path in kernel/src/{context,float_terms,term}.cpp kernel/include/cppl/kernel/{context,term,types,floating}.hpp; do pin "$path"; done
        template=NativeTypingInput.v.in ;;
    certificate)
        for path in kernel/src/{certificate.cpp,linear.cpp,linear_arithmetic.hpp} kernel/include/cppl/kernel/{types,proof,context,linear}.hpp; do pin "$path"; done
        template=NativeCertificateInput.v.in ;;
    builder|probe)
        for path in kernel/src/{linear.cpp,linear_arithmetic.hpp,types.cpp} kernel/include/cppl/kernel/types.hpp kernel/include/cppl/kernel/linear.hpp; do pin "$path"; done
        template=NativeBuilderInput.v.in ;;
    *) native_error "unknown mode: $mode"; exit 2 ;;
esac

if [[ $mode == probe ]]; then
    # Change one access specifier in a disposable test copy, never the source.
    awk '
        /^class Builder \{/ {inside=1; builders++}
        inside && /^};$/ {inside=0; ends++}
        inside && /^  private:$/ {$0="  public:"; edits++}
        {print}
        END {if(builders!=1 || ends!=1 || edits!=1) exit 1}
    ' "$root/kernel/src/linear.cpp" > "$work/output"
else
    while IFS= read -r line; do
        case $line in
            @@cpp_source@@) whole cpp_source kernel/src/types.cpp ;;
            @@header_source@@) whole header_source kernel/include/cppl/kernel/types.hpp ;;
            @@box_input@@) whole box_input kernel/include/cppl/kernel/box.hpp ;;
            @@predicate_input_file@@) whole predicate_input_file kernel/src/proposition.cpp ;;
            @@layout_types@@) whole layout_types kernel/include/cppl/kernel/types.hpp ;;
            @@layout_terms@@) whole layout_terms kernel/include/cppl/kernel/term.hpp ;;
            @@layout_props@@) whole layout_props kernel/include/cppl/kernel/proposition.hpp ;;
            @@layout_proofs@@) whole layout_proofs kernel/include/cppl/kernel/proof.hpp ;;
            @@premise_file@@) whole premise_file kernel/src/proof.cpp ;;
            @@substitution_source@@) whole substitution_source kernel/src/substitution.cpp ;;
            @@substitution_header_source@@) whole substitution_header_source kernel/include/cppl/kernel/substitution.hpp ;;
            @@frame_conditional_motive@@) fragment frame_conditional_motive kernel/src/check.cpp 166 171 ;;
            @@frame_equality_motive@@) fragment frame_equality_motive kernel/src/check.cpp 394 400 ;;
            @@frame_universal_body@@) fragment frame_universal_body kernel/src/check.cpp 548 553 ;;
            @@frame_implication_body@@) fragment frame_implication_body kernel/src/check.cpp 569 574 ;;
            @@frame_hypothesis_read@@) fragment frame_hypothesis_read kernel/src/check.cpp 420 440 ;;
            @@acceptance_tail@@) fragment acceptance_tail kernel/src/check.cpp 684 688 ;;
            @@acceptance_constructor@@)
                grep -F "    explicit Acceptance(" "$root/kernel/include/cppl/kernel/check.hpp" > "$work/fragment"
                [[ $(wc -l < "$work/fragment") -eq 1 ]]
                native_coq_list acceptance_constructor "$work/fragment" ;;
            @@typing_source@@) fragment captured_typing kernel/src/context.cpp 22 203 ;;
            @@admission_source@@) fragment captured_admission kernel/src/context.cpp 397 447 ;;
            @@float_type_source@@) fragment captured_float_type kernel/src/float_terms.cpp 125 192 ;;
            @@term_dispatch_source@@) fragment captured_term_dispatch kernel/src/term.cpp 12 182 ;;
            @@normalization_source@@) fragment captured_normalization kernel/src/context.cpp 203 329 ;;
            @@normalization_entry@@) fragment captured_normalization_entry kernel/src/context.cpp 447 455 ;;
            @@captured_certificate_class@@) fragment captured_certificate_class kernel/src/certificate.cpp 24 139 ;;
            @@captured_certificate_entry@@) fragment captured_certificate_entry kernel/src/certificate.cpp 142 147 ;;
            @@captured_certificate_support@@)
                {
                    slice kernel/src/linear.cpp 26 33
                    slice kernel/include/cppl/kernel/types.hpp 21 23
                    slice kernel/include/cppl/kernel/proof.hpp 289 321
                    slice kernel/include/cppl/kernel/context.hpp 76 88
                    slice kernel/include/cppl/kernel/linear.hpp 20 54
                } > "$work/support"
                native_coq_list captured_certificate_support "$work/support" ;;
            @@captured_builder_scaled@@) fragment captured_builder_scaled kernel/src/linear.cpp 731 747 ;;
            @@captured_builder_subtract@@) fragment captured_builder_subtract kernel/src/linear.cpp 820 836 ;;
            @@captured_builder_finish@@) fragment captured_builder_finish kernel/src/linear.cpp 837 850 ;;
            @@captured_builder_linear@@) fragment captured_builder_linear kernel/src/linear.cpp 808 815 ;;
            @@captured_builder_static_range@@) fragment captured_builder_static_range kernel/src/linear.cpp 477 510 ;;
            @@captured_allocation_0@@) fragment captured_allocation_0 kernel/src/linear.cpp 311 315 ;;
            @@captured_allocation_1@@) fragment captured_allocation_1 kernel/src/linear.cpp 370 374 ;;
            @@captured_allocation_2@@) fragment captured_allocation_2 kernel/src/linear.cpp 564 568 ;;
            @@captured_allocation_3@@) fragment captured_allocation_3 kernel/src/linear.cpp 584 588 ;;
            @@captured_builder_support@@)
                {
                    for bounds in '41 44' '26 29' '30 33' '47 50' '56 59' '60 63' '64 67' '97 101' '852 862'; do
                        read -r a b <<< "$bounds"; slice kernel/src/linear.cpp "$a" "$b"
                    done
                    slice kernel/include/cppl/kernel/types.hpp 21 23
                    slice kernel/include/cppl/kernel/types.hpp 38 44
                    slice kernel/include/cppl/kernel/linear.hpp 20 26
                    slice kernel/include/cppl/kernel/linear.hpp 27 45
                    slice kernel/include/cppl/kernel/linear.hpp 49 54
                    slice kernel/src/types.cpp 67 70
                    slice kernel/include/cppl/kernel/types.hpp 10 11
                    slice kernel/include/cppl/kernel/types.hpp 48 49
                } > "$work/support"
                native_coq_list captured_builder_support "$work/support" ;;
            @@*) native_error "unknown template marker: $line"; exit 1 ;;
            *) printf '%s\n' "$line" ;;
        esac
    done < "$native_tools/$template" > "$work/output"
fi
# Do not leave a partially generated proof file on failure.
cp "$work/output" "$output"
