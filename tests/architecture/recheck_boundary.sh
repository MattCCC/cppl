#!/usr/bin/env bash
# The rechecker trusts the kernel and the independent resource checker, and
# nothing else of the compiler (TRUST.md "Independent rechecking", 15.1). What
# it includes and what it links are the kernel, the resource checker and its
# reviewed library models, the evidence and certificate formats and the digest
# that binds one to the other:
# never the front end, the Clang bridge, elaboration, obligations or automation
# that produced what it checks.
set -euo pipefail

ROOT="$1"
RECHECK="$2"

# 1. Its sources, and the formats', include only the kernel's and the resource
#    checker's headers, the formats' own, the digest and the standard library.
sources=("$ROOT"/tools/cppl-recheck/*.cpp
    "$ROOT"/compiler/artifact/include/cppl/artifact/evidence.hpp
    "$ROOT"/compiler/artifact/include/cppl/artifact/certificate.hpp
    "$ROOT"/compiler/artifact/include/cppl/artifact/collection_terms.hpp
    "$ROOT"/compiler/artifact/src/evidence_*.cpp
    "$ROOT"/compiler/artifact/src/evidence_*.hpp
    "$ROOT"/compiler/artifact/src/certificate_*.cpp
    "$ROOT"/compiler/artifact/src/certificate_*.hpp)
allowed='cppl/kernel/[a-z_]+\.hpp|cppl/resource/(models/)?[a-z_]+\.hpp'
allowed+='|cppl/artifact/(evidence|certificate|collection_terms)\.hpp'
allowed+='|cppl/source/digest\.hpp|(evidence|certificate)_(names|reader|writer)\.hpp'
# The private parts of the evidence reader belong to the format and are checked
# by the same evidence_*.hpp glob above, including every dependency.
allowed+='|evidence_quantifiers\.hpp|evidence_definitions\.hpp'
allowed+='|evidence_schema_reader\.hpp|evidence_schema_types\.hpp'
allowed+='|evidence_reads\.hpp|evidence_terminal\.hpp|evidence_collection_terms\.hpp'
foreign=$(grep -hoE '#include[[:space:]]+"[^"]+"' "${sources[@]}" | grep -vE "\"($allowed)\"" || true)
# Derived operations construct obligations and resume arithmetic queries.
# They share the kernel namespace but belong only on the producer side.
if grep -nE '#include[[:space:]]+[<"]cppl/kernel/(derived|arithmetic_prefix)\.hpp[>"]' "${sources[@]}"; then
    echo "the rechecker includes a producer-only kernel header" >&2
    exit 1
fi
if [ -n "$foreign" ]; then
    echo "the rechecker includes headers outside the kernel, the resource checker and the formats:" >&2
    echo "$foreign" >&2
    exit 1
fi

# 2. The built tool defines the kernel's check and the resource checker's, and
#    no symbol of any other CPPL component but the digest. The digest's own
#    are named one by one: its types, its round constants, the processor's
#    SHA-256 instructions where it uses them, and the switch its test turns
#    them off with (digest.hpp).
symbols=$(nm -C --defined-only "$RECHECK")
if grep -Eq 'cppl::kernel::(ArithmeticPrefix::|(apply_family|expand_membership|lowering::open_membership|define_recursive)\()' <<< "$symbols"; then
    echo "the rechecker links a producer-only kernel operation" >&2
    exit 1
fi
if ! grep -q 'cppl::kernel::check(' <<< "$symbols"; then
    echo "the rechecker does not link the kernel's check" >&2
    exit 1
fi
if ! grep -q 'cppl::resource::check(' <<< "$symbols"; then
    echo "the rechecker does not link the resource checker" >&2
    exit 1
fi
others=$(grep -E 'cppl::' <<< "$symbols" |
    grep -vE 'cppl::(kernel|resource|artifact)::|cppl::source::(Digest::|Hasher::|hash_bytes\(|detail::compress_portably\(|\(anonymous namespace\)::(kRoundConstants|rotate_right\(|portable_only\(|has_sha256_instructions\(|compress_with_instructions\())' ||
    true)
if [ -n "$others" ]; then
    echo "the rechecker links CPPL components other than the kernel, the resource checker and the formats:" >&2
    echo "$others" | head -n 20 >&2
    exit 1
fi

echo "the rechecker depends on nothing but the kernel, the resource checker, the formats, the digest and the standard library"
