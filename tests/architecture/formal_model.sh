#!/usr/bin/env bash
# TRUST.md TCB-META-001, TCB-META-002
#
# The mechanized model (formal/rocq, docs/KERNEL.md 17) states one version of the
# core. A change to the kernel's term formers, primitives, evidence formers or
# float or integer lemma rows, or to the core version, has to change the model
# too, or this fails: a model of another core proves nothing about this one.
#
# usage: formal_model.sh <source root>
set -euo pipefail

ROOT="$1"
KERNEL="$ROOT/kernel/include/cppl/kernel"
MODEL="$ROOT/formal/rocq"

fail() {
    echo "$1" >&2
    exit 1
}

kernel_core=$(sed -n 's/.*kFormalCoreVersion = "\([^"]*\)".*/\1/p' "$KERNEL/version.hpp")
model_core=$(sed -n 's/^Definition core_version : string := "\([^"]*\)"\.$/\1/p' "$MODEL/Syntax.v")
[[ -n "$kernel_core" ]] || fail "no kFormalCoreVersion in version.hpp"
[[ "$kernel_core" == "$model_core" ]] ||
    fail "the model states core '$model_core' and the kernel implements '$kernel_core'"

# The variant sizes the kernel pins with static_assert.
kernel_terms=$(sed -n 's/.*variant_size_v<decltype(Term::node)> == \([0-9]*\).*/\1/p' "$KERNEL/term.hpp")
kernel_proofs=$(sed -n 's/.*variant_size_v<decltype(ProofTerm::node)> == \([0-9]*\).*/\1/p' "$KERNEL/proof.hpp")

# The members of one of the kernel's enumerations.
members() {
    awk -v header="enum class $2" 'index($0, header) == 1 { inside = 1; next } inside && /^};/ { exit } inside' "$1" |
        sed 's,//.*,,' | tr ',' '\n' | { grep -cE '^[[:space:]]*[A-Z][A-Za-z]*[[:space:]]*$' || true; }
}

# The integer and the float primitive operations.
kernel_ops=$(members "$KERNEL/term.hpp" PrimOp)
kernel_fops=$(members "$KERNEL/term.hpp" FloatOp)

# Constructors of an inductive type in the model: the '|' lines after its header,
# up to the terminating '.'.
constructors() {
    awk -v header="$2" '
        index($0, header) == 1 { inside = 1; next }
        inside && /^\|/ { count++ }
        inside && /\.[[:space:]]*(\(\*.*)?$/ { print count; exit }
    ' "$1"
}

model_terms=$(constructors "$MODEL/Syntax.v" "Inductive term : Type :=")
model_proofs=$(constructors "$MODEL/Checker.v" "Inductive evid : Type :=")
# The constant constructors of an enumeration in the model.
model_members() {
    awk -v header="Inductive $2 : Type :=" 'index($0, header) == 1 { inside = 1; next } inside { print } inside && /\.$/ { exit }' "$1" |
        tr '|' '\n' | { grep -cE '^[[:space:]]*[A-Z][A-Za-z]*[[:space:]]*\.?[[:space:]]*$' || true; }
}

model_ops=$(model_members "$MODEL/Syntax.v" op)
model_fops=$(model_members "$MODEL/Syntax.v" fop)

# The rows of the float lemma table: every row is below the count.
kernel_rows=$(sed -n 's/.*kFloatRows = \([0-9]*\);.*/\1/p' "$KERNEL/floating.hpp")
model_rows=$(sed -n 's/^Definition float_rows : nat := \([0-9]*\)\.$/\1/p' "$MODEL/FloatFacts.v")
[[ -n "$kernel_rows" && -n "$model_rows" ]] || fail "no float lemma row count in floating.hpp or FloatFacts.v"

# The rows of the integer lemma table (RFC 0033), the same way.
kernel_int_rows=$(sed -n 's/.*kIntRows = \([0-9]*\);.*/\1/p' "$KERNEL/integer_facts.hpp")
model_int_rows=$(sed -n 's/^Definition int_rows : nat := \([0-9]*\)\.$/\1/p' "$MODEL/IntFacts.v")
[[ -n "$kernel_int_rows" && -n "$model_int_rows" ]] || fail "no integer lemma row count in integer_facts.hpp or IntFacts.v"

[[ "$kernel_terms" == "$model_terms" ]] ||
    fail "the kernel has $kernel_terms term formers and the model $model_terms"
[[ "$kernel_proofs" == "$model_proofs" ]] ||
    fail "the kernel has $kernel_proofs evidence formers and the model $model_proofs"
[[ "$kernel_ops" == "$model_ops" ]] ||
    fail "the kernel has $kernel_ops primitives and the model $model_ops"
[[ "$kernel_fops" == "$model_fops" ]] ||
    fail "the kernel has $kernel_fops float primitives and the model $model_fops"
[[ "$kernel_rows" == "$model_rows" ]] ||
    fail "the kernel has $kernel_rows float lemma rows and the model $model_rows"
[[ "$kernel_int_rows" == "$model_int_rows" ]] ||
    fail "the kernel has $kernel_int_rows integer lemma rows and the model $model_int_rows"

# The resource calculus (RFC 0031, SPEC.md 32.7): its version, and one
# constructor of the model per operation, ghost step, edge kind, object state
# and release form of resource/include/cppl/resource.
RESOURCE="$ROOT/resource/include/cppl/resource"
resource_calculus=$(sed -n 's/.*kResourceCalculusVersion = "\([^"]*\)".*/\1/p' "$RESOURCE/version.hpp")
model_calculus=$(sed -n 's/^Definition calculus_version : string := "\([^"]*\)"\.$/\1/p' "$MODEL/Resource.v")
[[ -n "$resource_calculus" ]] || fail "no kResourceCalculusVersion in resource/version.hpp"
[[ "$resource_calculus" == "$model_calculus" ]] ||
    fail "the model states resource calculus '$model_calculus' and the checker implements '$resource_calculus'"
resource_operations=$(sed -n 's/.*variant_size_v<Operation> == \([0-9]*\).*/\1/p' "$RESOURCE/program.hpp")
resource_ghosts=$(sed -n 's/.*variant_size_v<GhostStep> == \([0-9]*\).*/\1/p' "$RESOURCE/certificate.hpp")
model_operations=$(constructors "$MODEL/Resource.v" "Inductive operation : Type :=")
model_ghosts=$(constructors "$MODEL/Resource.v" "Inductive ghost : Type :=")
[[ -n "$resource_operations" && "$resource_operations" == "$model_operations" ]] ||
    fail "the checker has $resource_operations resource operations and the model $model_operations"
[[ -n "$resource_ghosts" && "$resource_ghosts" == "$model_ghosts" ]] ||
    fail "the checker has $resource_ghosts ghost steps and the model $model_ghosts"
for pair in "EdgeKind:edge_kind" "ObjectState:ostate" "ReleaseForm:rform" "StorageKind:storage"; do
    cxx=$(members "$RESOURCE/state.hpp" "${pair%%:*}")
    [[ "$cxx" != 0 ]] || cxx=$(members "$RESOURCE/program.hpp" "${pair%%:*}")
    coq=$(awk -v header="Inductive ${pair#*:} : Type :=" 'index($0, header) == 1 { sub(/.*:=/, ""); print; exit }' "$MODEL/Resource.v" |
        tr '|' '\n' | { grep -cE '^[[:space:]]*[A-Z][A-Za-z]*[[:space:]]*\.?[[:space:]]*$' || true; })
    [[ "$cxx" != 0 && "$cxx" == "$coq" ]] || fail "the checker's ${pair%%:*} has $cxx members and the model's ${pair#*:} $coq"
done

echo "formal model states $model_core: $model_terms term formers, $model_ops primitives, $model_fops float primitives, $model_rows float lemma rows, $model_int_rows integer lemma rows, $model_proofs evidence formers; resource calculus $model_calculus: $model_operations operations, $model_ghosts ghost steps"
