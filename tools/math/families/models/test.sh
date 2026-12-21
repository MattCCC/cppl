#!/usr/bin/env bash
# Test only the checked D1 inputs. Mutations never enter a scan or release.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
math=$(realpath -e "$here/../..")
input=$(realpath -e "${1:?environment directory}")
roles=$(realpath -e "${2:?roles directory}")
mkdir "${3:?new work directory}"
work=$(realpath -e "$3")
awk '$2=="math-public.ir"' "$math/environments.sha256" | (cd "$input" && sha256sum -c -)
awk '$2=="lean.roles"' "$math/ports/roles.sha256" | (cd "$roles" && sha256sum -c -)
grep -aE '^D1[[:space:]]lean[[:space:]](Vector|Multiset)\.' "$input/math-public.ir" > "$work/records"
test "$(wc -l < "$work/records")" = 2718
grep -E '^(Vector|Multiset)\.' "$roles/lean.roles" > "$work/roles"
predicates='(List\.|Set\.|decide_|Lean\.Omega\.ite_|Fin\.|Function\.|le_|lt_|ge_|gt_|inf_|sup_|bddAbove_|covBy_|isGLB_|isUpperSet_|Maximal\.|Monotone\.|StrictAnti\.|StrictMonoOn\.|AntisymmRel\.|IsChain\.|IsAntichain\.|Symmetric\.|directedOn_|LT\.lt\.|Equivalence\.|IsTrans\.|instIs|Std\.le_)'
grep -aE "^D1[[:space:]]lean[[:space:]]$predicates" "$input/math-public.ir" > "$work/sets"
grep -E "^$predicates" "$roles/lean.roles" > "$work/set-roles"
cmake -S "$here" -B "$work/build" -G Ninja -DCMAKE_BUILD_TYPE=Debug
cmake --build "$work/build" --parallel 3
bash "$math/../../tests/support/bounded.sh" "$work/build/collection-tests" "$work/records" "$work/roles" "$work/sets" "$work/set-roles"
