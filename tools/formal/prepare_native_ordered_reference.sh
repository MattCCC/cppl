#!/usr/bin/env bash
# Test-only reference: same arithmetic algorithms, standard ordered storage.
# The production symbols and translation unit are not replaced in the build.
set -euo pipefail
[[ $# == 3 && ( $1 == builder || $1 == certificate ) ]] || { echo 'usage: prepare_native_ordered_reference.sh builder|certificate INPUT OUTPUT' >&2; exit 2; }
inputs=("$2")
if [[ $1 == builder ]]; then
    inputs=("$(dirname "$2")/../include/cppl/kernel/linear_builder.hpp" "$2")
fi
awk -v mode="$1" '
  mode == "builder" && $0 == "#pragma once" {guards++; next}
  mode == "builder" && $0 == "#include \"cppl/kernel/linear_builder.hpp\"" {headers++; next}
  mode == "builder" && $0 == "namespace detail {" {inside=1; starts++; next}
  mode == "builder" && inside && $0 == "} // namespace detail" {inside=0; ends++; next}
  inside {next}
  $0 == "#include \"cppl/kernel/ordered_table.hpp\"" {$0="#include <map>"; includes++}
  {tables += gsub(/detail::OrderedTable</,"std::map<")}
  mode == "builder" && /^std::expected<ArithmeticSystem, CoreError> arithmetic_system\(/ {sub(/arithmetic_system\(/,"arithmetic_system_reference("); entries++}
  mode == "certificate" && /^std::expected<void, std::string> refutes\(/ {sub(/refutes\(/,"refutes_reference("); entries++}
  {print}
  END {
    if(includes!=1 || entries!=1 || (mode=="builder" && (guards!=1 || headers!=1 || tables!=5 || starts!=1 || ends!=1 || inside)) ||
       (mode=="certificate" && tables!=1)) exit 1
  }' "${inputs[@]}" > "$3.tmp"
mv "$3.tmp" "$3"
