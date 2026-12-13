#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
source_root=${1:-$root}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# Extract the exact production spend method and both identical tick guards.
awk '/^    std::expected<void, CoreError> spend\(std::uint64_t amount\) \{$/ {in_method=1; starts++}
     in_method {print}
     in_method && /^    }$/ {in_method=0; ends++}
     END {if(starts!=1 || ends!=1) exit 1}' "$source_root/kernel/src/arithmetic.cpp" > "$work/native_budget_spend.inc"
awk '/^                if \(steps == limits.max_normalization_steps\) \{$/ {in_guard=1; starts++}
     in_guard {print > (prefix starts)}
     in_guard && /^                \+\+steps;$/ {in_guard=0; ends++}
     END {if(starts!=2 || ends!=2) exit 1}' prefix="$work/tick" "$source_root/kernel/src/context.cpp"
cmp "$work/tick1" "$work/tick2"
cp "$work/tick1" "$work/native_budget_tick.inc"
cxx=${CXX:-g++}
flags=(-std=c++23 -O1 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all -I"$work")
"$cxx" "${flags[@]}" "$root/tests/formal/native_budget_guards.cpp" -o "$work/guard"
"$work/guard"
# Restore the former pre-increment guard. Its counter wraps at the boundary.
cat > "$work/native_budget_spend.inc" <<'CPP'
    std::expected<void, CoreError> spend(std::uint64_t amount) {
        steps_ += amount;
        if (steps_ > limits_.max_normalization_steps) {
            return fail(CoreErrorKind::NormalizationBudgetExhausted, "old guard");
        }
        return {};
    }
CPP
"$cxx" "${flags[@]}" "$root/tests/formal/native_budget_guards.cpp" -o "$work/old"
ulimit -c 0
if "$work/old" > "$work/negative.log" 2>&1; then
    echo 'old counter unexpectedly passed' >&2; exit 1
fi
printf '%s\n' 'Native budget guard regression passed (8272 cases, old guard rejected).'
