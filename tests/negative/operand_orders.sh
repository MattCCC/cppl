#!/usr/bin/env bash
# SPEC: EXPR-002, EXPR-015, STORAGE-005, ARITH-007, VERIFIED-019, TERMINATION-007
#
# What a call establishes by returning holds only for what C++ evaluates after
# it. The operands of `+` run in either order, so each owes what it owes by what
# was known before its neighbor's call. A call in an arm that is not evaluated
# establishes nothing at all.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"

# shellcheck source=../support/fixture_outcomes.sh
source "$(dirname "$0")/../support/fixture_outcomes.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/operand-orders.XXXXXX")

accept operand_orders

element() {
    printf '%s' "law '$1 element index' is not proven"
}
precondition() {
    printf '%s' "call-site precondition for '$1 -> $2' is not proven"
}
contract() {
    printf '%s' "return path '$1 path $2' does not satisfy its contract"
}
# Beside a call that writes or makes an object, which is a step of its own. Each
# arm of `?:` is a path, and an operand owed on two of them is refused on both.
refuse operand_orders/steps \
    79:14 "$(element element)" \
    88:29 "$(element element_on_the_right)" \
    96:12 "division by zero: the divisor 'y' of 'x / y' ('unsigned int') is not shown to be nonzero" \
    104:12 "$(precondition call small)" \
    114:29 "$(precondition two_steps Meter::need)" \
    121:14 "$(element constructed)" \
    128:14 "$(element comma)" \
    136:14 "$(element written)" \
    145:19 "$(element argument)" \
    154:14 "$(element shifted)" \
    162:14 "$(element row)" \
    171:46 "$(element selected)" \
    171:46 "$(element selected)" \
    180:21 "$(element nested)" \
    189:11 "$(element condition)" \
    202:14 "$(element loop_condition)" \
    217:30 "$(element later_argument)" \
    227:28 "$(element read_only_index)" \
    235:42 "$(element later_initializer)" \
    246:14 "$(element through_lambda)"
# Beside a call that only computes, and with a call in an arm not evaluated.
refuse operand_orders/calls \
    55:23 "$(precondition call small)" \
    61:27 "$(precondition argument small)" \
    68:25 "$(element library)" \
    74:23 "$(precondition refinement refined)" \
    81:23 "$(precondition capability prefix)" \
    88:26 "recursive call 'descent -> descent' is not shown to be made at a smaller measure" \
    94:33 "$(precondition other_arm small)" \
    100:12 "$(contract unselected_arm 1)" \
    107:24 "$(contract unselected_operand 2)" \
    113:12 "$(contract unselected_twice 1)"
