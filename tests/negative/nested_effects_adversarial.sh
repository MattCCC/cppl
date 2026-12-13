#!/usr/bin/env bash
# SPEC: EXPR-002, EXPR-015, EXPR-020, EDGECASE-039
#
# Side effects inside expressions, attacked (SPEC.md EXPR-002, EXPR-015,
# EXPR-020). Each program here either has undefined behavior, depends on an
# order C++ does not fix, or states a contract its runtime breaks, and each is
# refused with its exact diagnostic, writes no program and is never described
# as proven:
#
#   - a write beside another access to the same storage in every operator
#     position, in C++14, where none of them is sequenced, and C++17 and
#     C++20, where only the shifts are;
#   - the same storage reached through a reference local, two reference
#     parameters, a member and a reference parameter, a member and a call, a
#     reference to an array and a range-for reference;
#   - effects in operands C++ evaluates only on some paths: unsupported
#     value expressions and false contracts for modeled if conditions;
#   - contracts that would hold only if an effect were lost, done twice, read
#     at the wrong time or not owed what it writes: in a comma, a condition,
#     a loop head, a validation, a refined local, a callee's precondition.
#
# The accepted counterparts, checked against their runtime, are
# `e2e/nested_effects_adversarial.sh`; the fixture pairs are
# `e2e/nested_effects.sh` and `negative/nested_effects.sh`.
set -euo pipefail

CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/nested-effects-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

# refuse <name> <standards> <diagnostic>...: the program on standard input,
# refused in each standard with every diagnostic.
refuse() {
    local name="$1" standards="$2"
    shift 2
    cat > "$run/$name.cpp"
    printf '\nint main() {\n    return 0;\n}\n' >> "$run/$name.cpp"
    local standard status diagnostic log
    for standard in $standards; do
        log="$run/$name.$standard.log"
        status=0
        "$CPPL" "-std=$standard" --cppl-trust-report "$run/$name.cpp" -o "$run/$name.$standard" > "$log" 2>&1 ||
            status=$?
        [ "$status" -ne 0 ] || fail "$name was accepted in $standard" "$log"
        [ ! -e "$run/$name.$standard" ] || fail "a program was produced for $name in $standard"
        if grep -qE "PROVEN|C\+\+L Trust Report" "$log"; then
            fail "$name was described as proven in $standard" "$log"
        fi
        for diagnostic in "$@"; do
            grep -qF -- "$diagnostic" "$log" || fail "$name was not refused in $standard with: $diagnostic" "$log"
        done
    done
}

body() {
    echo "verified function '$1' has a body this implementation cannot state as a value: $2"
}
contract() {
    echo "verified function '$1' does not satisfy its contract"
}
path() {
    echo "return path '$1 path $2' does not satisfy its contract"
}
unsequenced="a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)"
reaches="a side effect inside this expression writes storage that a call, a pointer, a view or a reference in the same expression may also reach, in an order C++ does not fix; write it as a statement of its own (SPEC.md EXPR-002)"
conditional="a side effect in an operand C++ evaluates only on some paths, the right operand of '&&' or '||' or an arm of '?:', is not modeled; write it as a statement of its own (SPEC.md EXPR-015)"
conditional_comma="a comma operator in an operand C++ evaluates only on some paths, the right operand of '&&' or '||' or an arm of '?:', is not modeled (SPEC.md EXPR-015, EXPR-020)"
refined="this value is not shown to satisfy refinement type 'Small'"
small='type Small = unsigned where (self < 10u);'

# --- Every operator position ---------------------------------------------------

# operators <shape> <name:operator>...: one function per operator, named
# <shape>_<name>, whose expression is the shape with OP replaced.
operators() {
    local shape="$1" entry name op
    shift
    for entry in "$@"; do
        name="${entry%%:*}"
        op="${entry#*:}"
        printf 'verified unsigned %s_%s(unsigned x)\n    expects (x < 100u)\n    ensures (result == result)\n{\n    unsigned y = %s%s%s;\n    return y;\n}\n\n' \
            "$shape" "$name" "${shape_text%%OP*}" "$op" "${shape_text#*OP}"
    done
}
# expected <shape> <name:operator>...: the refusal of each.
expected() {
    local shape="$1" entry
    shift
    for entry in "$@"; do
        body "${shape}_${entry%%:*}" "$unsequenced"
    done
}
unordered=(plus:+ minus:- times:'*' quotient:/ remainder:% and:'&' or:'|' xor:'^' less:'<' less_equal:'<='
    greater:'>' greater_equal:'>=' equal:'==' unequal:'!=')
shifts=(left_shift:'<<' right_shift:'>>')

# SPEC: EXPR-002
# The operands of every arithmetic, bitwise and comparison operator are
# unsequenced in every mode: a write in one beside a read in the other.
shape_text='x++ OP (x + 1u)'
mapfile -t diagnostics < <(expected written_left "${unordered[@]}")
refuse operators_written_left "c++14 c++17 c++20" "${diagnostics[@]}" < <(operators written_left "${unordered[@]}")
shape_text='x OP (x = 1u)'
mapfile -t diagnostics < <(expected written_right "${unordered[@]}")
refuse operators_written_right "c++14 c++17 c++20" "${diagnostics[@]}" < <(operators written_right "${unordered[@]}")
shape_text='(x += 2u) OP (x = 1u)'
mapfile -t diagnostics < <(expected written_twice "${unordered[@]}")
refuse operators_written_twice "c++14 c++17 c++20" "${diagnostics[@]}" < <(operators written_twice "${unordered[@]}")

# C++17 sequences a shift's left operand before its right; C++14 does not.
shape_text='x++ OP (x % 8u)'
mapfile -t diagnostics < <(expected shift_written_left "${shifts[@]}")
refuse shifts_written_left c++14 "${diagnostics[@]}" < <(operators shift_written_left "${shifts[@]}")
shape_text='x OP (x = 1u)'
mapfile -t diagnostics < <(expected shift_written_right "${shifts[@]}")
refuse shifts_written_right c++14 "${diagnostics[@]}" < <(operators shift_written_right "${shifts[@]}")

# SPEC: EXPR-002
# A subscript beside another, two arguments, a unary operand, a cast and a
# comma whose right operand is read beside a write outside it: unsequenced or
# indeterminately sequenced in every mode.
refuse positions "c++14 c++17 c++20" \
    "$(body subscripts "$unsequenced")" "$(body arguments "$unsequenced")" \
    "$(body negated "$unsequenced")" "$(body converted "$unsequenced")" "$(body comma_beside "$unsequenced")" <<'CPP'
verified unsigned subscripts(unsigned i)
    expects (i < 2u)
    ensures (result == result)
{
    unsigned a[4] = {1u, 2u, 3u, 4u};
    unsigned y = a[i++] + a[i];
    return y;
}

verified unsigned add(unsigned a, unsigned b)
    expects (a < 1000u && b < 1000u)
    ensures (result == a + b)
{
    return a + b;
}

verified unsigned arguments(unsigned x)
    expects (x < 100u)
    ensures (result == result)
{
    return add(x++, x);
}

verified unsigned negated(unsigned x)
    expects (x < 100u)
    ensures (result == result)
{
    unsigned y = ~(x++) + x;
    return y;
}

verified unsigned converted(unsigned x)
    expects (x < 100u)
    ensures (result == result)
{
    unsigned y = static_cast<unsigned char>(x = 3u) + x;
    return y;
}

verified unsigned comma_beside(unsigned x)
    expects (x < 100u)
    ensures (result == result)
{
    unsigned y = (x++, x) + x;
    return y;
}
CPP

# SPEC: EXPR-002, EDGECASE-039
# C++14 leaves the two sides of an assignment unsequenced, so writing the
# storage one side reads is undefined there; C++17 orders the right side first.
refuse assignment_sides c++14 \
    "$(body assigned_index "$unsequenced")" "$(body index_beside_value "$unsequenced")" \
    "$(body assigned_itself "$unsequenced")" "$(body compound_itself "$unsequenced")" <<'CPP'
verified unsigned assigned_index(unsigned i)
    expects (i < 3u)
    ensures (result == result)
{
    unsigned a[4] = {0u, 0u, 0u, 0u};
    a[i] = i++;
    return a[0];
}

verified unsigned index_beside_value(unsigned i)
    expects (i < 3u)
    ensures (result == result)
{
    unsigned a[4] = {0u, 0u, 0u, 0u};
    a[i++] = i;
    return a[0];
}

verified unsigned assigned_itself(unsigned x)
    expects (x < 100u)
    ensures (result == result)
{
    x = x++;
    return x;
}

verified unsigned compound_itself(unsigned x)
    expects (x < 100u)
    ensures (result == result)
{
    x += x++;
    return x;
}
CPP

# --- The same storage by another name -------------------------------------------

# SPEC: EXPR-002
# A reference local, two reference parameters, a reference to an array, a
# reference local to an element and a range-for reference may each name the
# storage an effect writes; a member a reference parameter may name, and one a
# call on the same object may read.
refuse aliases "c++14 c++20" \
    "$(body through_local_reference "$unsequenced")" "$(body two_references "$unsequenced")" \
    "$(body array_reference "$unsequenced")" "$(body element_reference "$unsequenced")" \
    "$(body range_reference "$unsequenced")" "$(body Box::member_beside_reference "$unsequenced")" \
    "$(body Box::member_beside_call "$reaches")" <<'CPP'
verified unsigned through_local_reference(unsigned x)
    expects (x < 100u)
    ensures (result == result)
{
    unsigned& r = x;
    unsigned y = x++ + r;
    return y;
}

verified unsigned two_references(unsigned& a, unsigned& b)
    expects (a < 100u && b < 100u)
    ensures (result == result)
{
    unsigned y = (a = 1u) + (b = 0u);
    return y;
}

verified unsigned array_reference(unsigned (&a)[2])
    ensures (result == result)
{
    unsigned y = a[0]++ + a[1];
    return y;
}

verified unsigned element_reference(unsigned x)
    ensures (result == result)
{
    unsigned a[2] = {1u, 2u};
    unsigned& r = a[0];
    unsigned y = r++ + a[0] + 0u * x;
    return y;
}

verified unsigned range_reference(unsigned x)
    ensures (result == result)
{
    unsigned a[2] = {1u, 2u};
    unsigned y = 0u;
    for (unsigned& e : a) {
        y = e++ + a[0] + 0u * x;
    }
    return y;
}

struct Box {
    unsigned n;

    verified unsigned read() const
        ensures (result == n)
    {
        return n;
    }

    verified unsigned member_beside_reference(unsigned& r)
        expects (n < 100u && r < 100u)
        ensures (result == result)
    {
        unsigned y = (n = 7u) + r;
        return y;
    }

    verified unsigned member_beside_call()
        expects (n < 100u)
        ensures (result == result)
    {
        unsigned y = n++ + read();
        return y;
    }
};
CPP

# --- Operands evaluated only on some paths ---------------------------------------

# SPEC: EXPR-015
refuse conditional_operands "c++14 c++20" \
    "$(path and_right 1)" "$(path or_right 1)" \
    "$(body true_arm "$conditional")" "$(body false_arm "$conditional")" \
    "$(body nested_right "$conditional")" "$(path comma_right 1)" \
    "$(body comma_value_arm "$conditional_comma")" <<'CPP'
verified unsigned and_right(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result == 0u)
{
    if (x > 0u && (y = x) > 0u) {
        return y;
    }
    return 0u;
}

verified unsigned or_right(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result == y + 1u)
{
    if (x > 0u || y++ > 0u) {
        return y;
    }
    return 0u;
}

verified unsigned true_arm(unsigned x)
    expects (x < 100u)
    ensures (result == result)
{
    unsigned y = x > 5u ? x++ : 0u;
    return y;
}

verified unsigned false_arm(unsigned x)
    expects (x < 100u)
    ensures (result == result)
{
    unsigned y = x > 5u ? 0u : (x = 3u);
    return y;
}

verified unsigned nested_right(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result == result)
{
    unsigned z = (x > 0u && (y > 0u || (x += 1u) > 0u)) ? 1u : 0u;
    return z;
}

verified unsigned comma_right(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result == 0u)
{
    if (x > 0u && (y = 1u, y > 0u)) {
        return y;
    }
    return 0u;
}

verified unsigned comma_value_arm(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result == result)
{
    unsigned z = x > 0u ? (y = 1u, y) : 0u;
    return z;
}
CPP

# --- Contracts the runtime breaks ------------------------------------------------

# SPEC: EXPR-020
# Each value below is what C++ computes; the contract claims another, the one
# an effect lost, done twice or read at the wrong time would give.
refuse wrong_values "c++14 c++17 c++20" \
    "$(contract comma_statement)" "$(contract unevaluated)" "$(contract to_bool)" "$(contract comma_value)" \
    "$(contract chained_narrowing)" "$(contract argument_value)" "$(path element_postfix 1)" \
    "$(path old_value_condition 1)" "$(path else_if_chain 2)" \
    "$(path assigned_condition 2)" "$(path comma_references 1)" <<'CPP'
// Both effects of a comma statement happen: the sum is two more.
verified unsigned comma_statement(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result == x + y)
{
    x++, y++;
    return x + y;
}

// `sizeof` does not evaluate its operand: x is unchanged.
verified unsigned unevaluated(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    unsigned s = sizeof(x++);
    return x + 0u * s;
}

// An assignment to `bool` yields the `bool` it stored, read as 1.
verified unsigned to_bool(unsigned x)
    ensures (result == 5u)
{
    bool b = false;
    unsigned y = (b = 5u);
    return y + 0u * x;
}

// A comma yields its right operand after the left's effects: 2, not 1.
verified unsigned comma_value(unsigned x)
    ensures (result == 1u)
{
    unsigned v = 0u;
    unsigned y = (v = 1u, v + 1u);
    return y + 0u * x;
}

// `u = c = 300u` stores 44 in c, and u reads c.
verified unsigned chained_narrowing(unsigned x)
    ensures (result == 300u)
{
    unsigned char c = 0u;
    unsigned u = 0u;
    u = c = 300u;
    return u + 0u * x;
}

verified unsigned same(unsigned v)
    ensures (result == v)
{
    return v;
}

// The argument is the value before the increment.
verified unsigned argument_value(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    return same(x++);
}

// `a[i++]++` yields the element's old value, 5.
verified unsigned element_postfix(unsigned x)
    ensures (result == 6u)
{
    unsigned a[3] = {5u, 7u, 9u};
    unsigned i = 0u;
    unsigned y = a[i++]++;
    return y + 0u * x + 0u * i;
}

// The condition tests the old value; the path returns the new one, up to 10.
verified unsigned old_value_condition(unsigned x)
    expects (x < 100u)
    ensures (result < 10u)
{
    if (x++ < 10u) {
        return x;
    }
    return 0u;
}

// Below 51 both conditions run, and x is two more.
verified unsigned else_if_chain(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    if (x++ > 50u) {
        return x;
    } else if (x++ > 20u) {
        return x;
    }
    return x;
}

// `(x = 0u)` is false.
verified unsigned assigned_condition(unsigned x)
    ensures (result == 1u)
{
    if ((x = 0u)) {
        return 1u;
    }
    return 0u;
}

// a and b may be one object: the comma orders the writes, and a then reads 0.
verified unsigned comma_references(unsigned& a, unsigned& b)
    ensures (result == 1u)
{
    unsigned z = (a = 1u, b = 0u, a);
    return z;
}
CPP

# SPEC: EXPR-020
# An if statement's initializer, a C++17 form, runs before the condition on
# every path.
refuse initialized "c++17 c++20" "$(path if_initialized 1)" <<'CPP'
// The init-statement runs before the condition, on every path.
verified unsigned if_initialized(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    if (unsigned y = x++; y < 1000u) {
        return x;
    }
    return x;
}
CPP

# SPEC: EXPR-020
# A loop head's effects run at every test, the last one included.
refuse loop_heads "c++14 c++20" \
    "$(path countdown_steps 1)" "$(path countdown_left 1)" "$(path skipped_test 1)" \
    "$(path tested_last 1)" "$(path counted_increment 1)" "$(path broken_out 1)" "$(path nested_heads 1)" <<'CPP'
// k-- runs at the failing test too: steps is n, and k wraps past zero.
verified unsigned countdown_steps(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    unsigned steps = 0u;
    unsigned k = n;
    while (k-- > 0u)
        invariant (steps + k == n && k <= n)
        decreases (k)
    {
        ++steps;
    }
    return steps;
}

verified unsigned countdown_left(unsigned n)
    expects (n < 100u)
    ensures (result == 0u)
{
    unsigned steps = 0u;
    unsigned k = n;
    while (k-- > 0u)
        invariant (steps + k == n && k <= n)
        decreases (k)
    {
        ++steps;
    }
    return k;
}

// `continue` returns to the test, whose effect runs again: 3 is skipped.
verified unsigned skipped_test(unsigned n)
    expects (n < 50u)
    ensures (result == n)
{
    unsigned hits = 0u;
    unsigned i = 0u;
    for (; i++ < n;)
        invariant (i <= n && hits == (i >= 3u ? i - 1u : i))
        decreases (n - i)
    {
        if (i == 3u) {
            continue;
        }
        ++hits;
    }
    return hits;
}

// The last test assigns n to seen.
verified unsigned tested_last(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    unsigned i = 0u;
    unsigned seen = 0u;
    for (; (seen = i) < n; ++i)
        invariant (i <= n)
        decreases (n - i)
    {
    }
    return seen;
}

// The increment's comma counts each iteration once.
verified unsigned counted_increment(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    unsigned y = 0u;
    unsigned i = 0u;
    for (; i < n; i = (y++, i + 1u))
        invariant (i == y && i <= n)
        decreases (n - i)
    {
    }
    return y;
}

// `break` leaves after the test incremented i to n.
verified unsigned broken_out(unsigned n)
    expects (n < 50u && n > 0u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i++ < 100u)
        invariant (i <= 100u)
        decreases (100u - i)
    {
        if (i == n) {
            break;
        }
    }
    return i + 1u;
}

// The inner loop runs once per outer iteration.
verified unsigned nested_heads(unsigned n)
    expects (n < 10u)
    ensures (result == n + 1u)
{
    unsigned i = 0u;
    unsigned total = 0u;
    while (i++ < n)
        invariant (i <= n + 1u)
        decreases (n + 1u - i)
    {
        unsigned j = 0u;
        while (j++ < 1u)
            invariant (j <= 2u)
            decreases (2u - j)
        {
            ++total;
        }
    }
    return total;
}
CPP

# SPEC: EXPR-002, DEFINEDBEHAVIOR-001
# What an effect writes is owed where it is written: a refinement, a callee's
# precondition of the value the effect yields, a validation of the old value,
# and the definedness of the last test of a loop.
refuse owed "c++14 c++20" "$refined" \
    "call-site precondition for 'new_value -> five' is not proven" \
    "an operation in verified function 'last_test' is not shown to have defined behavior: signed overflow: 'i#1 + 1' on the signed type 'int' is not shown to stay within 'int'" <<CPP
$small

verified unsigned stepped_past(unsigned x)
    ensures (result == 9u)
{
    Small s = 9u;
    unsigned y = s++;
    return y + 0u * x;
}

verified unsigned assigned_past(unsigned x)
    ensures (result == 20u)
{
    Small s = 1u;
    unsigned y = (s = 20u);
    return y + 0u * x;
}

verified unsigned validated_old(unsigned x)
    ensures (result < 10u)
{
    if (validate<Small>(x++)) {
        Small s = x;
        return s;
    }
    return 0u;
}

verified unsigned five(unsigned v)
    expects (v == 5u)
    ensures (result == v)
{
    return v;
}

verified unsigned new_value(unsigned x)
    expects (x == 4u)
    ensures (result == 5u)
{
    return five(x++);
}

verified int last_test(int n)
    expects (n >= 0)
    ensures (result == result)
{
    int i = 0;
    while (i++ < n)
        invariant (i >= 0 && i <= n)
    {
    }
    return i;
}
CPP

echo 'side effects inside expressions that C++ leaves unsequenced, reaches by another name, evaluates on some paths only, or whose claims are false are refused'
