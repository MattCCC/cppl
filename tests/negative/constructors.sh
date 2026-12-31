#!/usr/bin/env bash
# User-provided constructors that must be refused (SPEC.md CONTRACT-011,
# CLASS-004, CLASS-015, REFINEOBL-007, DEFINEDBEHAVIOR-010).
#
# A verified constructor is checked against its contract with its members
# initialized in the order C++ runs, and tells its callers which members it
# initializes. Each program here breaks that: a constructor whose path leaves a
# member it initializes unassigned or a refined member outside its predicate, a
# caller that reads a member the constructor left indeterminate or does not
# establish its precondition, and every construction whose meaning the model
# does not follow: delegating, inherited and base construction, member
# constructors, copies, an exception leaving where nothing models what it
# destroys, and virtual calls on the object under construction. Each must fail for its own reason, stated where it was written,
# and none may be described as proven. The accepted half is
# `fixtures/constructors.cpp`, driven by `e2e/constructors.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/constructors.XXXXXX")

refuse() {
    local name="$1"
    shift
    local status=0
    "$CPPL" -std=c++20 --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    local diagnostic
    for diagnostic in "$@"; do
        if ! grep -qF "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

unmodeled="error [unsupported-semantics]: verified constructor 'Meter::Meter' is not verified by this implementation"

# SPEC: CONTRACT-011, CLASS-019, TERMINATION-008
refuse constructor_measure_entry "the measure of constructor 'Meter::Meter' reads member" \
    "SPEC.md CONTRACT-011, TERMINATION-008"
refuse constructor_measure_delegated "the measure of constructor 'Counter::Counter' reads member" \
    "SPEC.md CONTRACT-011, TERMINATION-008"

# SPEC: CONTRACT-011, CLASS-004
# The postcondition describes the constructed object, and this one does not
# hold of it.
refuse constructor_postcondition \
    "constructor_postcondition.cpp:11:6: error [kernel-rejection]: return path 'Meter::Meter path 1' does not satisfy its contract"

# SPEC: CONTRACT-011, CLASS-004, STORAGE-004
# The postcondition describes the object the construction initialized, and may
# not read a member it leaves indeterminate.
refuse constructor_postcondition_indeterminate \
    "constructor_postcondition_indeterminate.cpp:10:9: error [unsupported-semantics]: the postcondition of constructor 'Counter::Counter' reads member 'this->limit', which its construction leaves without a value" \
    "constructor_postcondition_indeterminate.cpp:10:9: note: a constructor's ensures clause describes the object it initialized: the members a mem-initializer or a default member initializer gives a value and those its body writes; any other holds an indeterminate value (SPEC.md CONTRACT-011, CLASS-004)"

# SPEC: CONTRACT-011, CONTRACT-009
# No member holds a value on the constructor's entry, so `old(member)` names
# none, while `old` of a parameter does.
refuse constructor_entry_member \
    "constructor_entry_member.cpp:10:9: error [unsupported-semantics]: the postcondition of constructor 'Counter::Counter' reads member 'this->count' in its entry state, where it holds no value" \
    "constructor_entry_member.cpp:10:9: note: \`old(member)\` is invalid in a constructor: no member of its object holds a value before the constructor initializes it (SPEC.md CONTRACT-011)"

# SPEC: REFINEOBL-007, CONTRACT-011
# A refined member owes its predicate where it is initialized, from a
# mem-initializer or from the body.
refuse constructor_refined_member \
    "constructor_refined_member.cpp:11:17: error [kernel-rejection]: this value is not shown to satisfy refinement type 'Percent'" \
    "constructor_refined_member.cpp:13:6: error [kernel-rejection]: this value is not shown to satisfy refinement type 'Percent'"

# SPEC: REFINEOBL-007, DEFINEDBEHAVIOR-010
# A refined member a path leaves unwritten is owed both its assignment and its
# predicate where the constructor returns.
refuse constructor_refined_unset \
    "constructor_refined_unset.cpp:14:6: error [kernel-rejection]: an operation in verified function 'Gauge::Gauge' is not shown to have defined behavior: member 'this->level', which this constructor initializes, is not shown to have been assigned on every path by which it returns"

# SPEC: CONTRACT-011, DEFINEDBEHAVIOR-010
# A member the body writes on one path only is still one the construction
# initializes, so the other path owes it.
refuse constructor_one_path \
    "constructor_one_path.cpp:13:6: error [kernel-rejection]: an operation in verified function 'Meter::Meter' is not shown to have defined behavior: member 'this->reading', which this constructor initializes, is not shown to have been assigned on every path by which it returns" \
    "constructor_one_path.cpp:13:6: note: a constructor tells its callers which members it initializes: those a mem-initializer or a default member initializer gives a value, and those its body writes; each is owed assigned wherever it returns normally, and a refined member is owed its predicate there (SPEC.md CONTRACT-011, REFINEOBL-007, DEFINEDBEHAVIOR-010)"

# SPEC: CONTRACT-011, CLASS-004, DEFINEDBEHAVIOR-010
# Members are initialized in declaration order whatever order the
# mem-initializers are written in, so this one reads a member not yet
# initialized.
refuse constructor_initialization_order \
    "constructor_initialization_order.cpp:11:35: error [kernel-rejection]: an operation in verified function 'Span::Span' is not shown to have defined behavior: read of a member before it is initialized: 'this->high' is not shown to have been assigned on every path that reaches this read" \
    "constructor_initialization_order.cpp:11:35: note: a constructor's object holds no value until its construction gives it one: each member in declaration order from its mem-initializer or its default member initializer, then the body's writes; reading a member before then is undefined (SPEC.md CONTRACT-011, DEFINEDBEHAVIOR-010)"

# SPEC: CONTRACT-011, DEFINEDBEHAVIOR-010, STORAGE-004
# A member the constructor does not initialize holds an indeterminate value in
# the caller until the caller assigns it.
refuse constructor_indeterminate_read \
    "constructor_indeterminate_read.cpp:19:20: error [kernel-rejection]: an operation in verified function 'limit_of' is not shown to have defined behavior: read of a member its constructor left uninitialized: 'counter.limit' is not shown to have been assigned on every path that reaches this read" \
    "constructor_indeterminate_read.cpp:19:20: note: a constructor tells its callers which members it initializes; any other holds an indeterminate value until it is assigned, and C++ leaves reading one undefined (SPEC.md CONTRACT-011, DEFINEDBEHAVIOR-010)"

# SPEC: CONTRACT-011
# A construction owes the constructor's precondition like any call.
refuse constructor_caller_precondition \
    "constructor_caller_precondition.cpp:17:17: error [kernel-rejection]: call-site precondition for 'measured -> Meter::Meter' is not proven"

# SPEC: CONTRACT-011, DEFINEDBEHAVIOR-010
# A construction's arguments are evaluated before the object's lifetime
# begins, so they may neither read its members nor call a member function on
# it, in any spelling of the construction.
own_arguments() {
    echo "constructor_self_reference.cpp:$1: error [unsupported-semantics]: verified function '$2' has a body this implementation cannot state as a value: local '$3' is named in the arguments of its own construction, before its lifetime begins: no member of it holds a value and no member function may be called on it there (SPEC.md CONTRACT-011, DEFINEDBEHAVIOR-010)"
}
refuse constructor_self_reference \
    "$(own_arguments 37:19 parenthesized meter)" \
    "$(own_arguments 50:19 member_call meter)" \
    "$(own_arguments 57:19 braced meter)" \
    "$(own_arguments 64:19 copy_initialized meter)" \
    "$(own_arguments 71:19 memberless empty)"

# SPEC: CONTRACT-011
# The precondition is evaluated before the object is initialized, so it may not
# read a member.
refuse constructor_precondition_member \
    "constructor_precondition_member.cpp:8:9: error [unsupported-semantics]: the precondition of constructor 'Meter::Meter' reads member 'this->reading', which holds no value before the object is initialized" \
    "constructor_precondition_member.cpp:8:9: note: a constructor's expects clause is evaluated before its object is initialized, using only values valid in that entry state: its parameters (SPEC.md CONTRACT-011)"

# SPEC: CONTRACT-005, CONTRACT-011
# The contract is stated where the class declares the constructor; a definition
# outside the class inherits it and states none of its own.
refuse constructor_out_of_line \
    "constructor_out_of_line.cpp:11:1: error [unsupported-semantics]: 'verified' is applied to a qualified declarator, which redeclares a function declared elsewhere"

# SPEC: CONTRACT-011, VERIFIED-001
# A constructor that is not verified has no summary a verified caller may use.
refuse constructor_unverified \
    "constructor_unverified.cpp:10:19: error [unsupported-semantics]: verified function 'measured' has a body this implementation cannot state as a value: it calls a function that is not declared pure, so its value is not a mathematical function of its arguments: 'Meter::Meter'"

# SPEC: CONTRACT-011, CLASS-015, CLASS-019
# Delegating construction establishes its target's postcondition only. Inherited
# construction, and a base constructor that states no contract, are refused.
refuse constructor_delegating \
    "return path 'Meter::Meter path 1' does not satisfy its contract"

# SPEC: CLASS-019, CONTRACTCOMP-002, EDGECASE-038
# A default argument an initializer relies on is the argument it passes: the
# target's contract is read at its value, and a default the constructing call
# cannot state as a value of its parameters alone is refused.
refuse constructor_default_argument \
    "constructor_default_argument.cpp:12:48: error [kernel-rejection]: return path 'Claimed::Claimed path 1' does not satisfy its contract" \
    "constructor_default_argument.cpp:23:26: error [kernel-rejection]: call-site precondition for 'Owed::Owed -> Owed::Owed' is not proven" \
    "constructor_default_argument.cpp:28:48: error [kernel-rejection]: return path 'Derived::Derived path 1' does not satisfy its contract"
delegated_argument() {
    echo "$1: error [unsupported-semantics]: verified function '$2' has a body this implementation cannot state as a value: a delegated argument may read the constructing receiver or have an unmodeled effect: $3"
}
# A constant is its value wherever it is read; storage any code may change is
# not, and a default that changes it or calls a function no contract describes
# is refused too.
refuse constructor_default_argument_effects \
    "$(delegated_argument constructor_default_argument_effects.cpp:13:14 Reads::Reads "the default argument of parameter 'from' of 'Reads::Reads' is no such value: 'origin' has static storage and is not a constant")" \
    "$(delegated_argument constructor_default_argument_effects.cpp:23:14 Counts::Counts "the default argument of parameter 'from' of 'Counts::Counts' is no such value")" \
    "constructor_default_argument_effects.cpp:33:14: error [unsupported-semantics]: verified function 'Calls::Calls' has a body this implementation cannot state as a value"
# SPEC: CLASS-019, CONTRACTCOMP-001
# A function called there owes its precondition and states its contract alone.
refuse constructor_argument_calls \
    "constructor_argument_calls.cpp:21:50: error [kernel-rejection]: return path 'Claimed::Claimed path 1' does not satisfy its contract" \
    "error [kernel-rejection]: call-site precondition for 'Owed::Owed -> next' is not proven" \
    "error [kernel-rejection]: call-site precondition for 'Derived::Derived -> next' is not proven"
refuse constructor_argument_effects \
    "$(delegated_argument constructor_argument_effects.cpp:34:14 Object::Object "it calls what is not a function named without an object")" \
    "$(delegated_argument constructor_argument_effects.cpp:44:23 Writes::Writes "it calls 'advance', which may write storage")" \
    "$(delegated_argument constructor_argument_effects.cpp:54:14 Nested::Nested "the default argument of parameter 'from' of 'Nested::Nested' is no such value: 'origin' has static storage and is not a constant")"

# SPEC: CONTRACT-011, CLASS-015
refuse constructor_inherited \
    "constructor_inherited.cpp:15:19: error [unsupported-semantics]: verified function 'inherited' has a body this implementation cannot state as a value: local 'meter' is initialized by 'Meter::Base', a constructor its class inherits, and inherited construction is not modeled (SPEC.md CONTRACT-011, CLASS-015)"
refuse constructor_base_initializer \
    "constructor_base_initializer.cpp:11:23: error [unsupported-semantics]: verified function 'Meter::Meter' has a body this implementation cannot state as a value: a provided base constructor must have a verified local definition"

# SPEC: CLASS-019, CONTRACT-011, DEFINEDBEHAVIOR-010
refuse constructor_empty_base_precondition "call-site precondition for 'Outer::Outer -> Checked::Checked' is not proven"
refuse constructor_member_precondition "call-site precondition for 'Outer::Outer -> Checked::Checked' is not proven"
refuse constructor_member_uninitialized "read of a member its constructor left uninitialized" "object.inner.unknown"

# SPEC: CLASS-008, CLASS-015
# The derived field is initialized. The inherited field is separate.
# negative_base_conversion checks that reading the latter is refused.
"$CPPL" -std=c++20 --cppl-trust-report "$2/constructor_base_data.cpp" -o "$run/hidden" > "$run/hidden.report"
grep -Eq '^Function contracts proven: +1$' "$run/hidden.report"
grep -Eq '^Unresolved obligations: +0$' "$run/hidden.report"
grep -Eq '^Trusted external axioms: +0$' "$run/hidden.report"
"$run/hidden"

# SPEC: CONTRACT-011, CLASS-015
# A member whose initialization the model does not follow: one whose class
# declares a constructor that is not verified, one with a default member
# initializer that is not a constant, and an array a mem-initializer initializes
# from a string literal.
refuse constructor_member_constructor \
    "constructor_member_constructor.cpp:14:23: error [unsupported-semantics]: verified function 'Meter::Meter' has a body this implementation cannot state as a value: a member constructor must have a verified local definition"
refuse constructor_nonconstant_default \
    "constructor_nonconstant_default.cpp:11:23: error [unsupported-semantics]: verified function 'Meter::Meter' has a body this implementation cannot state as a value: it calls a function that is not declared pure, so its value is not a mathematical function of its arguments: 'seed'"
refuse constructor_aggregate_initializer \
    "constructor_aggregate_initializer.cpp:8:23: $unmodeled: its mem-initializer of member 'text', of class or array type, is neither a braced list, a value of its class nor implicit value-initialization"

# SPEC: CLASS-004, CONSTRUCT-078
# A lambda called in a mem-initializer, which stands outside the body where
# the calls of lambdas are followed.
refuse constructor_lambda_initializer \
    "constructor_lambda_initializer.cpp:6:23: error [unsupported-semantics]: verified function 'Counter::Counter' has a body this implementation cannot state as a value: a lambda called in the initializer at line 9 is not modeled; call it in the constructor's body (SPEC.md CLASS-004, CONSTRUCT-078)"

# SPEC: CLASS-015
# Storage and parameters the model does not track.
refuse constructor_pointer_member \
    "constructor_pointer_member.cpp:8:23: $unmodeled: its class's member 'source' has type 'unsigned int *', which a verified constructor does not initialize: only integer, boolean and floating members, and arrays and classes of them, are tracked as storage of its object"
refuse constructor_reference_parameter \
    "constructor_reference_parameter.cpp:7:23: $unmodeled: its parameter 'value' has type 'unsigned int &', and a verified constructor takes scalars, records, arrays and library sums by value or by reference to const only (SPEC.md CLASS-015)"
refuse constructor_unsafe_reference \
    "constructor_unsafe_reference.cpp:18:19: error [unsupported-semantics]: verified function 'metered' has a body this implementation cannot state as a value: local 'meter' is initialized by 'Meter::Meter', whose unsafe code may write storage it is handed by reference to const, and what a construction leaves there is not modeled (TRUST.md TCB-UNSAFE-004)"

# SPEC: CLASS-004, CLASS-015, CLASS-019, CONTRACT-011
# A whole value a member takes, a value a condition chooses, the member of a
# parameter a base initializer passes, a byte a reference may share with the
# object, and what the caller supposes: each claim is false of it.
refuse constructor_parameters_claims \
    "return path 'Copied::Copied path 1' does not satisfy its contract" \
    "return path 'Chosen::Chosen path 1' does not satisfy its contract" \
    "return path 'Marker::Marker path 1' does not satisfy its contract" \
    "return path 'Narrow::Narrow path 1' does not satisfy its contract" \
    "return path 'read path 1' does not satisfy its contract"

# SPEC: CLASS-015, STORAGE-007, STORAGE-008, CONTRACT-011, REFINEOBL-007
# The original Meter copies exactly its source reading. Check its actual
# definition. Wrong's constructor below promises the same and writes zero.
"$CPPL" -std=c++20 --cppl-trust-report "$2/constructor_copy.cpp" \
    -o "$run/meter-copy" > "$run/meter-copy.log"
grep -Eq '^Function contracts proven: +1$' "$run/meter-copy.log"
grep -Eq '^Assumption-free claims: +1$' "$run/meter-copy.log"
grep -Eq '^Unresolved obligations: +0$' "$run/meter-copy.log"
"$run/meter-copy"
refuse constructor_transfer \
    "error [kernel-rejection]: return path 'Wrong::Wrong path 1' does not satisfy its contract" \
    "error [kernel-rejection]: return path 'unchanged_copy path 1' does not satisfy its contract" \
    "error [kernel-rejection]: return path 'stale_move path 1' does not satisfy its contract" \
    "error [kernel-rejection]: return path 'misread path 1' does not satisfy its contract" \
    "error [kernel-rejection]: return path 'interrupted path 2' does not satisfy its contract" \
    "error [kernel-rejection]: call-site precondition for 'bad_copy -> Ticket::Ticket' is not proven" \
    "error [kernel-rejection]: call-site precondition for 'bad_move -> Ticket::Ticket' is not proven" \
    "error [kernel-rejection]: loop invariant 'stale_iteration loop" \
    "error [kernel-rejection]: this value is not shown to satisfy refinement type 'Active'" \
    "'partial' has a body this implementation cannot state as a value: local 'to' needs a fully initialized local source" \
    "'shared' has a body this implementation cannot state as a value: local 'to' needs a direct unescaped copy or move source" \
    "'taken' has a body this implementation cannot state as a value: local 'to' needs a direct unescaped copy or move source" \
    "'temporary' has a body this implementation cannot state as a value: local 'to' needs a direct unescaped copy or move source" \
    "'self_copy' has a body this implementation cannot state as a value: local 'to' is named in the arguments of its own construction" \
    "'Mutable::Mutable' is not verified by this implementation: a copy or move needs a local definition" \
    "'BadSource::BadSource' is not verified by this implementation: a verified copy takes a reference to const"

# SPEC: CLASS-004, EXCEPT-001
# A postcondition describes the normal returns of a constructor that may throw,
# and one of them leaves it false: a throw in its body, or a callee that may
# throw in a mem-initializer.
refuse constructor_throws \
    "constructor_throws.cpp:16:6: error [" "return path 'Meter::Meter path"
refuse constructor_throwing_callee \
    "constructor_throwing_callee.cpp:22:6: error [" "return path 'Meter::Meter path"

# SPEC: EXCEPT-002, EXCEPTCONCUR-005, EXCEPTCONCUR-006. No written call
# occurs in Owner's constructor, but Member's default construction may throw.
refuse noexcept_member \
    "noexcept_member.cpp:20:23: error [unsupported-semantics]: verified function 'Owner::Owner'" \
    "it calls 'Member::Member' at line 17 in a function declared not to throw" \
    "end the program through std::terminate"

# SPEC: CLASS-004, CLASS-005, CLASS-020, EXCEPT-001, DEFINEDBEHAVIOR-026
# Where an exception leaves a constructor's body, each destructor C++ runs on
# what it constructed owes its precondition there; a normal return still owes
# the postcondition; so does each where an initializer throws after it; and an
# exception leaving an initializer that may have constructed a part of its own
# subobject, or a constructor declared not to throw, is refused by name.
construction() {
    echo "constructor_exceptions_claims.cpp:$1: error [unsupported-semantics]: verified function '$2::$2' has a body this implementation cannot state as a value: it calls 'checked' at line $3 $4, and that call is not shown not to end by an exception, which would $5"
}
unwound="run that object's destructor where nothing shows what it is handed; evaluate it in an earlier statement (SPEC.md CLASS-005, CLASS-020, TRUST.md TCB-EXCEPT-003)"
refuse constructor_exceptions_claims \
    "constructor_exceptions_claims.cpp:30:13: error [kernel-rejection]: call-site precondition for 'ThrownHeld::ThrownHeld -> Lock::~Lock' is not proven" \
    "constructor_exceptions_claims.cpp:44:9: error [kernel-rejection]: call-site precondition for 'CalledHeld::CalledHeld -> Lock::~Lock' is not proven" \
    "constructor_exceptions_claims.cpp:59:6: error [" \
    "return path 'Overclaimed::Overclaimed path" \
    "constructor_exceptions_claims.cpp:76:13: error [kernel-rejection]: call-site precondition for 'Owner::Owner -> Owner::~Owner' is not proven" \
    "error [kernel-rejection]: call-site precondition for 'MemberFirst::MemberFirst -> Lock::~Lock' is not proven" \
    "error [kernel-rejection]: call-site precondition for 'BaseFirst::BaseFirst -> Lock::~Lock' is not proven" \
    "$(construction 135:23 Parted 137 "where an earlier base or member of the object it constructs may already be initialized" "$unwound")" \
    "error [kernel-rejection]: call-site precondition for 'Conditioned::Conditioned -> Lock::~Lock' is not proven" \
    "$(construction 121:23 Quiet 123 "in a function declared not to throw" "end the program through std::terminate, not an exit any path models (SPEC.md DEFINEDBEHAVIOR-026, EXCEPTCONCUR-002)")"

# SPEC: EXCEPT-001, CLASS-004, CLASS-015, DEFINEDBEHAVIOR-026
# The handlers of a constructor's function-try-block run once the members of its
# object are destroyed, so none may name one, and throw the exception again
# where they end, which a constructor declared not to throw may not let happen.
refuse constructor_try_block \
    "constructor_try_block.cpp:9:23: error [unsupported-semantics]: verified function 'Meter::Meter' has a body this implementation cannot state as a value: a handler of its function-try-block names 'reading' at line 13, and the bases and members of the object are destroyed before the handler runs, so referring to them there is undefined behavior (C++ [except.handle], SPEC.md EXCEPT-001, CLASS-015)" \
    "constructor_try_block.cpp:20:23: error [unsupported-semantics]: verified function 'Quiet::Quiet' has a body this implementation cannot state as a value: it throws at line 24, and 'Quiet' is declared not to throw"

# SPEC: TRUSTED-010, CLASS-004
# A request for access at the opening of a constructor's function-try-block is
# read as one: the constructor is refused for the pointer it takes, and Clang is
# handed nothing of the request.
refuse constructor_try_block_request \
    "constructor_try_block_request.cpp:18:23: error [unsupported-semantics]: verified constructor 'Resetter::Resetter' is not verified by this implementation: its parameter 'p' has type 'unsigned int *'"
if grep -qF 'error [cpp-semantic]' "$run/constructor_try_block_request.log"; then
    echo "a request in a constructor's function-try-block was left to C++" >&2
    cat "$run/constructor_try_block_request.log" >&2
    exit 1
fi

# SPEC: CLASS-006, CLASS-015
# During construction the object's dynamic type is the constructor's class.
# Where that class is abstract, a virtual call on the object, or any member call,
# may reach a pure virtual function, so it is refused.
abstract="whose class is abstract: a virtual call that reaches a pure virtual function while the object is constructed is undefined behavior (C++ [class.abstract], SPEC.md CLASS-015)"
refuse constructor_virtual_call \
    "constructor_virtual_call.cpp:11:23: $unmodeled: it calls virtual function 'Meter::scale' on the object it constructs, $abstract"
refuse constructor_polymorphic_member_call \
    "constructor_polymorphic_member_call.cpp:16:23: $unmodeled: it calls member function 'Meter::doubled' on the object it constructs, $abstract"
