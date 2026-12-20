# RFC 0042 — Coroutine frames with immediate resumption

## Scope

EXPR-030, CONSTRUCT-082 through CONSTRUCT-084 and COVERAGE-073 require
the promise protocol and the frame lifetime. This model admits a closed
protocol. Clang must expose the actual promise methods and awaiter calls.
The model applies only to trivially copied scalar inputs and records of
scalars. A frame cannot borrow caller storage.

## Transitions

Allocation failure propagates before a result exists. On success the frame
contains the parameter copies and a trivial, stateless promise. The value
returned to the caller comes from the checked literal returned by
`get_return_object`. Initial and final suspension use `std::suspend_never`.

An awaiter either uses that standard protocol or checks false for readiness,
receives the handle without storing or publishing it, and returns false to
resume immediately. Its resume operation does nothing. Only private frame
values survive this transition. A true suspension with an outstanding
external handle needs a separate model of publication and destruction.

Each yield evaluates the argument once and calls a checked promise method
returning a ready awaiter. Completion evaluates the return operand and
passes it to a checked empty method. Neither operand is the return object.
Only nonthrowing method bodies of the checked forms are admitted. Arithmetic
in the operands owes ordinary definedness, even when discarded. Final
resume ends the promise and copies and releases the frame.

## Boundaries

Reject pure contexts, modified promise behavior, aliasing inputs, user
allocation functions in the promise, conversions with side effects, and
unrecognized transformations. No frame or handle is represented in the
kernel. Native lowering remains entirely Clang's.
