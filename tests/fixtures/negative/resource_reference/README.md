# Records the reference resource checker must not accept

Each file is one record of a resource check, as a compile under the
memory-safety profile writes it when `CPPL_CAPTURE_RESOURCE` names a file
(`compiler/driver/src/resource_capture.cpp`), with one change written into it.
`tests/formal/resource-reference.sh` gives each to the reference checker
(`resource/reference`, extracted from `formal/rocq/ResourceReference.v`) and
requires the exit status its name states:

- `NAME.disagreement.records`: exit 1. The record states a native verdict that
  accepts, within what the model's procedure transcribes, a certificate the
  procedure refuses; or the record cannot be read.
- `NAME.agreement.records`: exit 0. The procedure refuses the certificate and
  the native verdict the record states does not accept it within the
  procedure's slice.

In neither case may the reference checker accept the certificate.

The records come from two programs. `covered_value` is
`tests/fixtures/memory_safety/covered_value.cpp`, whose certificate owes the
kernel nothing. `shared` is the unit below, whose second body owes the kernel
one proposition (the divisor is not zero), discharged by evidence obligation 0:

```cpp
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned shared(unsigned x, unsigned d)
{
    if (d > 0u) {
        return x / d;
    }
    return 0u;
}
```

| Record | From | The change | Why it is refused |
| --- | --- | --- | --- |
| `discharge.disagreement` | `shared` | the discharge names evidence obligation 1 | the evidence has no such obligation (MEM-020) |
| `context.disagreement` | `shared` | the discharge names context member 0 | that member is not the proposition owed (MEM-020) |
| `relative.disagreement` | `shared` | the obligation rests on one premise | evidence relative to a premise is no entry of the oracle (MEM-022) |
| `closure.disagreement` | `shared` | the goal's outermost binder is a 64-bit type | the goal is not the closure over the function's logical types (MEM-020) |
| `edge.disagreement` | `covered_value` | the last edge proof is removed | an edge has no proof (MEM-016) |
| `calculus.disagreement` | `covered_value` | the binding names `cppl-resource-0.3.0`, the version before | not the calculus of the model (MEM-021) |
| `kernel.disagreement` | `covered_value` | the binding names `cppl-kernel-0.18.1` | not the kernel of the evidence the record carries (MEM-021) |
| `core.disagreement` | `covered_value` | the binding names `cppl-core-0.18.1` | not the core of the evidence the record carries (MEM-021) |
| `operation.disagreement` | `covered_value` | the `End` is a `Write` | the node's proof does not fit the operation (MEM-017) |
| `saved.disagreement` | `covered_value` | variable 1, in which the `Read` saves the old value of an `unsigned`, is a boolean | an old value is saved in a variable of its own type (MEM-020) |
| `version.disagreement` | `covered_value` | the record's version is 2 | the reader knows version 1 only |
| `truncated.disagreement` | `covered_value` | the record stops after 2000 bytes | it cannot be read |
| `imported.disagreement` | `covered_value` | the last edge proof is removed, and the verdict is Conditional on an imported summary | refused as `edge`, and that verdict is within the procedure's slice |
| `rejected.agreement` | `covered_value` | the last edge proof is removed, and the verdict is Rejected | both refuse |
| `boundary.agreement` | `covered_value` | the last edge proof is removed, and the verdict is Conditional on a trusted boundary | refused as `edge`; a trusted boundary is outside the procedure, which refuses every `Assume` |
