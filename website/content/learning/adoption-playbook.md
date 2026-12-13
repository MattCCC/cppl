## Pick one high-value boundary

Choose code whose desired behavior is already understood: bounded arithmetic, input normalization or a local state transition. Avoid starting with a large subsystem that combines unknown library effects, concurrency and external calls. Keep the existing C++ tests and build targets.

## Measure before and after

Record the native compiler and flags, the baseline tests and runtime behavior. Add a precise contract to a small supported function and use the same toolchain for analysis and native compilation. Keep the actual verification report and inspect its trust closure. Do not claim whole-project verification from a handful of verified functions.

## Keep policy separate from coverage

A function-level contract and the memory-safety profile are distinct. The development changelog describes profile infrastructure but also says that checked runtime-definition coverage is not yet available at the reviewed revision. A profile refusal is not automatically a finding of a memory bug. Read the [current source status](/docs/status/) before enabling new policies.

## Integrate incrementally

Make one change at a time: contracts, verified callees, trusted boundaries and eventually additional proof structure. Preserve the ordinary C++ interface where supported. Add a deliberate negative test for a new contract, and re-run integration tests around unverified callers. Do not treat generated proof evidence as a substitute for review.

## Done when

A release can state exactly which units and claims were checked, against which source and toolchain, and which code was deliberately outside the guarantee.
