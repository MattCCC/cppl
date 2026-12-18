---
name: cppl-rocq
description: Navigate, edit, profile and validate C++L Rocq proofs, module dependencies and assumption audits under formal/rocq.
---

# Rocq development

Read the applicable proof, engineering and CI rules in docs/agent/rules/
and the development loop in tools/formal/README.md. Follow formal-core
and kernel skills when those semantics are involved.

1. Use `bash scripts/cppl-context rocq changed` and `module NAME` to locate
   declarations. Read `theorem Module.name` first and `proof Module.name`
   when its body matters. Inspect source for local notation, section variables,
   implicit arguments, obligations or ambiguous results.
2. Use `deps` and `users` for direct neighbors and `impact` for reverse closure.
   Treat snapshots and approximate matches as navigation only. The scheduler
   and affected-test selector decide what to build. Generic graph tools can
   misread .v as Verilog.
3. Preserve statements and assumption boundaries. Never add admits, axioms,
   parameters or disabled checks to close a proof. Investigate mismatches
   against the intended statement. Edit generators at their source.
4. Iterate with `make ci-fast SCOPE=formal` on the pinned toolchain. The quick
   tier skips proof bodies in unchanged modules. Use `make rocq-module MODULE=Name`
   for full compilation of one module and its dependencies. Run
   `make ci-affected SCOPE=formal` after completing a module.
5. Before integration run `make coq` for full compilation and assumption audit,
   and `make ci-native-kernel` for native gates. Preserve project CI requirements.
   Report the exact tier, failures and missing checks. Navigation, timings and
   quick checks never establish proof status.
