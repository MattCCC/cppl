# Application development with C++L

Use the application requirements and project-specific policies first. Locate
C++L documentation and skills from the exact compiler revision in use. Consult
STATUS.md before relying on advanced verification features. Treat the language
specification and grammar as authoritative; this file is not a specification.

- Express actual functional intent, not just easy-to-prove consequences.
- Keep runtime input checks and ordinary C++ behavior explicit. `expects` is
  not a runtime assertion; callers outside verified code must validate inputs.
- Do not weaken contracts or introduce trusted or unsafe boundaries merely to
  resolve a proof. Do not infer memory safety from a non-null check.
- Use `make check`, inspect `make prove` and run `make test` before reporting
  success. Use `make explain` for unresolved obligations.
- Report the exact proven claims and material trust dependencies. Do not claim
  that ordinary C++ or the whole program is proven from a successful build.
- Keep tests for runtime behavior and invalid input; they complement proof.
- Use the C++L compiler, not a fallback to plain Clang, for verified targets.
