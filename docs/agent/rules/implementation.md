# 36. Implementation style

Prefer:

- modern C++
- strong types
- RAII
- explicit ownership
- exhaustive enums
- immutable IR where practical
- deterministic algorithms
- narrow interfaces
- structured errors
- explicit provenance
- small trusted modules
- short commits type: title
- All commits MUST use exactly one line.

Avoid:

- stringly typed proof logic
- magic integer tags
- hidden mutable globals
- implicit fallbacks
- unchecked casts
- duplicated sources of truth
- exception-driven normal proof flow
- clever kernel abstractions

No C++ source or header file exceeds 1000 lines: `.cpp`, `.hpp`, `.h`, `.cc`,
`.cxx`, `.hxx`, `.ipp`, `.inl` and `.tpp`, everywhere in the repository,
including tests, test support and fixtures. Markdown, the specification and
other files that are not C++ are exempt. A file is split by responsibility
before a change would take it over the limit, never by an arbitrary cut:

- Each new file is named for what it holds and stays well under the limit, so
  it has room to grow. It stays in the same directory and target; a split test
  keeps every case under its test name.
- What two of the new files need moves to a private header beside them, in a
  `detail` namespace; everything else stays local to the one file that uses it.
- Code moves verbatim. A split is never the occasion for a semantic change.
- `ci_filelength` (`cmake/ci/CheckFileLength.cmake`) enforces the limit in every
  test run, and no file is exempt from it.

Every translation unit and every header directly includes the header that
declares each name it uses. A header compiles from its own includes alone and
never leans on what its includers happened to include first. Both are enforced,
not advised:

- `misc-include-cleaner` runs in `lint`, and every finding is an error.
- `lint` analyzes each header as a main file with its owning component's flags
  (`cmake/HeaderChecks.cmake`). A header under `compiler/`, `kernel/`, `vir/`,
  `clang/`, `src/`, `tools/` or `tests/support/` that no component's
  `cppl_check_headers` owns fails configuration.
- `IgnoreHeaders` in `.clang-tidy` names only platform-internal headers
  (`sys/`, `bits/`, `mach/`, ...) whose public POSIX header is the portable
  spelling. A standard or project header is never added to it.
- `// IWYU pragma: keep` is for an include whose use the analysis cannot see,
  such as `<compare>` for a defaulted `<=>`, and for a POSIX name that glibc
  and macOS declare in different public headers (`mkdtemp`, the wait-status
  macros). There, each platform's header is included and kept, with a comment
  naming which platform needs which. Nothing else is kept.
- The Quality job lints on Linux, whose headers differ from macOS's, so a
  change to platform code is linted there too (`make ci-quality`, docs/CI.md).

---

# 37. Required review checklist

Before completing a significant change, verify:

```text
Does this change language meaning?
Does docs/SPEC.md need updating?

Does this change the TCB?
Does TRUST.md need updating?

Can this make a false theorem pass?
Can nontermination exploit this?
Can unsafe code exploit this?

Does runtime C++ still match the proof model?
Does erasure preserve behavior?

Does this affect C++ compatibility?
Does ARCHITECTURE.md need updating?
Does STATUS.md need updating?

Are negative tests included?
Are soundness regressions covered?

Does any C++ file now exceed 1000 lines (section 36)?
```

If any answer is uncertain, investigate before merging.

---

# 38. Core adversarial invariants

The repository should eventually maintain permanent tests proving that:

```text
False is not inhabitable

1 == 2 cannot be proven

proof objects cannot be forged

nontermination cannot prove arbitrary propositions

unsafe memory cannot manufacture proof evidence

trusted assumptions remain visible

ghost state cannot affect runtime behavior

erasure preserves runtime behavior

stale caches cannot preserve invalid proofs

unsupported C++ cannot silently become verified

solver failure cannot become proof success

AI output cannot bypass the kernel
```

These invariants matter more than superficial feature count.

---

