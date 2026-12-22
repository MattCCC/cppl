# Starter C++L application

Requires the matching CPPL compiler, a supported host/toolchain and Make.
Install the application skills from the same release and record the revision
in your project documentation. Start with `cppl --cppl-version`.

```sh
make check          # verify without producing a binary
make prove          # print obligation verdicts
make explain        # inspect unresolved obligations
make test           # compile and exercise valid/invalid boundary inputs
make trust          # compile and write build/trust.json
```

Set `CPPL=/absolute/path/to/cppl` when it is not on PATH. Set CXXFLAGS,
CPPFLAGS and LDFLAGS for your project; do not use flags that disable verification.
The Makefile targets a POSIX shell and a supported native host.

The `withdraw` contract is statically checked; `main` remains ordinary C++.
The explicit check in `main` enforces the caller precondition at runtime. No
hidden runtime precondition enforcement is implied by `verified`. This small
example does not prove the correctness of `main`, the C library, or the whole
program. Review the proof and trust reports for the actual compiler revision.
