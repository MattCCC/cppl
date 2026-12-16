# Troubleshooting

Start with `cppl --cppl-version`: it names the compiler, the Clang it runs, and warns
when the two LLVMs it uses are not one release. `cppl-dev doctor` shows whether the
installation accepts and refuses what it should.

| What you see | What to do |
| --- | --- |
| `cppl` is not found | Put the `bin` directory of the installation on `PATH`, or name the compiler by its path ([`INSTALL.md`](INSTALL.md)). |
| A warning about two LLVM releases | Select one with `--cppl-clang=`, or rebuild against it ([`INSTALL.md`](INSTALL.md)). |
| CMake builds, but nothing is verified | CMake found another compiler. Configure a new build directory with `-DCMAKE_CXX_COMPILER=/absolute/path/to/cppl`. |
| `0 obligations`, or none you expected | The source states nothing to prove there. Check that the function is marked `verified` and has a contract. |
| `UNRESOLVED` | Run `cppl explain` with the same options. It shows the goal, the hypotheses and, where one was found, a counterexample ([developer guide, 18](DEVELOPER_GUIDE.md#18-reading-diagnostics)). |
| A counterexample | Run the function on it. If the result is wrong, fix the code. If the input is impossible, say so with `expects`. |
| "not supported" or "not modeled" | [`STATUS.md`](STATUS.md) says what this release covers. Keep that part ordinary C++ and verify around it. |
| An interface or evidence is refused | Another compiler release wrote it. Build the producer and the consumer again with the same one. |
| A proof rests on something unexpected | `--cppl-trust-report` names every trusted Law, `unsafe` block and library model ([`TRUST.md`](TRUST.md)). |
| A trust report is gone | The last compile failed, and a failed compile leaves no report. Fix it and compile again; do not bring the old report back. |

## Reporting a problem

`cppl-dev reproduce source.cpp repro` writes the source, the diagnostics and the
compiler's identity into a new directory, and `cppl-dev minimize` first removes the
lines the refusal does not need ([README](../tools/cppl-dev/README.md)). Read the
files before you share them: they can hold names, paths and code you did not mean to
publish.

If C++L accepts a claim that is false, do not open a public issue: follow
[`SECURITY.md`](../SECURITY.md).
