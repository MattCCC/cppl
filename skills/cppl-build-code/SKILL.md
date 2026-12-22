---
name: cppl-build-code
description: Build and verify C++L applications with the cppl compiler, configure CI, preserve compilation flags, use trust reports and manage verified interfaces across translation units and native linking.
---

# Build and verify C++L applications

Use the application's existing build system. Identify the compiler via
`cppl --cppl-version` and inspect actual build flags (for example via
`compile_commands.json` when the build provides it). Consult the corresponding
`INSTALL.md`, `COMPATIBILITY.md`, `STATUS.md`, `DEVELOPER_GUIDE.md` sections 15,
18 and 19, and `TRUST.md` in the matching CPPL source revision (upstream:
https://github.com/MattCCC/cppl). Do not assume the documented latest CLI exists
in every installed build.

## Compile and inspect

The documented 1.2.0 CLI takes Clang arguments. For a standalone translation
unit, representative commands are:

```sh
cppl check -std=c++20 example.cpp
cppl prove -std=c++20 example.cpp
cppl explain -std=c++20 example.cpp
cppl -std=c++20 -c example.cpp -o example.o --cppl-trust-report
cppl -std=c++20 -c example.cpp -o example.o --cppl-emit-trust-report=example.json
```

Use the project's original standard, include paths, target, preprocessor
macros, optimization and semantic flags rather than blindly copying these.
`check`, `prove` and `explain` are read-only verification commands; remove
CPPL file-emission options from them. Use the actual build for native objects,
interfaces and JSON reports. Do not substitute ordinary Clang compilation for
verification. Check exit status without masking it in pipelines or scripts.

## Multiple translation units

Follow the documented declaration/definition and verified-interface workflow.
For builds that support it, a provider compiled with
`--cppl-emit-interface=provider.cppli` produces an interface for a consumer
compiled with `--cppl-import-interface=provider.cppli`. Use the matching
provider object and interfaces in the documented verified link workflow;
inspect link binding and trust reports. Do not treat an imported declaration
as checked merely because ordinary native linking succeeded.

Track interfaces, headers, transitive imports, toolchain versions, target,
semantic configuration and provider objects as build dependencies according to
the guide. Regenerate artifacts when their inputs change. Use unique output
paths per unit/configuration; do not share stale artifacts across toolchains,
branches or parallel jobs. Never edit generated evidence or trust reports to
satisfy a gate. For evidence replay, follow the matching guide section 19.10
and check that the corresponding rechecker actually exists; replay does not
establish source/runtime correspondence by itself.

## CI gate

- Pin the supported compiler/toolchain revision and C++ mode; record actual
  version and platform. Keep ordinary runtime tests, fuzzing and sanitizers.
- Compile every intended verified translation unit with its real flags; enforce
  nonzero exit on failed required verification. Link using the appropriate
  checked-interface path where applicable.
- Capture trust reports for the actual compiled inputs. Review intended claim
  coverage, dependency identities and the project's approved trust boundaries;
  fail closed on missing reports, required unresolved claims or unauthorized
  trust changes. Do not hard-code a report schema without checking its version.
- Keep representative positive and negative verification tests. Require the
  intended diagnostic, not simply any nonzero exit from the negative example.
- Avoid new parallel build systems, unnecessary dependencies and duplicated
  verification logic. Use the existing CI infrastructure.

Report commands, compiler identity, successful/failed units, proof and trust
results, native tests, artifacts and any unsupported build or replay checks.
A successful native link is not a complete assurance result; a proof report
alone does not establish all runtime behavior or release readiness.
