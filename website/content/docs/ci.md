# Run checks locally

If you are contributing to the C++L compiler, run the same build-system checks locally that the CI workflows use. You do not need to understand the full CI configuration to make a first contribution.

## The everyday workflow

From the repository root, after setting up the compiler toolchain:

| Command | When to use it |
| --- | --- |
| `make check` | After a normal edit: formatting, changed-file lint, build and tests. |
| `make ci` | Before pushing: the native CI profile for your host. |
| `make ci-full` | Before larger changes: all CI environments available locally. |
| `make check-full` | When whole-repository lint is appropriate. |

Use the repository's presets rather than creating a parallel build configuration. If LLVM is not found, review [installation requirements](/docs/install/).

## What makes a good test?

A positive example shows a valid claim is accepted. A negative example shows a false claim or unsupported behavior is refused. A regression test preserves the reason an earlier bug must not return. For proof-kernel changes, malformed evidence deserves special attention.

## Working on this website instead?

The website is independent of the C++ compiler build. With Node.js 26 or newer, from the `website/` directory:

```sh
npm ci
npm test
npm run test:integration
npm run build
```

The production website imports its technical references from Git. Read the website README for build details. The original Local CI document is the authoritative reference for sanitizers, presets, resource limits and the compiler's complete validation gates.
