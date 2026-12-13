# What's new in C++L

A developer-oriented summary of the documented V1 series. For exact changes, versioned artifacts and migration details, use the original changelog and published GitHub releases.

## 1.2.0 development series

The reviewed development snapshot extends 1.1.0 in several practical areas:

- **Memory-safety profiles and nullable pointers:** work on profile policies, reporting and guarded access. Profile infrastructure alone does not guarantee checked memory safety for arbitrary code.
- **Integer arithmetic:** quotient-bound reasoning and checked arithmetic builtins provide more ways to state and establish arithmetic safety.
- **Interoperability:** RFCs define further work on Clang integration and explicit boundaries.
- **Versioned verification:** earlier verification interfaces and proof caches are not silently reused under changed semantics.

Explore [RFC 0031–0035 in the RFC archive](/rfcs/) for the actual designs. The [status page](/docs/status/) describes how to interpret implementation coverage. A development version may not yet be a published release.

## 1.1.0

The first extension of V1 widened the verified subset, including selected inheritance and base-conversion cases. It also changed the proof kernel and verification interface versions. Support for a particular object operation is still conditional on its documented restrictions; dynamic type tests and other unmodeled operations remained outside coverage. Consult the original changelog for the full feature and compatibility record.

## 1.0.0

The V1 baseline establishes the initial verified subset and the workflow from specifications to checked evidence and ordinary native code.

## Upgrading an existing project

1. Read the full changelog and install the matching compiler and LLVM version.
2. Rebuild affected verification interfaces and caches; do not carry assurance artifacts across incompatible versions.
3. Re-run verification, tests and trust-report review.
4. Check whether a formerly supported operation or assumption now has different documented constraints.

[Browse published releases](https://github.com/MattCCC/cppl/releases) for downloads and release tags. This overview intentionally leaves compiler-internal changes in the source changelog.
