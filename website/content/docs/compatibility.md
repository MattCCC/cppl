# Where C++L works

C++L is designed to work with existing C++ code and its native toolchain. The verified subset and the tested environment are narrower than the full language vision.

## The tested baseline

The 1.2.0 development documentation identifies Linux x86_64 with Ubuntu 24.04, LLVM/Clang 22.1.8 and GCC 13.3 libstdc++ as the tested release environment. Ordinary source compatibility extends from C++98/03 through Clang 22’s C++26 mode. The verification matrix covers C++17, C++20, C++23 and C++26. Check the current source matrix before depending on another configuration.

| Question | Practical answer |
| --- | --- |
| Can I keep existing C++ code? | Supported ordinary C++ is compiled as C++; it does not automatically gain proof guarantees. |
| Can I use my usual build system? | The compiler follows a Clang-style command line. Start with one target and verify its flags. |
| Can I use a standard library? | Ordinary C++ can; verified uses require supported models and obligations. |
| Does it preserve the ABI? | Proof erasure targets ordinary C++; there is no separate ABI guarantee beyond the relevant Clang toolchain. |
| Will it work on Windows or macOS? | Do not treat available CI configurations as evidence of tested release support. |

## Adopt it incrementally

Start with a deterministic leaf function, such as a bounds check or money calculation. Keep the surrounding code unchanged. Verify the small function, review its trust report and test it through its real call sites. Expand verification only as supported models and contracts allow.

The language specification describes target semantics. An RFC is a design document, not a promise that a released compiler accepts every form it describes. The [project status](/docs/status/) is your starting point for feature availability.

## Things to watch

Match the LLVM installation used for analysis and compilation. Rebuild proof interfaces and caches when changing compiler versions; the documented format and verification semantics can change between versions. Do not assume compatibility for concurrency, dynamic runtime type queries, extended floating-point types or every standard-library operation.

Read the original compatibility specification for precise definitions of source, toolchain, ABI and cross-translation-unit compatibility.
