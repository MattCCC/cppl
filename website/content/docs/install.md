# Install C++L

Get the compiler, formatter and language server running on your machine, then verify a small program.

## Before you begin

The documented, tested baseline for the 1.2.0 development snapshot is Linux x86_64 (Ubuntu 24.04), LLVM/Clang 22.1.8 and GCC 13.3's libstdc++. macOS and Windows configurations exist but are not part of that tested release baseline. Check the original installation guide for the exact requirements of the revision you use.

You need Git, CMake 3.25 or newer, Ninja, and LLVM 22 with its development files (including libclang and `clang-c/Index.h`). An existing Clang installation alone may not include those files.

## Option A: Download a published release

Visit [GitHub Releases](https://github.com/MattCCC/cppl/releases) and choose an archive for your platform. Read its release notes first; development versions are not necessarily published archives.

Download the corresponding checksum and verify it before installing. If a release supplies a GitHub attestation, verify that too. In the following commands, replace `VERSION` with the actual archive version:

```sh
archive=cppl-VERSION-Linux-x86_64.tar.gz
sha256sum -c "$archive.sha256"
gh attestation verify "$archive" --repo MattCCC/cppl
```

Inspect the archive and extract it to a location you control. Keep the matching LLVM installation available. The archive does not bundle LLVM. A checksum or attestation establishes provenance, not proof soundness.

## Option B: Build from source

```sh
git clone https://github.com/MattCCC/cppl.git
cd cppl
# Select a published release tag, or dev to evaluate development work.
# For a typical Linux installation, adjust LLVM_ROOT if necessary.
export LLVM_ROOT=/usr/lib/llvm-22
CXX="$LLVM_ROOT/bin/clang++" cmake --preset release
cmake --build --preset release
ctest --preset release
cmake --install build/release --prefix "$HOME/.local" --strip
export PATH="$HOME/.local/bin:$PATH"
cppl --cppl-version
```

The Clang used to analyse C++ must match the one used to compile it. Do not ignore a mismatch warning. If LLVM has moved, consult the source installation guide for the driver and library overrides.

## Your first program

Save this as `hello.cpp`:

```cpp
#include <iostream>

verified unsigned clamp(unsigned x)
    ensures (result <= 10u)
{
    if (x <= 10u)
        return x;
    return 10u;
}

int main() {
    std::cout << clamp(17u) << '\n';
}
```

```sh
cppl -std=c++20 hello.cpp -o hello
./hello
```

Expected output: `10`. Now replace `return 10u;` with `return x;` and compile again. The stated bound no longer holds for all inputs. This is a deliberately broken example, not a compiler diagnostic transcript.

## What was installed?

| Tool | Purpose |
| --- | --- |
| `cppl` | Compile and verify code using a Clang-compatible command line. |
| `cppl-format` | Format C++L code in its canonical style. |
| `cppl-lsp` | Connect an editor to language services. |

See the [editor integrations](https://github.com/MattCCC/cppl/tree/dev/editors) for setup. Continue with [Writing your first verified code](/docs/developer_guide/).
