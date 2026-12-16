# CMake starter

A project with one verified function, built by CMake and tested by CTest. Create it
from a C++L source tree; an existing directory is refused:

```sh
sh ai/starter-cmake/create.sh ./my-application
cd my-application
cmake -S . -B build -DCMAKE_CXX_COMPILER=/absolute/path/to/cppl
cmake --build build
ctest --test-dir build --output-on-failure
```

`cppl` is the C++ compiler of the build, so a source it cannot verify is not built.
The tests check that the contract of `withdraw` is proven, not only that the source
compiles, and that the program checks its input before it calls `withdraw`.

Use a new build directory when you change compilers. Sources added to the executable
are verified when they are compiled; name the contracts that matter in a test like
`withdraw_is_proven`. Contracts used across sources need verification interfaces:
see `docs/DEVELOPER_GUIDE.md` in the C++L source tree.
