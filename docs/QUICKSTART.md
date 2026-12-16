# Your first proof

This page takes a few minutes: you verify one function, break it, and read why the
compiler refuses it. Install C++L first ([`INSTALL.md`](INSTALL.md)), and use the
documents of the release you install.

## 1. Check the compiler

```sh
cppl --cppl-version
cppl-dev doctor
```

`cppl-dev doctor` gives the compiler one function to accept and one to refuse, and
says whether it did (not on Windows).

## 2. State a property and verify it

Save this as `bounded.cpp`:

<!-- cppl-example: verify -->

```cpp
verified unsigned bounded(unsigned x)
    ensures (result <= 10u)
{
    if (x > 10u) {
        return 10u;
    }
    return x;
}
```

```sh
cppl prove -std=c++20 bounded.cpp
```

Each line names one proof obligation and how it ended. All of them should be
`PROVEN`: for every `x` there is, the result is at most 10.

Compile it as you would any C++. The contract is checked now and leaves nothing in
the object:

```sh
cppl -std=c++20 -c bounded.cpp -o bounded.o
```

## 3. Break it

Change `return 10u;` to `return 11u;` and ask again:

```sh
cppl prove -std=c++20 bounded.cpp
cppl explain -std=c++20 bounded.cpp
```

The compiler exits with an error and lists an obligation as `UNRESOLVED`. `explain`
shows what it had to prove, what it could assume and, where it finds one, an input
for which the claim is false. The fix is in the code: a weaker contract, or a
`trusted` claim, would only hide the mistake.

## 4. Start a project

- [`ai/starter/`](../ai/starter/) is a small application built by Make, and
  [`ai/starter-cmake/`](../ai/starter-cmake/README.md) the same one built by CMake.
  Both verify a core and check their input before they call it.
- [`ai/showcase/`](../ai/showcase/README.md) shows four defects C++ compiles and C++L
  refuses.

Only what you state and mark `verified` is proven; keep your tests for the rest.

Next: the [developer guide](DEVELOPER_GUIDE.md), the [cookbook](COOKBOOK.md),
[troubleshooting](TROUBLESHOOTING.md) and the [FAQ](FAQ.md).
