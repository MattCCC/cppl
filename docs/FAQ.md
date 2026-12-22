# Frequently asked questions

**What is the difference between CPPL and C++L?** CPPL is the project and its
verification platform: the compiler tools, the proof kernel, the verification IR
and the mathematical library. C++L (C++ with Laws) is the C++ language extension
you write, and it is the only language CPPL supports today. Other languages are an
architectural direction, not a feature
([`ARCHITECTURE.md`](ARCHITECTURE.md#platform-and-language-frontends)).

**Does C++L replace C++?** No. It adds laws, contracts and proofs to C++, checks them
when it compiles, and removes them. What runs is ordinary C++ with an ordinary ABI.
[`COMPATIBILITY.md`](COMPATIBILITY.md) lists what is supported.

**If my program compiles, is it verified?** Only what you marked and stated is.
Ordinary C++ compiles as before and nothing is proven of it. `cppl prove` lists every
obligation and how it ended, and a trust report says what each proof rests on
([`TRUST.md`](TRUST.md)).

**Does `verified` check preconditions when the program runs?** No. Verified callers are
checked when they are compiled. Ordinary code that calls a verified function has to
check the precondition itself, as it does for any function.

**Does `UNRESOLVED` mean my code has a bug?** Not always. The claim may be false, a
premise may be missing, or the automation may not find the proof. `cppl explain` shows
the goal, what was assumed and, where one was found, an input that breaks the claim.

**What should I do when a proof does not go through?** Read the counterexample first.
Then split the claim, state a Law, or write the proof
([developer guide, 5](DEVELOPER_GUIDE.md#5-explicit-proofs-and-logical-expressions)).
Marking the claim `trusted` makes it an assumption: every proof that uses it is
reported as resting on it.

**Can I drop my tests and sanitizers?** No. They cover the code you did not verify, the
libraries and the toolchain, none of which a contract speaks of.

**Does C++L prove memory safety?** Not of a whole program in this release.
[`STATUS.md`](STATUS.md) says what is checked, and under which options.

**Is it ready for production?** [`README.md`](../README.md), "Status", and
[`STATUS.md`](STATUS.md) give the current answer.

**Do I need an AI assistant or a network connection?** No. The compiler and its tools
work offline and send nothing. The [AI toolkit](../ai/README.md) and
[`cppl-mcp`](../tools/cppl-mcp/README.md) are optional, and the agent you connect to
them has its own rules on what it sends.

**Does it work with CMake?** Yes: `cppl` takes the place of `clang++`. Start from the
[CMake starter](../ai/starter-cmake/README.md). Contracts used across sources need
verification interfaces
([developer guide, 15](DEVELOPER_GUIDE.md#15-organizing-cl-code-in-hhpp-and-cpp)).
