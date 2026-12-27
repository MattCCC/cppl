# Default indices in proof-only refinement applications

Accepted for C++L 1.2.0. [REFINE-066 and REFINE-067](../SPEC.md#177-indexed-refinements)
and ERASE-019 govern the meaning. [Grammar §16](../GRAMMAR.md#16-indexed-refinements)
admits an empty argument list.

```cpp
type Low(unsigned k = 5u) = unsigned where (self < k);
law below(Low<> i) proves (i < 5u);
```

The Law states exactly the membership it would state with `Low<5u>`.
The alias keeps its C++ default in both programs. The predicate takes
all indices explicitly. Resolve the family through Clang before filling
omissions, since even a qualified spelling can refer to a different
declaration in another scope. Copying an initializer to a use could
also rebind names. Complete the index vector before specializing the
predicate, using the same conversions and substitution as for written
arguments. No new proof rule or runtime representation is needed.

The default itself needs a separate structural check. An integral
expression over literals and earlier integral parameters using built-in
operations needs no lookup at substitution. Inspect even discarded
operands. A call or an overloaded operation can cause instantiation
even when the final value is a constant. Ordinary C++ templates keep
their existing checks. Symbolic indices still require the complete
argument list. Future expression forms must establish the same
properties at the same boundary.
