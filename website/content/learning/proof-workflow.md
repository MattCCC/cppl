## Start from a proposition

A reusable law states something you intend to hold. A proof provides evidence, rather than a runtime test. Begin with a precise statement and identify any premises. For example, identity at zero needs the premise that its input is zero.

```cpp
pure unsigned identity(unsigned x) {
    return x;
}

law identity_at_zero(unsigned x)
    expects (x == 0u)
    proves (identity(x) == 0u);

proof identity_at_zero_holds(unsigned x)
    proves (identity_at_zero(x))
{
    assume h : x == 0u;
    rewrite h;
    refl;
}
```

This is the pattern in the development fixture `proof_let.cpp`. `assume` names the existing premise, `rewrite` uses its equality and `refl` closes the resulting equality. It is not permission to assume a new arbitrary fact.

## Decompose the problem

When a goal is not an immediate equality, determine what the goal would need to become. Prove a useful intermediate proposition with `let`, then use that evidence. When using a conditional lemma, discharge its premise; a conclusion does not come for free. When an expression has several cases, each relevant case needs evidence.

## Diagnose failures

Ask whether the proposition is false, whether its premises are missing, whether a machine operation is undefined, or whether the construct is not modeled. A failure to find evidence is not necessarily a counterexample. An unsupported construct is not an invitation to add `trusted law`.

## Done when

Open the `let` lesson and explain why removing `exact h` from the nested proof leaves an obligation. Then follow the linked fixture and compare the entire test to the shortened teaching excerpt.
