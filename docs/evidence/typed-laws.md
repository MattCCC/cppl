# Typed Law acceptance for 1.2.0

This register supplements [RFC 0050](../rfcs/0050-typed-law-replay.md).
Open entries describe required checks. A successful specialization does
not close a row. A dash means no independently verified result recorded.

| Requirement and SPEC | Example and baseline gap | Required path | Judgment or Rocq | Positive | Negative | Mutation | Replay | State |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A1 SCHEMA-001,066 | A to B and A to A share a map | math_mode and typed certificate | telescope | distinct results | sort confusion | change slot | — | Open |
| A2 SCHEMA-003 | level u+1 refused | checked level expressions | successor | successor | self type | wrap | — | Open |
| A3 SCHEMA-004,066 | P implies Q cannot bind P | structural deduction | substitution of propositions | prop_compose | excluded middle | decide P | — | Open |
| A4 SCHEMA-002 | flattened positions lose type slots | simultaneous typed substitution | weakening | rename and permute | loose reference | wrong depth | — | Open |
| B1 SCHEMA-004,066 | binary operations refused | typed application | congruence | binary_congruence | invalid_identity | omit argument | — | Open |
| B2 SCHEMA-004 | lambda and higher-order arguments specialized | typed beta reduction | substitution | composition | capture | swap actuals | — | Open |
| B3 SCHEMA-004 | operation field loses dictionary identity | nominal projections | field typing | dictionary reuse | wrong instance | change field | — | Open |
| B4 SCHEMA-003,009 | family, Pi and Sigma specialized | dependent telescope | instantiation | dependent pair | stale index | omit index | — | Open |
| B5 SCHEMA-010,011 | subtype and Fin guards projected | dependent domains | transport | sized cast | reverse proof | drop guard | — | Open |
| B6 FORALL-001, EXISTS-001 | hidden binder refused | fresh scope | universal introduction | quantified congruence | witness escape | capture | — | Open |
| C1 SCHEMA-006 | helper source absent | check definition telescope | typed reduction | total helper | dead arm | erase arm | — | Open |
| C2 SCHEMA-007, INDUCT-001 | constructors projected to tags | match and induction | elimination | chain | missing base | exchange branches | — | Open |
| C3 SCHEMA-012 | quotient proofs siblings | bind auxiliary obligations | equivalence and respect | congruent lift | missing proof | cycle | — | Open |
| C4 SCHEMA-013,014, CXXTYPE-016 | projected domain witnesses | checked arithmetic and observations | definedness | present key | wrong key | drop witness | — | Open |
| D1 SCHEMA-001,067 | general proof lost at projection | typed identity and use | universal elimination | binary_reordered | missing premise | swap same-sort slots | — | Open |
| D2 SCHEMA-067, TU-004 | interface only transports projection | typed interface and cache | closure | two units | stale dependency | replace target | — | Open |
| D3 SCHEMA-068,069 | replay lacks graph correspondence | typed reduction or certified graph | valuation | nested calls | missing key | reverse guard | — | Open |
| E1 SCHEMA-067 | ordinary format lacks type slots | versioned evidence | canonical decode | round trip | bad length | change version | — | Open |
| E2 SCHEMA-067 | rechecker sees projection only | cppl-recheck | checked reduction | standalone | corrupt proof | remove dependency | — | Open |
| E3 SCHEMA-068 | external model covers maps only | formal/rocq and audit | soundness and limits | differential | exhausted | off by one | — | Open |
| E4 SCHEMA-008 | C++ proof erasure | driver and ABI | erasure | native main | failed emission | leave proof | — | Open |
| D4 SCHEMA-067 | repeated proof storage | sharing benchmark | reference count | 1/100/1000 | invalidation | change dependency | — | Open |

## Importer obligations

SCHEMA-041–048 concern correspondence and accounting. SCHEMA-049–062
concern model obligations. SCHEMA-063–065 require proof reconstruction
and binding to the original input. The importing tools own those checks.
No kernel replay here counts an upstream declaration or modifies intake.
