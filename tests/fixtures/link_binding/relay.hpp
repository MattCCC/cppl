// The contract of `relay.cpp`, proven through the contract `bounded.cpp`
// records for bounded_add: the interface of relay names that record among the
// records its claims rest on, so a link of relay must bind it too (SPEC.md
// BIND-004).
#pragma once

verified unsigned relay(unsigned x)
    expects (x < 50u)
    ensures (result < 200u);
