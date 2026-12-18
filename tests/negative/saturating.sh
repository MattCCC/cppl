#!/usr/bin/env bash
# SPEC: ARITH-015, ARITH-016, ARITH-017, ERASE-003
set -euo pipefail
source "$(dirname "$0")/../support/integer_policies.sh"
integer_client saturating "$@"

# None of the three operations may be replaced by a wrap, an endpoint
# selected from the residue, or a clamp in the wrong direction.
refuse 'does not satisfy its contract' <<'CPP'
#include <cppl/saturating.hpp>
verified int wrong()
    ensures (result == -2147483647 - 1)
{
    return cppl::Saturating<int>::add(2147483647, 1);
}
CPP

refuse 'does not satisfy its contract' <<'CPP'
#include <cppl/saturating.hpp>
verified unsigned wrong()
    ensures (result == 4294967295u)
{
    return cppl::Saturating<unsigned>::sub(0u, 1u);
}
CPP

refuse 'does not satisfy its contract' <<'CPP'
#include <cppl/saturating.hpp>
verified int wrong()
    ensures (result == 127)
{
    return cppl::Saturating<signed char>::mul(100, -2);
}
CPP

refuse 'does not satisfy its contract' <<'CPP'
#include <cppl/saturating.hpp>
verified int wrong()
    ensures (result == -2147483647 - 1)
{
    return cppl::Saturating<int>::mul(-2147483647 - 1, -1);
}
CPP

refuse 'does not satisfy its contract' <<'CPP'
#include <cppl/saturating.hpp>
verified int wrong()
    ensures (result == -128)
{
    return cppl::Saturating<signed char>::mul(-5, 2);
}
CPP

reject_non_integers saturating Saturating
