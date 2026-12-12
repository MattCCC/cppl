// The public contract of twice.mm, proven there and recorded in its
// verification interface. A unit that includes this header may use the
// contract exactly when it imports that interface and is compiled in the
// language mode it was proven in (SPEC.md TUBOUND-005, RFC 0032 CLI-020).
#pragma once

verified int twice(int value)
    expects (value >= 0 && value <= 1000)
    ensures (result == value * 2);
