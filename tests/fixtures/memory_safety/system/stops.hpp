#pragma once

// A function a header declares not to return, at an offset of this file at
// which a unit that includes it can have a verified function: the attribute is
// this one's alone (SPEC.md DECLCOVER-021).
[[noreturn]] void stops();
