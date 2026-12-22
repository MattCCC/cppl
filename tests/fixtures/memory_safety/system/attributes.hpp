// A header included as a system header (-isystem) whose macros expand to
// attributes. libclang reads no tokens of an attribute a macro of another
// file expands to, so the resource lowering cannot tell what one declares,
// `noreturn` among what it may: it refuses a function with one, defined or
// called (SPEC.md MEM-052, MEM-058).
#pragma once

#define CPPL_FIXTURE_NORETURN [[noreturn]]
#define CPPL_FIXTURE_NODISCARD [[nodiscard]]
