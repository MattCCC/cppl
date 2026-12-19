#pragma once

// A defaulted `operator<=>` returns a `<compare>` category type, a use the
// include-cleaner does not see.
#include <compare> // IWYU pragma: keep
#include <cstdint>
#include <string>

namespace cppl::vir {

// Typed identities. VIR never uses a pointer, an address or a container
// position as a persistent identity (ARCHITECTURE.md 12, 17).

struct FunctionId {
    std::uint32_t value = 0;

    friend auto operator<=>(const FunctionId&, const FunctionId&) = default;
};

struct LawId {
    std::uint32_t value = 0;

    friend auto operator<=>(const LawId&, const LawId&) = default;
};

struct ProofId {
    std::uint32_t value = 0;

    friend auto operator<=>(const ProofId&, const ProofId&) = default;
};

struct ExprId {
    std::uint32_t value = 0;

    friend auto operator<=>(const ExprId&, const ExprId&) = default;
};

// Opaque stable identity resolved by the producer. The C++ adapter supplies
// a Clang USR (including overloads and specializations). Interchange uses
// module-qualified names. The historical field name is kept for compatibility.
struct SymbolId {
    std::string usr;

    [[nodiscard]] bool is_valid() const noexcept {
        return !usr.empty();
    }

    friend auto operator<=>(const SymbolId&, const SymbolId&) = default;
    friend bool operator==(const SymbolId&, const SymbolId&) = default;
};

} // namespace cppl::vir
