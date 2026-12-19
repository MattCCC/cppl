#pragma once

#include "cppl/diagnostics/diagnostic.hpp"

#include <cstddef>
#include <string>
#include <string_view>

namespace cppl::diagnostics {

// Render analysis-only nominal declarations using their source spelling.
// Clang may print the fully qualified name or the imported alias, including
// nested template arguments. Neither spelling is part of the runtime ABI.
inline void restore_projected_names(std::string& message) {
    const auto identifier_at = [&](std::size_t offset) {
        if (offset >= message.size())
            return false;
        const auto c = static_cast<unsigned char>(message[offset]);
        return c == '_' || c == '$' || c >= 128 || (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') ||
               (c >= 'A' && c <= 'Z');
    };
    // A Law declared in a class is a member of it under a name of its own
    // (frontend `kClassLawWord`), which the author knows by the Law's.
    constexpr std::string_view class_law = "__cppl_law_";
    for (std::size_t at = message.find(class_law); at != std::string::npos; at = message.find(class_law, at)) {
        message.erase(at, class_law.size());
    }
    for (std::size_t at = message.find('$'); at != std::string::npos; at = message.find('$', at + 1)) {
        if (at != 0 && identifier_at(at - 1))
            continue;
        constexpr std::string_view prefix = "$math::";
        if (message.compare(at, prefix.size(), prefix) == 0) {
            const auto start = at >= 2 && message.compare(at - 2, 2, "::") == 0 ? at - 2 : at;
            message.erase(start, at - start + prefix.size());
            at = start;
        }
        const auto token = [&](std::string_view name) {
            return message.compare(at, name.size(), name) == 0 && !identifier_at(at + name.size());
        };
        if (token("$Z") || token("$N") || token("$Seq") || token("$Set") || token("$Map")) {
            message[at] = '@';
        } else if (token("$ol")) {
            message.replace(at, 3, "old");
        }
    }
}

// Only diagnostics originating in an analysis projection pass through
// this function. Source syntax diagnostics may quote a reserved token
// verbatim to explain why it cannot be written in user code.
inline void restore_projected_names(Diagnostic& diagnostic) {
    restore_projected_names(diagnostic.message);
    for (auto& note : diagnostic.notes)
        restore_projected_names(note.message);
}

} // namespace cppl::diagnostics
