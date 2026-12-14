#pragma once

// Text protocol shared by the test observation and build binding. It records
// identities and premise order; it does not decide any logical judgment.
#include "cppl/artifact/evidence.hpp"

#include <cstddef>
#include <string>
#include <string_view>

namespace cppl::artifact {

// Match OCaml Printf %S byte for byte, including non-ASCII and control bytes.
inline std::string replay_quote(std::string_view value) {
    std::string out = "\"";
    for (char byte : value) {
        const auto c = static_cast<unsigned char>(byte);
        switch (c) {
            case '"':
                out += "\\\"";
                break;
            case '\\':
                out += "\\\\";
                break;
            case '\n':
                out += "\\n";
                break;
            case '\r':
                out += "\\r";
                break;
            case '\t':
                out += "\\t";
                break;
            case '\b':
                out += "\\b";
                break;
            default:
                if (c >= 32 && c <= 126) {
                    out += byte;
                } else {
                    out += '\\';
                    out += static_cast<char>('0' + c / 100);
                    out += static_cast<char>('0' + (c / 10) % 10);
                    out += static_cast<char>('0' + c % 10);
                }
        }
    }
    out += '"';
    return out;
}

inline std::string replay_report_line(std::string_view status, std::size_t index, const EvidenceObligation& entry) {
    std::string line = std::string(status) + " " + std::to_string(index);
    if (status == "RELATIVE") {
        for (const auto& premise : entry.premises) {
            line += " " + replay_quote(premise.name);
        }
    } else if (status == "TRUSTED") {
        line += " " + replay_quote(entry.id);
    }
    return line + "\n";
}

} // namespace cppl::artifact
