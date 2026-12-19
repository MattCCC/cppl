#include "grammar.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {

using Lines = std::vector<std::string>;

Lines read(const std::filesystem::path& path) {
    std::ifstream input(path);
    Lines result;
    for (std::string line; std::getline(input, line);) {
        if (line.ends_with('\r')) {
            line.pop_back();
        }
        result.push_back(line);
    }
    if (!input.eof() || input.bad() || result.empty()) {
        throw std::runtime_error("unreadable or empty file " + path.string());
    }
    return result;
}

Lines split(const std::string& line, char separator) {
    Lines fields;
    std::size_t start = 0;
    for (;;) {
        const auto end = line.find(separator, start);
        fields.push_back(line.substr(start, end - start));
        if (end == std::string::npos) {
            return fields;
        }
        start = end + 1;
    }
}

struct Production {
    std::string scope;
    std::string body;
};

// Keep every alternative, optional part and terminal. Only trim indentation
// and join continuation lines. A new alternative requires an explicit review.
std::map<std::string, Production> grammar(const std::filesystem::path& repo) {
    std::map<std::string, Production> productions;
    bool ebnf = false;
    bool profile = false;
    Production* current = nullptr;
    for (const auto& line : read(repo / "docs/GRAMMAR.md")) {
        if (line.starts_with("## ")) {
            profile = line.starts_with("## 32.");
        }
        if (!ebnf && line == "```ebnf") {
            ebnf = true;
            current = nullptr;
        } else if (ebnf && line == "```") {
            ebnf = false;
        } else if (const auto marker = line.find("::="); marker != std::string::npos) {
            const auto name = line.substr(0, line.find_first_of(" \t"));
            if (!ebnf || name.empty() || productions.contains(name) ||
                line.find_first_not_of(" \t", name.size()) != marker || marker + 4 >= line.size() ||
                line[marker + 3] != ' ') {
                throw std::runtime_error("invalid or duplicate production " + line);
            }
            current = &productions[name];
            current->scope = profile ? "memory" : "core";
            current->body = line.substr(marker + 4);
        } else if (ebnf && line.find_first_not_of(" \t") != std::string::npos) {
            if (current == nullptr || line.find_first_not_of(" \t") == 0) {
                throw std::runtime_error("unrecognized EBNF line " + line);
            }
            current->body += " " + line.substr(line.find_first_not_of(" \t"));
        }
    }
    if (ebnf || productions.empty()) {
        throw std::runtime_error("missing or unterminated EBNF");
    }
    return productions;
}

// An anchor denotes a source identifier. Exclude explanations, diagnostic
// strings and substrings of other names from the set of possible matches.
std::set<std::string> identifiers(const Lines& lines) {
    std::set<std::string> result;
    constexpr std::string_view chars = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_0123456789";
    bool comment = false;
    for (const auto& line : lines) {
        std::size_t i = 0;
        while (i < line.size()) {
            if (comment) {
                const auto end = line.find("*/", i);
                if (end == std::string::npos) {
                    break;
                }
                comment = false;
                i = end + 2;
            } else if (line.compare(i, 2, "//") == 0) {
                break;
            } else if (line.compare(i, 2, "/*") == 0) {
                comment = true;
                i += 2;
            } else if (line[i] == '"' || line[i] == '\'') {
                const char quote = line[i++];
                while (i < line.size() && line[i] != quote) {
                    i += line[i] == '\\' ? 2 : 1;
                }
                ++i;
            } else if (chars.find(line[i]) != std::string_view::npos) {
                const auto end = line.find_first_not_of(chars, i);
                result.insert(line.substr(i, end - i));
                i = end;
            } else {
                ++i;
            }
        }
    }
    return result;
}

bool in_stage(std::size_t stage, std::string_view path) {
    switch (stage) {
        case 3:
            return path.starts_with("compiler/frontend/src/") || path.starts_with("clang/src/");
        case 4:
            return path.starts_with("compiler/frontend/include/") || path.starts_with("clang/include/");
        case 5:
            return path.starts_with("compiler/elaboration/src/") || path.starts_with("clang/src/");
        case 6:
            return path.starts_with("vir/include/");
        case 7:
            return path.starts_with("compiler/obligations/src/") || path.starts_with("compiler/driver/src/");
        case 8:
            return path.starts_with("compiler/erasure/src/");
        default:
            return false;
    }
}

constexpr std::string_view header =
    "production\tscope\trules\tparser\tast\tsemantics\tvir\tverification\terasure\tpositive\tnegative\tebnf";

} // namespace

int check_grammar(const std::filesystem::path& repo, const std::filesystem::path& table,
                  const std::set<std::string>& ids) {
    auto remaining = grammar(repo);
    const auto count = remaining.size();
    const auto rows = read(table);
    const auto tests = read(repo / "tests/CMakeLists.txt");
    if (rows.front() != header) {
        throw std::runtime_error("wrong grammar coverage header");
    }
    std::map<std::string, std::set<std::string>> sources;
    std::set<std::string> scripts;
    for (std::size_t i = 1; i < rows.size(); ++i) {
        const auto fields = split(rows[i], '\t');
        const auto& name = fields.front();
        const auto it = remaining.find(name);
        if (fields.size() != 12 || it == remaining.end()) {
            throw std::runtime_error("unknown, duplicate or malformed production " + name);
        }
        if (fields[1] != it->second.scope || fields[11] != it->second.body) {
            throw std::runtime_error(name + " scope or EBNF changed");
        }
        for (const auto& id : split(fields[2], ',')) {
            if (!ids.contains(id)) {
                throw std::runtime_error(std::string(name).append(" has unknown rule ").append(id));
            }
        }
        for (std::size_t column = 3; column <= 8; ++column) {
            for (const auto& anchor : split(fields[column], ',')) {
                const auto parts = split(anchor, '#');
                const auto& path = parts.front();
                if (parts.size() != 2 || path.find("..") != std::string::npos || !in_stage(column, path) ||
                    (!path.ends_with(".cpp") && !path.ends_with(".hpp"))) {
                    throw std::runtime_error(std::string(name).append(" invalid stage anchor ").append(anchor));
                }
                if (!sources.contains(path)) {
                    sources.emplace(path, identifiers(read(repo / path)));
                }
                if (!sources.at(path).contains(parts.back())) {
                    throw std::runtime_error(std::string(name).append(" missing source identifier ").append(anchor));
                }
            }
        }
        for (std::size_t column : std::array<std::size_t, 2>{9, 10}) {
            const std::string tier = column == 9 ? "e2e" : "negative";
            for (const auto& suite : split(fields[column], ',')) {
                const std::string script = std::string(tier).append("/").append(suite).append(".sh");
                if (scripts.insert(script).second) {
                    std::string entry("cppl_add_script_test(");
                    entry.append(tier).append("_").append(suite).append(" ").append(script).append(")");
                    if (suite.empty() ||
                        suite.find_first_not_of("abcdefghijklmnopqrstuvwxyz0123456789_") != std::string::npos ||
                        std::ranges::find(tests, entry) == tests.end()) {
                        throw std::runtime_error(std::string(name).append(" unregistered regression ").append(script));
                    }
                    read(repo / "tests" / script);
                }
            }
        }
        remaining.erase(it);
    }
    if (!remaining.empty()) {
        throw std::runtime_error("missing production " + remaining.begin()->first);
    }
    std::cout << count << " grammar productions mapped to six stages and " << scripts.size()
              << " registered regression suites\n";
    return 0;
}
