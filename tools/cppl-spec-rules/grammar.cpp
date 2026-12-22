#include "grammar.hpp"

#include <array>
#include <cstddef>
#include <filesystem>
#include <fstream>
#include <ios>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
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
    std::string scope = "core";
    Production* current = nullptr;
    for (const auto& line : read(repo / "docs/GRAMMAR.md")) {
        if (line.starts_with("## ")) {
            scope = line.starts_with("## 32.") ? "memory" : line.starts_with("## 3.1 ") ? "schema" : "core";
        } else if (scope == "schema" && line == "### Concrete mathematical Laws") {
            scope = "concrete";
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
            current->scope = scope;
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

bool in_stage(std::string_view scope, std::size_t stage, std::string_view path) {
    // General Laws have their own proof representation. The first-order
    // projection goes through the ordinary frontend and VIR below.
    if (scope == "schema") {
        switch (stage) {
            case 3:
                return path == "compiler/driver/src/math_parser.cpp";
            case 4:
                return path == "compiler/driver/src/math_schema.hpp";
            case 5:
                return path == "compiler/driver/src/math_typed.cpp" || path == "compiler/driver/src/math_encode.cpp" ||
                       path == "compiler/driver/src/math_elaboration.cpp";
            case 6:
                return path == "compiler/artifact/include/cppl/artifact/evidence.hpp";
            case 7:
                return path == "compiler/artifact/src/evidence_schema.cpp" ||
                       path == "compiler/artifact/src/evidence_schema_types.cpp" ||
                       path == "compiler/artifact/src/evidence_quantifiers.cpp";
            case 8:
                return path == "compiler/driver/src/math_mode.cpp";
            default:
                return false;
        }
    }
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

// Map each registered script test to its script under tests/. A script or tool
// test names both as its first two literal arguments, possibly continued on
// later lines; an add_test registration names the test after NAME and runs
// the first script of this directory its command spells.
std::map<std::string, std::string> script_tests(const Lines& tests) {
    constexpr std::array<std::string_view, 3> prefixes{"cppl_add_script_test(", "cppl_add_tool_test(",
                                                       "add_test(NAME "};
    constexpr std::string_view source = "${CMAKE_CURRENT_SOURCE_DIR}/";
    std::map<std::string, std::string> result;
    std::string command;
    bool direct = false;
    for (const auto& line : tests) {
        const auto part = line.substr(0, line.find('#'));
        bool started = false;
        for (const auto prefix : prefixes) {
            if (part.starts_with(prefix)) {
                command = part.substr(prefix.size());
                direct = prefix.starts_with("add_test");
                started = true;
            }
        }
        if (!started && !command.empty())
            command += " " + part;
        if (!command.ends_with(')'))
            continue;
        command.pop_back();
        std::istringstream input(command);
        std::string target, script;
        if (direct) {
            const auto at = command.find(source);
            const auto end = at == std::string::npos ? at : command.find(".sh\"", at);
            if (input >> target && end != std::string::npos)
                script = command.substr(at + source.size(), end + 3 - at - source.size());
        } else {
            input >> target >> script;
        }
        if (!target.empty() && !script.empty() && script.find("..") == std::string::npos)
            result.emplace(target, script);
        command.clear();
    }
    return result;
}

// A regression names an end-to-end or negative script by its file name, as
// `valid_law` names e2e_valid_law, or any other registered script test by its
// full name, as `conformance_grammar_productions`. Anything else names none.
std::string regression_script(const std::map<std::string, std::string>& scripts, const std::string& tier,
                              const std::string& suite) {
    if (suite.empty() || suite.find_first_not_of("abcdefghijklmnopqrstuvwxyz0123456789_") != std::string::npos)
        return {};
    std::string conventional = std::string(tier).append("/").append(suite).append(".sh");
    if (const auto found = scripts.find(std::string(tier).append("_").append(suite));
        found != scripts.end() && found->second == conventional)
        return conventional;
    if (const auto found = scripts.find(suite); found != scripts.end())
        return found->second;
    return {};
}

// Read the actual sources of each compiled suite, including multiline
// registrations. Files outside that target cannot supply its citations.
std::map<std::string, Lines> unit_sources(const Lines& tests) {
    std::map<std::string, Lines> units;
    constexpr std::string_view prefix = "cppl_add_unit_test(";
    std::string suite;
    for (const auto& line : tests) {
        const auto command = line.substr(0, line.find('#'));
        const bool start = command.starts_with(prefix);
        if (!start && suite.empty())
            continue;
        const auto close = command.find(')');
        std::istringstream input(command.substr(0, close));
        if (start) {
            input.ignore(static_cast<std::streamsize>(prefix.size()));
            input >> suite;
        }
        for (std::string path; input >> path;) {
            if (path.starts_with("unit/") && path.ends_with(".cpp") && path.find("..") == std::string::npos)
                units[suite].push_back(path);
        }
        if (close != std::string::npos)
            suite.clear();
    }
    return units;
}

void collect_rules(const Lines& lines, const std::set<std::string>& ids, std::set<std::string>& cited) {
    constexpr std::string_view word = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_0123456789-";
    for (const auto& line : lines) {
        auto start = line.find_first_of(word);
        while (start != std::string::npos) {
            const auto end = line.find_first_not_of(word, start);
            const auto token = line.substr(start, end - start);
            if (ids.contains(token))
                cited.insert(token);
            start = line.find_first_of(word, end);
        }
    }
}

constexpr std::string_view header =
    "production\tscope\trules\tparser\tast\tsemantics\tvir\tverification\terasure\tpositive\tnegative\tunits\tebnf";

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
    const auto units = unit_sources(tests);
    const auto scripts = script_tests(tests);
    std::map<std::string, std::set<std::string>> suites;
    for (std::size_t i = 1; i < rows.size(); ++i) {
        const auto fields = split(rows[i], '\t');
        const auto& name = fields.front();
        const auto it = remaining.find(name);
        if (fields.size() != 13 || it == remaining.end()) {
            throw std::runtime_error("unknown, duplicate or malformed production " + name);
        }
        if (fields[1] != it->second.scope || fields[12] != it->second.body) {
            throw std::runtime_error(name + " scope or EBNF changed");
        }
        const auto rules = split(fields[2], ',');
        for (const auto& id : rules) {
            if (!ids.contains(id)) {
                throw std::runtime_error(std::string(name).append(" has unknown rule ").append(id));
            }
        }
        for (std::size_t column = 3; column <= 8; ++column) {
            for (const auto& anchor : split(fields[column], ',')) {
                const auto parts = split(anchor, '#');
                const auto& path = parts.front();
                if (parts.size() != 2 || path.find("..") != std::string::npos ||
                    !in_stage(it->second.scope, column, path) || (!path.ends_with(".cpp") && !path.ends_with(".hpp"))) {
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
        // Check both directions. A single unit test must not be able to
        // supply every citation for unrelated positive and negative suites.
        std::set<std::string> cited;
        std::set<std::string> linked;
        std::string unrelated;
        const auto link = [&](const std::string& suite, const std::set<std::string>& references) {
            if (!linked.insert(suite).second)
                throw std::runtime_error(std::string(name).append(" duplicate regression ").append(suite));
            bool relevant = false;
            for (const auto& id : rules) {
                if (references.contains(id)) {
                    cited.insert(id);
                    relevant = true;
                }
            }
            if (!relevant && unrelated.empty())
                unrelated = suite;
        };
        for (std::size_t column : std::array<std::size_t, 2>{9, 10}) {
            const std::string tier = column == 9 ? "e2e" : "negative";
            for (const auto& suite : split(fields[column], ',')) {
                const auto script = regression_script(scripts, tier, suite);
                if (script.empty()) {
                    throw std::runtime_error(std::string(name).append(" unregistered regression ").append(suite));
                }
                const auto [evidence, inserted] = suites.try_emplace(script);
                if (inserted) {
                    collect_rules(read(repo / "tests" / script), ids, evidence->second);
                }
                link(script, evidence->second);
            }
        }
        if (fields[11] != "-") {
            for (const auto& unit : split(fields[11], ',')) {
                const auto found = units.find(unit);
                if (found == units.end()) {
                    throw std::runtime_error(std::string(name).append(" unregistered unit ").append(unit));
                }
                const auto [evidence, inserted] = suites.try_emplace(unit);
                if (inserted) {
                    for (const auto& path : found->second) {
                        collect_rules(read(repo / "tests" / path), ids, evidence->second);
                    }
                }
                link(unit, evidence->second);
            }
        }
        for (const auto& id : rules) {
            if (!cited.contains(id)) {
                throw std::runtime_error(std::string(name).append(" lacks a linked regression citing ").append(id));
            }
        }
        if (!unrelated.empty())
            throw std::runtime_error(std::string(name).append(" regression cites no mapped rule: ").append(unrelated));
        remaining.erase(it);
    }
    if (!remaining.empty()) {
        throw std::runtime_error("missing production " + remaining.begin()->first);
    }
    std::cout << count << " grammar productions mapped to six stages and " << suites.size()
              << " registered regression suites\n";
    return 0;
}
