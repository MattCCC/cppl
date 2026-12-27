#include "details.hpp"

#include "cppl/json/json.hpp"
#include "io.hpp"
#include "law.hpp"

#include <cstddef>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace math {
namespace json = cppl::json;
Fields hashes(const Path& file) {
    Fields result;
    rows(file, [&](const string& line) {
        check(line.size() > 66 && line.substr(64, 2) == "  " &&
                  line.substr(0, 64).find_first_not_of("0123456789abcdef") == string::npos,
              "hash manifest");
        check(result.emplace(line.substr(66), line.substr(0, 64)).second, "duplicate pin");
    });
    return result;
}
Fields metadata(const Path& home, const Path& dir) {
    Fields result;
    for (const auto& [file, sha] : hashes(home / "ports/details.sha256")) {
        check(file == "literals.tsv" || file == "rocq-details.tsv", "metadata name");
        check(digest(contents(dir / file)) == sha, "wrong metadata " + file);
        rows(dir / file, [&](const string& line) {
            const auto fields = split(line);
            check(fields.size() == 2, "metadata fields");
            const string source = file == "literals.tsv"               ? "lean"
                                  : fields[0].starts_with("mathcomp.") ? "mathcomp"
                                                                       : "stdlib";
            check(result.emplace(source + "\t" + fields[0], fields[1]).second, "duplicate metadata");
        });
    }
    return result;
}
namespace {
string unhex(string_view text) {
    constexpr string_view digits = "0123456789abcdef";
    check(text.size() % 2 == 0, "hex length");
    string out;
    for (size_t j = 0; j < text.size(); j += 2) {
        auto a = digits.find(text[j]), b = digits.find(text[j + 1]);
        check(a < 16 && b < 16, "hexadecimal byte");
        out += static_cast<char>(16 * a + b);
    }
    return out;
}
} // namespace
json::Value bind_details(const string& syntax, const string& slots) {
    std::vector<size_t> stack{0};
    const auto parts = split(syntax, ' '), entries = slots.empty() ? Strings{} : split(slots, ' ');
    json::Array extra;
    size_t index = 0;
    for (size_t i = 0; i < parts.size(); ++i) {
        const auto& t = parts[i];
        check(!stack.empty() && !t.empty(), "trailing syntax");
        size_t depth = stack.back();
        stack.pop_back();
        if (t == "unsupported" || t.starts_with("x:")) {
            const auto& data = entries.at(index++);
            json::Value value = json::Value::object();
            if (t == "unsupported" && data.starts_with("utf8:")) {
                string bytes;
                if (data.size() > 5)
                    for (const auto& byte : split(data.substr(5), '.')) {
                        auto n = number(byte);
                        check(n <= 255, "literal byte");
                        bytes += static_cast<char>(n);
                    }
                value.set("literal", bytes);
            } else if ((t == "x:sort" && data.starts_with("sort:")) ||
                       (t.starts_with("x:polymorphic:") && data.starts_with("levels:"))) {
                value.set("universe", unhex(data.substr(data.find(':') + 1)));
            } else {
                auto fields = split(data, '/');
                check(t.starts_with("x:unsupported:") && fields.size() == 2, "metadata mismatch");
                auto levels = fields[1].empty() ? Strings{} : split(fields[1], '.');
                check(levels.size() == number(t.substr(14)), "opaque arity");
                json::Array edges;
                for (auto& text : levels) {
                    auto n = number(text);
                    check(n <= parts.size(), "invalid scope increase");
                    edges.emplace_back(static_cast<int>(n));
                }
                for (auto it = levels.rbegin(); it != levels.rend(); ++it)
                    stack.push_back(depth + number(*it));
                value.set("descriptor", fields[0]);
                value.set("levels", std::move(edges));
            }
            extra.emplace_back(json::Array{static_cast<int>(i), std::move(value)});
        } else if (t.starts_with("v:"))
            check(number(t.substr(2)) < depth, "unbound variable");
        else if (t.starts_with("a:")) {
            const auto count = number(t.substr(2));
            check(count < parts.size(), "arity");
            stack.insert(stack.end(), count + 1, depth);
        } else if (string_view("phsjl").find(t.front()) != string_view::npos) {
            stack.push_back(depth + 1);
            stack.push_back(depth);
        } else if (t.starts_with("d:")) {
            stack.push_back(depth + 1);
            stack.push_back(depth);
            stack.push_back(depth);
        } else if (t.starts_with("r:"))
            stack.push_back(depth);
        else
            check(string_view("ciknu").find(t.front()) != string_view::npos, "unknown D1 term");
    }
    check(stack.empty() && index == entries.size(), "incomplete metadata");
    return extra;
}
void details(const Path& home, const Strings& args) {
    check(args.size() == 3, "details RUN SLOTS INPUT");
    const Path run = args[0], dir = args[1], input = args[2];
    auto info = metadata(home, dir);
    std::map<string, std::ifstream> streams;
    streams.try_emplace("lean", input / "math-public.ir");
    streams.try_emplace("stdlib", input / "math-rocq.ir");
    streams.try_emplace("mathcomp", input / "math-boot.ir");
    string output;
    size_t count = 0;
    rows(run / "queue.tsv", [&](const string& line) {
        const auto f = split(line);
        check(f.size() == 12, "queue");
        const auto features = "," + f[6] + ",";
        if (features.find(",unsupported,") == string::npos && features.find(",sort,") == string::npos &&
            features.find(",polymorphic,") == string::npos)
            return;
        auto& in = streams.at(f[0]);
        in.seekg(static_cast<std::streamoff>(number(f[10])));
        string raw;
        check(bool(std::getline(in, raw)) && raw.size() + 1 == number(f[11]), "source range");
        auto fields = split(raw);
        check(fields.size() == 7 && fields[0] == "D1" && fields[2] == f[1], "wrong D1 offset");
        const auto key = f[0] + "\t" + f[1];
        auto extra = bind_details(fields[4], info.at(key));
        output +=
            json::Value(json::Object{{"source", f[0]}, {"name", f[1]}, {"extra", std::move(extra)}}).dump() + "\n";
        info.erase(key);
        ++count;
    });
    check(info.empty() && count == 5665, "unmatched metadata");
    auto dest = run / "details";
    check(std::filesystem::create_directory(dest), "existing details");
    for (auto& [file, sha] : hashes(home / "ports/details.sha256"))
        std::filesystem::copy_file(dir / file, dest / file);
    save(dest / "slots.jsonl", output);
    std::cout << count << " declarations with all D1 slots matched\n";
}
} // namespace math
