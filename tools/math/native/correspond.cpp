// SPEC: SCHEMA-041..048, SCHEMA-050..053. Decode only the target AST,
// independently of the D1 translator and its decisions about models.
#include "commands.hpp"
#include "io.hpp"
#include "math_schema.hpp"

#include <algorithm>
#include <cstddef>
#include <filesystem>
#include <fstream>
#include <ios>
#include <map>
#include <string>
#include <vector>

namespace math {
namespace {
using cppl::driver::math::Form;
using cppl::driver::math::Node;
struct Unsupported {
    string reason;
};
struct Reverse {
    Strings levels, bound, program;
    void telescope(const Node& args, const string& kind, bool schema = false) {
        for (const auto& b : args.parts) {
            check(b.form == Form::Binder && b.parts.size() == 1, "invalid binder");
            check(!b.text.empty() && std::find(bound.begin(), bound.end(), b.text) == bound.end(), "ambiguous binder");
            check(std::find(levels.begin(), levels.end(), b.text) == levels.end(), "duplicate level name");
            if (b[0].text == "@Level") {
                check(schema && bound.empty(), "level outside initial telescope");
                levels.push_back(b.text);
                program.push_back("level");
                continue;
            }
            program.push_back(kind);
            emit(b[0]);
            bound.push_back(b.text);
        }
    }
    void emit(const Node& node) {
        const auto& text = node.text;
        if (node.form == Form::Schema) {
            check(node.parts.size() == 3, "unexpected Law fields");
            telescope(node[0], "all", true);
            telescope(node[1], "premise");
            emit(node[2]);
            return;
        }
        if (node.form == Form::Forall || node.form == Form::Exists) {
            const auto prior = bound.size();
            telescope(node[0], node.form == Form::Forall ? "all" : "some");
            emit(node[1]);
            bound.resize(prior);
            return;
        }
        if (node.form == Form::Name || node.form == Form::Type) {
            if (text == "@Type" && node.parts.size() == 1) {
                const auto level = std::find(levels.begin(), levels.end(), node[0].text);
                if (level == levels.end())
                    throw Unsupported{"level"};
                program.push_back("sort:" + std::to_string(level - levels.begin()));
                return;
            }
            if (text == "@Fin") {
                program.push_back("fin");
                emit(node[0]);
                return;
            }
            if (text == "@Fn") {
                check(node.parts.size() >= 2, "short function type");
                for (size_t j = 1; j < node.parts.size(); ++j) {
                    program.push_back("function");
                    emit(node[j - 1]);
                }
                emit(node.parts.back());
                return;
            }
            if (text == "@N" || text == "@Z" || text == "@Prop" || text == "bool" || text == "true" ||
                text == "false") {
                program.push_back(text);
                return;
            }
            if (!node.parts.empty())
                throw Unsupported{"domain"};
            const auto pos = std::find(bound.begin(), bound.end(), text);
            if (pos == bound.end())
                throw Unsupported{"domain-or-reference"};
            program.push_back("v" + std::to_string(pos - bound.begin()));
            return;
        }
        if (node.form == Form::Apply) {
            if (text == "@N" || text == "@Z") {
                check(node.parts.size() == 1 && node[0].form == Form::Number, "numeric conversion outside profile");
                program.push_back(text + ":" + node[0].text);
                return;
            }
            static const std::map<string, size_t> arity{
                {"toInt", 1},  {"value", 1},    {"decide", 1},   {"holds", 1},     {"natDiv", 2},   {"natMod", 2},
                {"natSub", 2}, {"truncDiv", 2}, {"truncMod", 2}, {"euclidDiv", 2}, {"euclidMod", 2}};
            const auto it = std::find(bound.begin(), bound.end(), text);
            if (it != bound.end()) {
                for (size_t i = 0; i < node[0].parts.size(); ++i)
                    program.push_back("call");
                program.push_back("v" + std::to_string(it - bound.begin()));
            } else {
                if (!arity.contains(text) || arity.at(text) != node[0].parts.size())
                    throw Unsupported{"operation"};
                program.push_back(text);
            }
            for (const auto& part : node[0].parts)
                emit(part);
            return;
        }
        if (node.form != Form::Binary && node.form != Form::Unary && node.form != Form::Conditional)
            throw Unsupported{"expression"};
        program.push_back(node.form == Form::Unary && text == "-" ? "neg" : text);
        for (const auto& part : node.parts)
            emit(part);
    }
};
} // namespace

void correspond(const Strings& args) {
    check(args.size() == 4, "correspond RUN D1 CHECKS OUT");
    const Path run = args[0], checks = args[2], out = args[3];
    std::map<string, Strings> targets;
    compressed(checks / "results.tsv.gz", [&](string_view line) {
        auto v = split(line);
        check(v.size() == 7, "bad verification record");
        if (v[2] == "replayed")
            check(v[5].size() == 64 && targets.emplace(v[0], v).second, "duplicate replay");
    });
    check(!targets.empty(), "empty verification records");
    std::map<string, Strings> sources;
    rows(run / "sources.tsv", [&](const string& line) {
        const auto v = split(line);
        check(v.size() == 4, "bad source record");
        if (targets.contains(v[0]))
            check(sources.emplace(v[0], v).second, "duplicate source");
    });
    std::ifstream d1(args[1], std::ios::binary);
    check(bool(d1), "missing D1 input");
    auto pairs = create(out / "pairs.tsv");
    rows(run / "laws.tsv", [&](const string& line) {
        const auto v = split(line);
        check(v.size() == 2, "bad translation record");
        if (!targets.contains(v[0]))
            return;
        const auto& target = targets.at(v[0]);
        const auto& source = sources.at(v[0]);
        check(digest(v[1]) == target[1], "target text drift");
        d1.seekg(static_cast<std::streamoff>(number(source[2])));
        string original;
        check(bool(std::getline(d1, original)) && original.size() + 1 == number(source[3]), "bad D1 range");
        const auto f = split(original);
        check(f.size() == 7 && f[0] == "D1" && f[1] == "lean" && f[2] == v[0] && f[3] == source[1], "wrong D1 record");
        const auto ast = cppl::driver::math::parse(v[1]);
        check(ast.parts.size() == 1 && ast[0].form == Form::Schema, "bad Law");
        Reverse reverse;
        string recipe;
        try {
            reverse.emit(ast[0]);
            recipe = join(reverse.program, " ");
        } catch (const Unsupported& gap) {
            recipe = "skip:" + gap.reason;
        }
        pairs << v[0] << '\t' << target[1] << '\t' << target[3] << '\t' << target[5] << '\t' << digest(original) << '\t'
              << recipe << '\t' << f[3] << '\t' << f[4] << '\t' << f[5] << '\t' << f[6] << '\n';
        targets.erase(v[0]);
    });
    check(targets.empty(), "missing replayed Law");
    pairs.close();
    check(bool(pairs), "failed to write comparison pairs");
}
} // namespace math
