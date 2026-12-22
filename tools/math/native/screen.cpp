#include "commands.hpp"
#include "io.hpp"
#include "review.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

// The GPU and CPU readers both consume 128 little-endian words per
// declaration. This format is diagnostic only and never feeds the kernel.
namespace math {
namespace {
using review::Expr;
using review::Parsed;
struct Program {
    const Parsed& p;
    std::array<uint32_t, 128> code{};
    std::map<string, uint32_t> vars{}, memo{};
    uint32_t width{};
    Strings variables{};
    uint32_t emit(const string& op, uint32_t x = 0, uint32_t y = 0, uint32_t z = 0) {
        static const Strings ops{"literal", "@Z", "@N", "bool", "+", "-",  "*",  "/",   "%", "<",     "<=",
                                 ">",       ">=", "==", "!=",   "!", "&&", "||", "==>", "?", "castN", "castZ"};
        check(code[0] < 112, "size");
        auto it = std::find(ops.begin(), ops.end(), op);
        check(it != ops.end(), "operator");
        uint32_t id = code[0]++;
        code[16 + id] = static_cast<uint32_t>(it - ops.begin()) | (x << 8) | (y << 16) | (z << 24);
        return id;
    }
    bool signed_term(const Expr& t) const {
        if (t.leaf())
            return p.type(t.op) == "@Z";
        if (t.is("@Z") || t.is("@N"))
            return t.is("@Z");
        for (size_t i = t.is("?") ? 1 : 0; i < t.args.size(); ++i)
            if (signed_term(t[i]))
                return true;
        return false;
    }
    uint32_t expr(const Expr& t) {
        if (t.leaf() && vars.contains(t.op))
            return vars.at(t.op);
        auto key = t.key();
        if (memo.contains(key))
            return memo.at(key);
        uint32_t id;
        if (t.leaf()) {
            check(t.is("false") || t.is("true") || (review::digits(t.op) && t.op.size() <= 15), "literal");
            auto n = t.is("false") ? 0 : t.is("true") ? 1 : number(t.op);
            check(n <= 32000, "literal");
            id = emit("literal", n & 255, n >> 8);
        } else {
            check(!t.op.starts_with("forall") && !t.op.starts_with("exists"), "quantifier");
            std::array<uint32_t, 3> a{};
            for (size_t i = 0; i < t.args.size(); ++i)
                a.at(i) = expr(t[i]);
            id = emit(t.is("@N") ? "castN" : t.is("@Z") ? "castZ" : t.op, a[0], a[1], a[2]);
            if (t.is("-") && !signed_term(t))
                id = emit("castN", id);
        }
        memo[key] = id;
        return id;
    }
    void encode(size_t budget) {
        size_t booleans = std::count_if(p.types.begin(), p.types.end(), [](auto& v) { return v.second == "bool"; });
        size_t numeric = p.types.size() - booleans;
        check(booleans <= budget, "arity");
        width = std::min<size_t>(14, (budget - booleans) / std::max<size_t>(1, numeric));
        check(!numeric || width >= 2, "arity");
        for (auto& [name, ty] : p.types) {
            check(ty == "@Z" || ty == "@N" || ty == "bool", "domain");
            auto bits = ty == "bool" ? 1 : width;
            vars[name] = emit(ty, code[1], bits);
            variables.push_back(name + ":" + ty);
            code[1] += bits;
        }
        if (p.conditional)
            for (auto& t : review::conjunctions(p.statement[0])) {
                auto idx = expr(t);
                check(code[2] < 12, "guards");
                code[4 + code[2]++] = idx;
            }
        code[3] = expr(p.goal);
    }
};
string witness(const string& variables, size_t first, size_t bits, size_t width) {
    check(first < (size_t{1} << bits), "assignment");
    size_t off = 0;
    Strings result;
    for (auto& field : split(variables, ',')) {
        auto pair = split(field, ':');
        check(pair.size() == 2 && (pair[1] == "@Z" || pair[1] == "@N" || pair[1] == "bool"), "variable");
        bool boolean = pair[1] == "bool";
        size_t n = boolean ? 1 : width;
        check(n && off + n <= bits, "variable width");
        int raw = static_cast<int>(first >> off) % (1 << n);
        off += n;
        if (pair[1] == "@Z")
            raw -= 1 << (n - 1);
        result.push_back(pair[0] + "=" + (boolean ? (raw ? "true" : "false") : std::to_string(raw)));
    }
    check(off == bits, "assignment width");
    return join(result, ",");
}
} // namespace
void screen_compile(const Strings& args) {
    check(args.size() == 2 || args.size() == 3, "screen-compile INPUT OUTPUT [BUDGET]");
    auto budget = args.size() == 2 ? 14 : number(args[2]);
    check(std::endian::native == std::endian::little && budget >= 8 && budget <= 18,
          "expected LE and 8 through 18 bits");
    Path dir = args[1];
    size_t count = 0;
    Set seen;
    auto programs = create(dir / "programs"), manifest = create(dir / "manifest");
    rows(args[0], [&](auto& line) {
        auto fields = split(line);
        check(fields.size() == 3 && !fields[0].empty() && !fields[1].empty() && !fields[2].empty(),
              "invalid candidate table");
        string key = fields[0] + "\t" + fields[1];
        check(seen.insert(key).second, "duplicate candidate");
        manifest << key << '\t';
        Parsed parsed;
        Program prog{parsed};
        try {
            parsed = review::parse(fields[2]);
            prog.encode(budget);
        } catch (const std::runtime_error& e) {
            manifest << "-\t" << e.what() << '\n';
            return;
        }
        manifest << count++ << '\t' << prog.code[1] << '\t' << prog.code[2] << '\t' << prog.width << '\t'
                 << join(prog.variables, ",") << '\n';
        programs.write(reinterpret_cast<const char*>(prog.code.data()), prog.code.size() * sizeof(uint32_t));
    });
    manifest.close();
    programs.close();
    check(manifest && programs, "screen write");
    std::cout << count << " of " << seen.size() << " declarations encoded\n";
}
void screen_report(const Strings& args) {
    check(args.size() == 2, "screen-report DIR FILE");
    Path dir = args[0];
    std::ifstream results(dir / args[1]);
    check(bool(results), "screen results");
    size_t index = 0;
    string line;
    rows(dir / "manifest", [&](auto& row) {
        auto fields = split(row);
        check(fields.size() == 4 || fields.size() == 7, "manifest");
        std::cout << fields[0] << '\t' << fields[1] << '\t';
        if (fields[2] == "-") {
            check(fields.size() == 4, "unsupported entry");
            std::cout << "unsupported\t" << fields[3] << '\n';
            return;
        }
        check(fields.size() == 7 && number(fields[2]) == index++ && std::getline(results, line), "screen slot");
        auto bits = number(fields[3]), guards = number(fields[4]), width = number(fields[5]);
        check(bits <= 18 && guards <= 12 && width <= 14, "dimensions");
        auto result = split(line);
        check(result.size() == 2, "screen result");
        auto mask = number(result[0]), first = number(result[1]);
        size_t all = (size_t{1} << guards) - 1;
        check(mask <= ((all << 3) | 7), "screen mask");
        auto missing = all & ~(mask >> 3);
        auto status = (mask & 2)    ? "counterexample"
                      : !(mask & 1) ? "no-witness"
                      : missing     ? "unwitnessed-guard"
                                    : "sampled";
        string detail = "-";
        if (mask & 2)
            detail = witness(fields[6], first, bits, width);
        else
            check(first == std::numeric_limits<uint32_t>::max(), "screen sentinel");
        std::cout << status << '\t' << detail << '\t' << missing << '\t' << ((mask & 4) ? "partial" : "complete-grid")
                  << '\n';
    });
    check(!std::getline(results, line) && results.eof() && !results.bad(), "trailing results");
}
} // namespace math
