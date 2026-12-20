// SPEC: SCHEMA-041, SCHEMA-042, SCHEMA-047, SCHEMA-065.
// Regenerate closed Rocq targets from D1 and formal binder roles. This
// routine cannot consume proof verdicts or manufacture a theorem instance.
#include "commands.hpp"
#include "io.hpp"
#include "law.hpp"
#include "schema.hpp"

#include <iostream>
#include <map>
#include <string>
#include <string_view>

namespace math {
namespace {
string public_name(const string& name) {
    // Drop only module prefixes. Preserve private namespaces and escape
    // punctuation. Identifier collisions are errors even across modules.
    static const std::map<string, string> prefixes{{"Stdlib.Arith.PeanoNat.Nat.", "Nat_"},
                                                   {"Stdlib.NArith.BinNat.N.", "N_"},
                                                   {"Stdlib.PArith.BinPos.Pos.", "Pos_"},
                                                   {"Stdlib.PArith.POrderedType.Positive_as_DT.", "PosDT_"},
                                                   {"Stdlib.PArith.POrderedType.Positive_as_OT.", "PosOT_"},
                                                   {"Stdlib.PArith.Pnat.", "Pnat_"},
                                                   {"Stdlib.ZArith.BinInt.Z.", "Z_"},
                                                   {"Stdlib.ZArith.BinInt.", "BinInt_"},
                                                   {"Stdlib.ZArith.Znat.", "Znat_"},
                                                   {"mathcomp.boot.div.", "Div_"},
                                                   {"mathcomp.boot.ssrnat.", "Ssrnat_"}};
    string id = "math_Rocq_";
    string_view tail = name;
    for (const auto& [prefix, label] : prefixes)
        if (name.starts_with(prefix) && prefix.size() > name.size() - tail.size()) {
            id = "math_Rocq_" + label;
            tail = string_view(name).substr(prefix.size());
        }
    for (char c : tail) {
        if ((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_')
            id += c;
        else
            id += c == '.' ? "_" : "_" + hex(string(1, c));
    }
    check(id.find("__") == string::npos && id.size() < 200, "invalid target identifier " + id);
    return id;
}
} // namespace

void release_units(const Strings& args) {
    check(args.size() == 2, "release-units SELECTED_IR SELECTED_ROLES");
    std::map<string, string> selected;
    rows(args[1], [&](const string& line) {
        const auto f = split(line);
        check(f.size() == 3 && f[2] == "prop" && selected.emplace(f[0], f[1]).second, "invalid selected role");
    });
    check(!selected.empty(), "empty selection");
    Set declarations, names;
    rows(args[0], [&](const string& line) {
        const auto f = split(line);
        check(f.size() == 7 && f[0] == "D1" && declarations.insert(f[1] + "\t" + f[2]).second, "invalid release D1");
        check(f[1] == "rocq" && selected.contains(f[2]), "missing roles or unsupported source " + f[2]);
        const string source = f[2].starts_with("Stdlib.") ? "stdlib" : "mathcomp";
        check(source == "stdlib" || f[2].starts_with("mathcomp."), "unknown namespace");
        Record record{source, f[2], f[3], f[5], f[6], lower(f[4], source, f[3], selected.at(f[2]), "prop"), {}};
        check(record.original() == line && !record.law.gaps.contains("external") &&
                  !record.law.gaps.contains("unsupported") && !record.law.gaps.contains("polymorphic"),
              "incomplete D1 " + f[2]);
        auto target = schema(record, 5);
        check(target.stage == "concrete" && target.levels == "-", "nonconcrete target " + f[2]);
        const auto name = public_name(f[2]);
        check(names.insert(name).second, "public name collision " + name);
        const auto suffix = " as math_schema_" + source + "_" + hex(f[2]) + ";";
        check(target.text.ends_with(suffix), "unexpected application " + f[2]);
        target.text.resize(target.text.size() - suffix.size());
        std::cout << f[2] << '\t' << selected.at(f[2]) << '\t' << target.text << " as " << name << ";\n";
        selected.erase(f[2]);
    });
    check(selected.empty() && std::cout.good(), "missing selected declaration or write failure");
}
} // namespace math
