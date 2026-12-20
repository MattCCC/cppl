// SPEC: SCHEMA-041 through SCHEMA-048. Work from both receipts and
// the exact original Laws. Diagnostic projections never enter batch.cpp.
#include "commands.hpp"
#include "io.hpp"
#include "math_schema.hpp"
#include "review.hpp"

#include <algorithm>
#include <cstddef>
#include <map>
#include <string>
#include <utility>
#include <vector>

namespace math {
namespace {
using cppl::driver::math::Form;
using cppl::driver::math::Node;

// Restrict the comparison vocabulary to the propositional fragment.
// Boolean truth tables can veto a candidate but cannot certify a Law.
string observation(const Node& expr, const Set& vars) {
    if (expr.form == Form::Name && (vars.contains(expr.text) || expr.text == "true" || expr.text == "false"))
        return expr.text;
    if (expr.form == Form::Unary && expr.text == "!")
        return "(!" + observation(expr[0], vars) + ")";
    check(expr.form == Form::Binary &&
              (expr.text == "&&" || expr.text == "||" || expr.text == "==>" || expr.text == "<==>"),
          "non-propositional observation");
    return "(" + observation(expr[0], vars) + " " + (expr.text == "<==>" ? "==" : expr.text) + " " +
           observation(expr[1], vars) + ")";
}
string logic_view(const Node& law) {
    Set vars;
    Strings params;
    for (const auto& b : law[0].parts) {
        check(b[0].text == "@Prop" && vars.insert(b.text).second, "not a proposition binder");
        params.push_back("bool " + b.text);
    }
    string out = "law " + law.text + "(" + join(params, ", ") + ")";
    string guard;
    for (const auto& h : law[1].parts) {
        auto expr = observation(h[0], vars);
        guard = guard.empty() ? expr : "(" + guard + " && " + expr + ")";
    }
    if (!guard.empty())
        out += " expects (" + guard + ")";
    return out + " proves (" + observation(law[2], vars) + ");";
}

struct Candidate {
    string digest, d1, status, rule, law, view;
};
struct Staging {
    std::map<string, Candidate> candidates;
    void read_receipts(const Path& receipts) {
        compressed(receipts / "outcomes.tsv.gz", [&](string_view line) {
            const auto v = split(line);
            check(v.size() == 7, "bad comparison receipt");
            if (v[5] == "defeq" || v[5] == "transport")
                check(v[6] != "-" && candidates.emplace(v[0], Candidate{v[1], v[4], v[5], {}, {}, {}}).second,
                      "duplicate comparison");
        });
        compressed(receipts / "review.tsv.gz", [&](string_view line) {
            const auto v = split(line);
            check(v.size() == 7, "invalid review record");
            if (v[2] == "unconfirmed")
                return;
            auto& c = candidates.at(v[0]);
            check(c.rule.empty() && c.status == v[1], "inconsistent review");
            c.rule = v[2];
        });
    }
    void read_laws(const Path& file, bool views) {
        rows(file, [&](const string& line) {
            const auto v = split(line);
            check(v.size() == (views ? 3 : 2) && (!views || v[0] == "lean"), "invalid release input");
            const auto& id = v[views ? 1 : 0];
            if (!candidates.contains(id))
                return;
            auto& c = candidates.at(id);
            auto& dest = views ? c.view : c.law;
            check(dest.empty() && !v.back().empty(), "duplicate or empty input");
            dest = v.back();
            if (!views)
                check(digest(c.law) == c.digest, "candidate digest drift " + id);
        });
    }
    void prepare(const Path& out) {
        auto jobs = create(out / "eligible");
        auto reasons = create(out / "deferred");
        auto texts = create(out / "joined");
        for (auto& [id, c] : candidates) {
            check(!c.rule.empty() && !c.law.empty(), "incomplete candidate " + id);
            const auto unit = cppl::driver::math::parse(c.law);
            check(unit.parts.size() == 1 && unit[0].form == Form::Schema, "unexpected math unit");
            const auto& law = unit[0];
            const bool logic = !law[0].parts.empty() && std::all_of(law[0].parts.begin(), law[0].parts.end(),
                                                                    [](const Node& v) { return v[0].text == "@Prop"; });
            if (law[0].parts.empty())
                c.rule = "closed-instance";
            else if (id.find(".eq_") != string::npos && review::digits(id.substr(id.find(".eq_") + 4)))
                c.rule = "equation-lemma";
            else if (c.rule == "no-projection" && logic) {
                c.view = logic_view(law);
                c.rule = "review";
            }
            if (c.rule != "review") {
                reasons << id << '\t' << c.rule << '\n';
                continue;
            }
            check(c.view.starts_with("law " + law.text + "("), "mismatched review name " + id);
            jobs << "lean\t" << id << '\t' << c.view << '\n';
            texts << id << '\t' << c.d1 << '\t' << c.law << '\t' << c.view << '\n';
        }
    }
};
} // namespace

void typed_review(const Strings& args) {
    check(args.size() == 4, "typed-review RECEIPTS LAWS PROJECTED OUT");
    Staging stage;
    stage.read_receipts(args[0]);
    stage.read_laws(args[1], false);
    stage.read_laws(args[2], true);
    stage.prepare(args[3]);
}
} // namespace math
