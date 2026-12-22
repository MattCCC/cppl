#include "commands.hpp"
#include "io.hpp"
#include "review.hpp"

#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace math::review {
namespace {
Expr open(Expr t, const string& name) {
    if (t.is("#bound0"))
        return {name};
    if (t.op.starts_with("#bound") && digits(t.op.substr(6)))
        return {"#bound" + std::to_string(number(t.op.substr(6)) - 1)};
    for (auto& child : t.args)
        child = open(std::move(child), name);
    return t;
}
bool instance(const Parsed& p, const Expr& h, const Expr& result) {
    if (h == result)
        return true;
    if (h.is("forall@N") || h.is("forall@Z") || h.is("forallbool")) {
        for (auto& [name, ty] : p.types)
            if (ty == h.op.substr(6) && open(h[0], name) == result)
                return true;
    }
    return false;
}
Expr truth(bool b) {
    return {b ? "true" : "false"};
}
struct Simplifier {
    const Parsed& p;
    std::map<string, Expr> subst{};
    Expr root(Expr t) const {
        for (;;) {
            const auto it = subst.find(t.key());
            if (it == subst.end())
                return t;
            t = it->second;
        }
    }
    int rank(const Expr& t) const {
        return t.is("size") ? 0 : p.type(t.op) == "@N" ? 1 : 2;
    }
    void equate(const Expr& h) {
        if (!h.is("=="))
            return;
        auto a = root(h[0]), b = root(h[1]);
        if (rank(a) == 2 || rank(b) == 2 || a == b || (a.is("size") && b.is("size")))
            return;
        if (rank(a) > rank(b))
            std::swap(a, b);
        subst[b.key()] = a;
    }
    Expr simplify(Expr t, size_t depth = 0) const {
        check(depth < 256, "collection depth");
        t = root(std::move(t));
        if (t.leaf())
            return t;
        for (auto& child : t.args)
            child = simplify(std::move(child), depth + 1);
        auto& a = t.args.at(0);
        if (t.is("@N") && digits(a.op))
            return a;
        if (t.is("!") && a.is("!"))
            return a[0];
        if (a.is("true") || a.is("false")) {
            if (t.is("!"))
                return truth(a.is("false"));
            if (t.op.starts_with("forall") || t.op.starts_with("exists"))
                return a;
        }
        if (t.args.size() == 1)
            return t;
        auto& b = t.args.at(1);
        if (t.is("?")) {
            if (a.is("true") || b == t[2])
                return b;
            if (a.is("false"))
                return t[2];
            if (b.is("true") && t[2].is("false"))
                return a;
            return t;
        }
        if (a.op.size() <= 6 && b.op.size() <= 6 && digits(a.op) && digits(b.op)) {
            if (t.is("<"))
                return truth(number(a.op) < number(b.op));
            if (t.is("<="))
                return truth(number(a.op) <= number(b.op));
            if (t.is("=="))
                return truth(a == b);
            if (t.is("!="))
                return truth(a != b);
        }
        if (t.is("==>")) {
            if (a == b || a.is("false") || b.is("true"))
                return truth(true);
            if (a.is("true"))
                return b;
        }
        if (a == b) {
            if (t.is("&&") || t.is("||"))
                return a;
            if (t.is("==") || t.is("<=") || t.is(">="))
                return truth(true);
            if (t.is("!=") || t.is("<") || t.is(">"))
                return truth(false);
        }
        if (t.is("&&") || t.is("||")) {
            auto identity = truth(t.is("&&")), absorbing = truth(t.is("||"));
            if (a == identity)
                return b;
            if (b == identity)
                return a;
            if (a == absorbing || b == absorbing)
                return absorbing;
        }
        if (t.is("+") && a.is("0"))
            return b;
        if ((t.is("+") || t.is("-")) && b.is("0"))
            return a;
        if (t.is("*") && (a.is("0") || b.is("0")))
            return {"0"};
        if (t.is("*") && (a.is("1") || b.is("1")))
            return a.is("1") ? b : a;
        static const Set swap{"==", "!=", "+", "*", "&&", "||"};
        if (swap.contains(t.op) && b.key() < a.key())
            std::swap(a, b);
        return t;
    }
};
} // namespace
std::optional<Parsed> collection(const Parsed& p) {
    const auto premises = p.conditional ? conjunctions(p.statement[0]) : std::vector<Expr>{};
    Simplifier s{p};
    for (auto& h : premises)
        s.equate(h);
    Parsed view;
    view.statement = view.goal = s.simplify(p.goal);
    if (view.goal.is("true"))
        return {};
    Expr cond;
    for (auto& h : premises) {
        auto t = s.simplify(h);
        if (t.is("true"))
            continue;
        if (t.is("false") || instance(p, t, view.goal))
            return {};
        cond = cond.op.empty() ? t : Expr{"&&", {cond, t}};
    }
    if (!cond.op.empty()) {
        view.conditional = true;
        view.statement = {"==>", {cond, view.goal}};
    }
    for (auto& param : p.types)
        if (view.statement.uses(param.first))
            view.types.push_back(param);
    return view;
}
} // namespace math::review
namespace math {
void review_tests(const Strings& args) {
    check(args.empty(), "review-tests");
    using review::Expr;
    auto view = [](Expr h, Expr g) {
        review::Parsed p;
        p.types = {{"s", "@Seq<@Z>"}, {"n", "@N"}, {"i", "@N"}, {"x", "@Z"}};
        p.conditional = true;
        p.goal = g;
        p.statement = {"==>", {h, g}};
        return review::collection(p).has_value();
    };
    Expr n{"n"}, i{"i"}, a{"#bound0"}, b{"#bound1"}, size{"size", {{"s"}}}, length{"==", {size, n}};
    check(!view(length, {"==", {n, size}}), "length");
    for (bool one : {false, true}) {
        Expr literal{"@N", {{one ? "1" : "0"}}};
        check(view(length, {"==", {{"+", {n, literal}}, size}}) == one, "shifted length");
    }
    check(view({"||", {length, {"==", {n, {"0"}}}}}, length), "conditional");
    Expr all{"forall@N", {{"<", {a, n}}}};
    check(!view(all, {"<", {i, n}}) && view(all, {"<", {{"x"}, n}}) && view(all, {"<", {n, i}}), "instance");
    Expr nested{"forall@N", {{"forall@N", {{"<", {a, b}}}}}};
    check(!view(nested, {"forall@N", {{"<", {i, a}}}}) && view(nested, {"forall@N", {{"<", {a, i}}}}), "opening");
}
} // namespace math
