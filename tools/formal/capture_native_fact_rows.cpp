// Build-time capture of the actual native fact table, NOT a runtime checker.
// Output consists only of fixed Gallina constructors and integer literals.
#include "cppl/kernel/floating.hpp"
#include "cppl/kernel/integer_facts.hpp"

#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

namespace k = cppl::kernel;
namespace {
[[noreturn]] void refuse() {
    throw std::runtime_error("unexpected native fact syntax");
}
std::string fmt(k::FloatFormat f) {
    switch (f) {
        case k::FloatFormat::Binary32:
            return "Binary32";
        case k::FloatFormat::Binary64:
            return "Binary64";
    }
    refuse();
}
std::string sign(k::Signedness s) {
    switch (s) {
        case k::Signedness::Signed:
            return "true";
        case k::Signedness::Unsigned:
            return "false";
    }
    refuse();
}
std::string ty(const k::Type& t) {
    if (const auto* i = std::get_if<k::IntType>(&t.node))
        return "(TInt " + std::to_string(i->width) + "%nat " + sign(i->signedness) + ")";
    if (const auto* f = std::get_if<k::FloatType>(&t.node))
        return "(TFloat " + fmt(f->format) + ")";
    refuse();
}
std::string op(k::PrimOp x) {
    switch (x) {
        case k::PrimOp::AddWrap:
            return "AddWrap";
        case k::PrimOp::SubWrap:
            return "SubWrap";
        case k::PrimOp::MulWrap:
            return "MulWrap";
        case k::PrimOp::Equal:
            return "OEq";
        case k::PrimOp::NotEqual:
            return "ONe";
        case k::PrimOp::Less:
            return "OLt";
        case k::PrimOp::LessEqual:
            return "OLe";
        case k::PrimOp::Greater:
            return "OGt";
        case k::PrimOp::GreaterEqual:
            return "OGe";
        case k::PrimOp::Not:
            return "ONot";
        case k::PrimOp::Select:
            return "OSelect";
        case k::PrimOp::AddFits:
            return "AddFits";
        case k::PrimOp::SubFits:
            return "SubFits";
        case k::PrimOp::MulFits:
            return "MulFits";
        case k::PrimOp::Quotient:
            return "OQuot";
        case k::PrimOp::Remainder:
            return "ORem";
        case k::PrimOp::Convert:
            return "OConvert";
    }
    refuse();
}
std::string fop(k::FloatOp x) {
    switch (x) {
        case k::FloatOp::FAdd:
            return "FAdd";
        case k::FloatOp::FSub:
            return "FSub";
        case k::FloatOp::FMul:
            return "FMul";
        case k::FloatOp::FDiv:
            return "FDiv";
        case k::FloatOp::FNeg:
            return "FNeg";
        case k::FloatOp::FEq:
            return "FEq";
        case k::FloatOp::FLt:
            return "FLt";
        case k::FloatOp::FLe:
            return "FLe";
        case k::FloatOp::FUnord:
            return "FUnord";
        case k::FloatOp::IsNan:
            return "IsNan";
        case k::FloatOp::IsInf:
            return "IsInf";
        case k::FloatOp::IsFinite:
            return "IsFinite";
        case k::FloatOp::Signbit:
            return "Signbit";
        case k::FloatOp::FOfInt:
            return "FOfInt";
        case k::FloatOp::FTrunc:
            return "FTrunc";
        case k::FloatOp::FConvert:
            return "FConvert";
    }
    refuse();
}
template <class T, class F> std::string list(const std::vector<T>& xs, F encode) {
    std::string out = "[";
    for (const auto& x : xs) {
        if (out.size() > 1)
            out += ';';
        out += encode(x);
    }
    return out + "]";
}
std::string term(const k::Term& t) {
    if (const auto* v = std::get_if<k::Var>(&t.node))
        return "(Var " + std::to_string(v->index.value) + "%nat)";
    if (const auto* v = std::get_if<k::Literal>(&t.node))
        return "(Lit " + std::to_string(v->type.width) + "%nat " + sign(v->type.signedness) + " (" +
               k::describe(v->value) + ")%Z)";
    if (const auto* v = std::get_if<k::Prim>(&t.node))
        return "(Prim " + op(v->op) + " " + std::to_string(v->type.width) + "%nat " + sign(v->type.signedness) + " " +
               list(v->arguments, term) + ")";
    if (const auto* v = std::get_if<k::FloatLiteral>(&t.node))
        return "(FLit " + fmt(v->format) + " " + std::to_string(v->bits) + "%Z)";
    if (const auto* v = std::get_if<k::FloatPrim>(&t.node))
        return "(FPrim " + fop(v->op) + " " + ty(v->type) + " " + list(v->arguments, term) + ")";
    refuse(); // Fact tables may not silently introduce other term constructors.
}
std::string prop(const k::Proposition& p) {
    if (const auto* e = std::get_if<k::Eq>(&p.node))
        return "(PEq " + ty(e->type) + " " + term(e->lhs) + " " + term(e->rhs) + ")";
    if (const auto* e = std::get_if<k::Forall>(&p.node))
        return "(PAll " + ty(e->binder) + " " + prop(*e->body) + ")";
    if (const auto* e = std::get_if<k::Exists>(&p.node))
        return "(PEx " + ty(e->binder) + " " + prop(*e->body) + ")";
    if (const auto* e = std::get_if<k::Implies>(&p.node))
        return "(PImp " + prop(*e->premise) + " " + prop(*e->conclusion) + ")";
    if (const auto* e = std::get_if<k::And>(&p.node))
        return "(PAnd " + prop(*e->left) + " " + prop(*e->right) + ")";
    if (const auto* e = std::get_if<k::Or>(&p.node))
        return "(POr " + prop(*e->left) + " " + prop(*e->right) + ")";
    if (std::holds_alternative<k::Falsity>(p.node))
        return "PFalse";
    refuse();
}
using row_fn = std::optional<k::Proposition> (*)(std::uint32_t, std::span<const k::Type>);
void row(bool& first, row_fn read, std::uint32_t n, const std::vector<k::Type>& ts) {
    if (!first)
        std::cout << ";\n";
    first = false;
    const auto p = read(n, ts);
    std::cout << "  ((" << n << "%nat," << list(ts, ty) << "),";
    if (p)
        std::cout << "Some " << prop(*p);
    else
        std::cout << "None";
    std::cout << ")";
}
void require_refused(row_fn read, std::uint32_t n, const std::vector<k::Type>& ts) {
    if (read(n, ts))
        refuse();
}
} // namespace
int main() try {
    const k::FloatFormat formats[] = {k::FloatFormat::Binary32, k::FloatFormat::Binary64};
    const k::Signedness signs[] = {k::Signedness::Signed, k::Signedness::Unsigned};
    const auto invalid_float = k::Type::floating(static_cast<k::FloatFormat>(2));
    const auto invalid_sign = k::Type::integer(32, static_cast<k::Signedness>(2));
    const auto good_int = k::Type::integer(32, k::Signedness::Signed);
    const auto invalid_width = k::Type::integer(65, k::Signedness::Signed);
    const auto other = k::Type::value("not-a-fact-type");
    for (std::uint32_t n = 0; n < k::kIntRows; ++n) {
        require_refused(k::int_row, n, {});
        require_refused(k::int_row, n, {other});
        require_refused(k::int_row, n, {good_int, good_int});
        require_refused(k::int_row, n, {invalid_sign});
        require_refused(k::int_row, n, {invalid_width});
        require_refused(k::int_row, n, {k::Type::integer(0, k::Signedness::Unsigned)});
        require_refused(k::int_row, n, {k::Type::integer(65, k::Signedness::Unsigned)});
        if (n < 6)
            for (std::uint16_t w = 1; w <= 64; ++w)
                require_refused(k::int_row, n, {k::Type::integer(w, k::Signedness::Unsigned)});
        if (n != 4 && n != 5 && n != 9)
            require_refused(k::int_row, n, {k::Type{k::kMathInteger}});
    }
    require_refused(k::int_row, k::kIntRows, {good_int});
    require_refused(k::int_row, std::numeric_limits<std::uint32_t>::max(), {good_int});
    for (std::uint32_t n = 0; n < k::kFloatRows; ++n) {
        require_refused(k::float_row, n, {});
        require_refused(k::float_row, n, {invalid_float});
        require_refused(k::float_row, n, {other});
        for (auto f : formats) {
            auto t = k::Type::floating(f);
            require_refused(k::float_row, n, {t, other});
            require_refused(k::float_row, n, {t, invalid_width});
            require_refused(k::float_row, n, {t, invalid_sign});
            require_refused(k::float_row, n, {t, good_int, good_int});
            if (n != 15 && n != 16 && n != 50)
                require_refused(k::float_row, n, {t, good_int});
        }
    }
    for (auto f : formats) {
        const auto t = k::Type::floating(f);
        require_refused(k::float_row, k::kFloatRows, {t});
        require_refused(k::float_row, std::numeric_limits<std::uint32_t>::max(), {t});
    }
    std::cout << "From Stdlib Require Import ZArith List.\nFrom CppL Require Import Syntax NativeFactRows.\n"
                 "From CppL Require IntFacts FloatFacts.\nImport ListNotations.\n"
                 "Definition captured_int : fact_snapshot := [\n";
    bool first = true;
    for (std::uint32_t n = 0; n < k::kIntRows; ++n)
        for (std::uint16_t w = 0; w <= 64; ++w)
            for (auto sign : {k::Signedness::Signed, k::Signedness::Unsigned})
                row(first, k::int_row, n, {k::Type::integer(w, sign)});
    std::cout << "\n].\nDefinition captured_float : fact_snapshot := [\n";
    first = true;
    for (std::uint32_t n = 0; n < k::kFloatRows; ++n)
        for (auto f : formats)
            row(first, k::float_row, n, {k::Type::floating(f)});
    for (std::uint32_t n : {15u, 16u, 50u})
        for (auto f : formats)
            for (std::uint16_t w = 0; w <= 64; ++w)
                for (auto s : signs)
                    row(first, k::float_row, n, {k::Type::floating(f), k::Type::integer(w, s)});
    std::cout
        << "\n].\n"
           "Theorem captured_int_matches : captured_int = reference_snapshot IntFacts.int_row int_keys.\n"
           "Proof. vm_compute. reflexivity. Qed.\n"
           "Theorem captured_float_matches : captured_float = reference_snapshot FloatFacts.float_row float_keys.\n"
           "Proof. vm_compute. reflexivity. Qed.\n"
           "Definition int_capture_sound := captured_int_rows_sound captured_int captured_int_matches.\n"
           "Definition float_capture_sound := captured_float_rows_sound captured_float captured_float_matches.\n"
           "Definition int_capture_complete := captured_int_rows_complete captured_int captured_int_matches.\n"
           "Definition float_capture_complete := captured_float_rows_complete captured_float captured_float_matches.\n"
           "Print Assumptions captured_int_matches.\nPrint Assumptions captured_float_matches.\n"
           "Print Assumptions int_capture_sound.\nPrint Assumptions float_capture_sound.\n"
           "Print Assumptions int_capture_complete.\nPrint Assumptions float_capture_complete.\n";
    if (!std::cout)
        return 1;
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
