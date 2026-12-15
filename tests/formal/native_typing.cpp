// Exercise the actual kernel's public typing and float-primitive leaf.
// Expectations are independent of the kernel's arity and classification helpers.
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/floating.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <optional>
#include <span>
#include <string_view>
#include <vector>

using namespace cppl::kernel;

namespace {
const IntType i8{8, Signedness::Signed};
const IntType u16{16, Signedness::Unsigned};
const Type I{i8}, U{u16}, B{kBoolean}, Z{kMathInteger};
const Type F32 = Type::floating(FloatFormat::Binary32);
const Type F64 = Type::floating(FloatFormat::Binary64);
const Type A = Type::value("abstract", {I, F32});
const Type D = Type::indexed(I, 4);

// One operand per type of the universe; the variables are the innermost A and D.
const std::array<Term, 8> values{Term::literal(i8, 1),
                                 Term::literal(u16, 2),
                                 Term::literal(kBoolean, 1),
                                 Term::literal(kMathInteger, -1),
                                 Term::float_literal(FloatFormat::Binary32, 0x3f800000),
                                 Term::float_literal(FloatFormat::Binary64, 0x3ff0000000000000ULL),
                                 Term::variable(VarIndex{1}),
                                 Term::variable(VarIndex{0})};

struct CapturedRow {
    unsigned tag, annotation;
    std::vector<unsigned> args;
    unsigned result;
};
const std::array<Type, 8> capture_universe{I, U, B, Z, F32, F64, A, D};
unsigned type_index(const Type& t) {
    for (unsigned i = 0; i < capture_universe.size(); ++i)
        if (capture_universe[i] == t)
            return i;
    std::abort(); // Never encode an unrecognized result as a rejection.
}
unsigned result_code(const std::expected<Type, CoreError>& result) {
    return result ? type_index(*result) + 1 : 0;
}
std::vector<CapturedRow> captured_float, captured_integer, captured_element;
void capture_float(unsigned tag, const Type& ann, std::span<const Type> args,
                   const std::expected<Type, CoreError>& result) {
    CapturedRow row{tag, type_index(ann), {}, result_code(result)};
    for (const auto& a : args)
        row.args.push_back(type_index(a));
    captured_float.push_back(std::move(row));
}
void capture_integer(unsigned tag, const Type& ann, std::span<const unsigned> args,
                     const std::expected<Type, CoreError>& result) {
    captured_integer.push_back({tag, type_index(ann), {args.begin(), args.end()}, result_code(result)});
}
void write_rows(const char* name, const std::vector<CapturedRow>& rows) {
    std::cout << "Definition " << name << " : list typing_row := List.concat [\n";
    for (std::size_t i = 0; i < rows.size(); ++i) {
        if (i % 256 == 0)
            std::cout << (i ? ";\n[\n" : "[\n");
        else
            std::cout << ";\n";
        const auto& r = rows[i];
        std::cout << "  ((" << r.tag << "," << r.annotation << ",[";
        for (std::size_t j = 0; j < r.args.size(); ++j)
            std::cout << (j ? ";" : "") << r.args[j];
        std::cout << "])," << r.result << ")";
        if (i % 256 == 255 || i + 1 == rows.size())
            std::cout << "\n]";
    }
    std::cout << "\n].\n";
}

// Expected rule by declaration tag, not by the production arity helpers.
std::optional<Type> expected_float(unsigned tag, const Type& annotation, std::span<const Type> args) {
    if (tag >= 16)
        return std::nullopt;
    const bool binary = tag <= 3 || (tag >= 5 && tag <= 8);
    if (args.size() != (binary ? 2u : 1u))
        return std::nullopt;
    if (tag == 13)
        return annotation.is_float() && args[0].is_integer() ? std::optional{annotation} : std::nullopt;
    if (tag == 14)
        return (annotation == I || annotation == U || annotation == B) && args[0].is_float() ? std::optional{annotation}
                                                                                             : std::nullopt;
    if (tag == 15)
        return annotation.is_float() && args[0].is_float() ? std::optional{annotation} : std::nullopt;
    if (!annotation.is_float())
        return std::nullopt;
    for (const auto& a : args)
        if (a != annotation)
            return std::nullopt;
    return tag >= 5 ? B : annotation;
}
std::size_t test_float_leaf() {
    const std::array<Type, 8> universe{I, U, B, Z, F32, F64, A, D};
    std::size_t comparisons = 0;
    const auto test = [&](unsigned tag, const Type& ann, std::span<const Type> args) {
        const auto actual = float_primitive_type(static_cast<FloatOp>(tag), ann, args);
        capture_float(tag, ann, args, actual);
        const auto want = expected_float(tag, ann, args);
        assert(actual.has_value() == want.has_value());
        if (want)
            assert(*actual == *want);
        if (tag >= 16)
            assert(actual.error().kind == CoreErrorKind::MalformedPrimitive);
        ++comparisons;
    };
    for (unsigned tag = 0; tag < 16; ++tag) {
        for (const auto& ann : universe) {
            test(tag, ann, {});
            for (const auto& a : universe) {
                const std::array one{a};
                test(tag, ann, one);
                for (const auto& b : universe) {
                    const std::array two{a, b};
                    test(tag, ann, two);
                }
            }
            const std::array three{F32, F32, F32};
            test(tag, ann, three);
        }
    }
    for (unsigned tag = 16; tag < 256; ++tag) {
        for (const auto& ann : {F32, F64}) {
            const std::array args{ann, ann, ann};
            for (std::size_t n = 0; n <= args.size(); ++n)
                test(tag, ann, std::span(args).first(n));
        }
    }
    // Unknown format/invalid annotation must be rejected independently of arity.
    assert(!float_primitive_type(FloatOp::FNeg, Type::floating(static_cast<FloatFormat>(255)), std::array{F32}));
    assert(!float_primitive_type(FloatOp::FTrunc, Type::integer(65, Signedness::Signed), std::array{F32}));
    return comparisons;
}

std::optional<Type> expected_integer(unsigned tag, const Type& ann, std::span<const Type> args) {
    if (tag >= 17)
        return std::nullopt;
    const unsigned arity = tag == 8 ? 3 : (tag == 7 || tag == 16 ? 1 : 2);
    if (args.size() != arity)
        return std::nullopt;
    if (tag == 7 && ann != B)
        return std::nullopt;
    if (tag >= 11 && tag <= 13 && ann == Z)
        return std::nullopt;
    if (tag == 16)
        return args[0].is_integer() ? std::optional{ann} : std::nullopt;
    for (std::size_t i = 0; i < args.size(); ++i)
        if (args[i] != (tag == 8 && i == 0 ? B : ann))
            return std::nullopt;
    return (tag >= 1 && tag <= 7) || (tag >= 11 && tag <= 13) ? B : ann;
}
std::size_t test_native_dispatch() {
    Context context;
    CoreLimits limits;
    limits.max_term_depth = 1;
    const std::array<Type, 8> universe{I, U, B, Z, F32, F64, A, D};
    const std::array locals{A, D};
    std::size_t comparisons = 0;
    const auto test = [&](unsigned tag, const Type& ann, std::span<const unsigned> indices) {
        std::vector<Type> arg_types;
        std::vector<Term> args;
        for (const auto i : indices) {
            arg_types.push_back(universe[i]);
            args.push_back(values[i]);
        }
        const auto want = expected_integer(tag, ann, arg_types);
        const auto actual = type_of(
            context, locals, Term::primitive(static_cast<PrimOp>(tag), ann.integer_type(), std::move(args)), limits);
        capture_integer(tag, ann, indices, actual);
        assert(actual.has_value() == want.has_value());
        if (want)
            assert(*actual == *want);
        ++comparisons;
    };
    for (unsigned tag = 0; tag < 17; ++tag) {
        for (const auto& ann : {I, U, B, Z}) {
            test(tag, ann, {});
            for (unsigned a = 0; a < values.size(); ++a) {
                const std::array one{a};
                test(tag, ann, one);
                for (unsigned b = 0; b < values.size(); ++b) {
                    const std::array two{a, b};
                    test(tag, ann, two);
                    if (tag == 8)
                        for (unsigned c = 0; c < values.size(); ++c) {
                            const std::array three{a, b, c};
                            test(tag, ann, three);
                        }
                }
            }
        }
    }
    for (unsigned tag = 17; tag < 256; ++tag) {
        for (const auto& ann : {I, U, B, Z}) {
            const auto term = Term::primitive(static_cast<PrimOp>(tag), ann.integer_type(), {});
            const auto typed = type_of(context, {}, term, limits);
            capture_integer(tag, ann, {}, typed);
            assert(!typed && typed.error().kind == CoreErrorKind::MalformedPrimitive);
            ++comparisons;
        }
    }
    for (unsigned tag = 16; tag < 256; ++tag) {
        for (const auto& ann : {F32, F64}) {
            const auto term = Term::float_primitive(static_cast<FloatOp>(tag), ann, {});
            const auto typed = type_of(context, {}, term, limits);
            assert(!typed && typed.error().kind == CoreErrorKind::MalformedPrimitive);
        }
    }
    // All eight term alternatives, reverse binders and declared argument order.
    assert(type_of(context, locals, Term::variable(VarIndex{1}), limits) == A);
    assert(!type_of(context, locals, Term::variable(VarIndex{2}), limits));
    assert(type_of(context, locals, Term::project(A, 1, values[6]), limits) == F32);
    assert(!type_of(context, locals, Term::project(A, 2, values[6]), limits));
    assert(!type_of(context, locals, Term{Projection{A, 0, {}}}, limits));
    assert(!type_of(context, locals, Term{Projection{A, 0, {values[6], values[6]}}}, limits));
    assert(type_of(context, locals, Term::element(D, values[7], Term::literal(i8, -1)), limits) == I);
    assert(!type_of(context, locals, Term::element(D, values[7], values[4]), limits));
    assert(!type_of(context, locals, Term{Element{D, {values[7]}}}, limits));
    assert(type_of(context, {}, values[4], limits) == F32);
    assert(!type_of(context, {}, Term::float_literal(FloatFormat::Binary32, 0x7f800001), limits));
    assert(type_of(context, {}, Term::float_primitive(FloatOp::FOfInt, F32, {values[0]}), limits) == F32);
    assert(context.define({DefId{0}, "first", {I, U}, I, Term::variable(VarIndex{1})}));
    assert(type_of(context, {}, Term::call(DefId{0}, {values[0], values[1]}), limits) == I);
    assert(!type_of(context, {}, Term::call(DefId{0}, {values[1], values[0]}), limits));
    assert(!type_of(context, {}, Term::call(DefId{1}, {}), limits));
    limits.max_term_depth = 0;
    assert(type_of(context, {}, values[0], limits) == I);
    assert(!type_of(context, {}, Term::call(DefId{0}, {values[0], values[1]}), limits));
    limits.max_term_depth = std::numeric_limits<std::uint32_t>::max();
    assert(!type_of(context, {}, values[0], limits));
    return comparisons;
}

// The element domains a row's form names, over the key and value type indices.
// Only form 0 is the nominal lookup signature; 1 to 3 and 6 miss it in one place.
Type element_domain(unsigned form, unsigned key, unsigned value) {
    const Type &K = capture_universe[key], &V = capture_universe[value];
    switch (form) {
        case 0:
            return Type::value("cppl:math:lookup", {K, V});
        case 1:
            return Type::value("cppl:math:lookups", {K, V});
        case 2:
            return Type::value("cppl:math:lookup", {K});
        case 3:
            return Type::value("cppl:math:lookup", {K, V, K});
        case 4:
            return Type::indexed(K, 4);
        case 5:
            return K;
        default:
            return Type::value("cppl:math:lookup", {K, Type::indexed(V, 0)});
    }
}
// Subjects: 0 is of the row's domain, 1 of the domain with key and value
// traded, 2 of A and 3 of D. An operand has the type its index names, so the
// first four are the integers.
std::optional<Type> expected_element(unsigned form, unsigned key, unsigned value, std::span<const unsigned> operands) {
    if (operands.size() != 2)
        return std::nullopt;
    const unsigned subject = operands[0], index = operands[1];
    const bool of_domain = subject == 0 || (subject == 1 && key == value);
    if (form == 0)
        return of_domain && index == key ? std::optional{capture_universe[value]} : std::nullopt;
    if (form == 4)
        return (of_domain || (subject == 3 && key == 0)) && index < 4 ? std::optional{capture_universe[key]}
                                                                      : std::nullopt;
    if (form == 5)
        return key == 7 && (of_domain || subject == 3) && index < 4 ? std::optional{I} : std::nullopt;
    return std::nullopt;
}
std::size_t test_elements() {
    Context context;
    CoreLimits limits;
    limits.max_term_depth = 1;
    const std::array<unsigned, 4> subjects{2, 3, 1, 0};
    std::size_t comparisons = 0, accepted = 0;
    const auto test = [&](unsigned form, unsigned key, unsigned value, const std::vector<unsigned>& operands) {
        const Type domain = element_domain(form, key, value);
        const std::array locals{element_domain(form, value, key), domain, A, D};
        std::vector<Term> arguments;
        for (std::size_t i = 0; i < operands.size(); ++i)
            arguments.push_back(i == 0 ? Term::variable(VarIndex{subjects[operands[0]]}) : values[operands[i]]);
        const auto actual = type_of(context, locals, Term{Element{domain, std::move(arguments)}}, limits);
        CapturedRow row{form, key, {value}, result_code(actual)};
        row.args.insert(row.args.end(), operands.begin(), operands.end());
        captured_element.push_back(std::move(row));
        const auto want = expected_element(form, key, value, operands);
        assert(actual.has_value() == want.has_value());
        if (want) {
            assert(*actual == *want);
            ++accepted;
        }
        ++comparisons;
    };
    for (unsigned form = 0; form < 7; ++form) {
        for (unsigned value = 0; value < (form == 0 ? 8u : 1u); ++value) {
            for (unsigned key = 0; key < 8; ++key) {
                test(form, key, value, {});
                test(form, key, value, {0});
                for (unsigned subject = 0; subject < subjects.size(); ++subject)
                    for (unsigned operand = 0; operand < values.size(); ++operand)
                        test(form, key, value, {subject, operand});
                test(form, key, value, {0, key, key});
            }
        }
    }
    assert(accepted == 120);
    return comparisons;
}
} // namespace

int main(int argc, char** argv) {
    if (argc > 2 || (argc == 2 && std::string_view(argv[1]) != "--capture"))
        return 2;
    const auto float_cases = test_float_leaf();
    const auto int_cases = test_native_dispatch();
    const auto element_cases = test_elements();
    assert(captured_float.size() == float_cases && captured_integer.size() == int_cases);
    assert(captured_element.size() == element_cases);
    if (argc == 2) {
        std::cout << "From Stdlib Require Import List Arith.\n"
                     "From CppL Require Import NativeTypingValidation.\n"
                     "Import ListNotations.\nLocal Open Scope nat_scope.\n";
        write_rows("captured_float_rows", captured_float);
        write_rows("captured_integer_rows", captured_integer);
        write_rows("captured_element_rows", captured_element);
        std::cout << "Example captured_float_matches : captured_float_rows = float_reference_rows.\n"
                     "Proof. vm_compute. reflexivity. Qed.\n"
                     "Example captured_integer_matches : captured_integer_rows = integer_reference_rows.\n"
                     "Proof. vm_compute. reflexivity. Qed.\n"
                     "Example captured_element_matches : captured_element_rows = element_reference_rows.\n"
                     "Proof. vm_compute. reflexivity. Qed.\n"
                     "Print Assumptions captured_float_matches.\n"
                     "Print Assumptions captured_integer_matches.\n"
                     "Print Assumptions captured_element_matches.\n";
        if (!std::cout)
            return 1;
    } else {
        std::cout << "native typing: " << float_cases << " float leaf, " << int_cases << " integer dispatch and "
                  << element_cases << " element cases passed\n";
    }
    return 0;
}
