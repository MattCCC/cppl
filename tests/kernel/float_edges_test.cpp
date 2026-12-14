// Every row of float_edges.tsv, the test vectors of formal/rocq/FloatExamples.v
// as bit patterns: a float primitive applied to literals is well typed and
// normalizes, in the kernel, to the literal the row states, and a literal is
// well typed exactly when the row says it is canonical (RFC 0030).

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdint>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace {

namespace k = cppl::kernel;

constexpr k::IntType kBit{1, k::Signedness::Unsigned};

const std::map<std::string, k::FloatOp> kOperations = {
    {"fadd", k::FloatOp::FAdd},         {"fsub", k::FloatOp::FSub},      {"fmul", k::FloatOp::FMul},
    {"fdiv", k::FloatOp::FDiv},         {"fneg", k::FloatOp::FNeg},      {"feq", k::FloatOp::FEq},
    {"flt", k::FloatOp::FLt},           {"fle", k::FloatOp::FLe},        {"funord", k::FloatOp::FUnord},
    {"is_nan", k::FloatOp::IsNan},      {"is_inf", k::FloatOp::IsInf},   {"is_finite", k::FloatOp::IsFinite},
    {"signbit", k::FloatOp::Signbit},   {"fof_int", k::FloatOp::FOfInt}, {"ftrunc", k::FloatOp::FTrunc},
    {"fconvert", k::FloatOp::FConvert},
};

k::FloatFormat format_of(const std::string& name) {
    CPPL_CHECK(name == "binary32" || name == "binary64");
    return name == "binary32" ? k::FloatFormat::Binary32 : k::FloatFormat::Binary64;
}

// uN, iN, or z for the mathematical integers `@Z`.
k::IntType integer_of(const std::string& name) {
    if (name == "z")
        return k::kMathInteger;
    const auto width = static_cast<std::uint16_t>(std::stoul(name.substr(1)));
    return k::IntType{width, name.front() == 'i' ? k::Signedness::Signed : k::Signedness::Unsigned};
}

k::Wide value_of(const std::string& text) {
    const bool negative = text.front() == '-';
    k::WideUnsigned magnitude = 0;
    for (std::size_t index = negative ? 1 : 0; index < text.size(); ++index) {
        magnitude = magnitude * 10u + static_cast<unsigned>(text[index] - '0');
    }
    return static_cast<k::Wide>(negative ? k::WideUnsigned{0} - magnitude : magnitude);
}

std::uint64_t bits_of(const std::string& text) {
    CPPL_CHECK(text.starts_with("0x"));
    return std::stoull(text.substr(2), nullptr, 16);
}

std::vector<std::string> fields(const std::string& line) {
    std::vector<std::string> found;
    std::stringstream stream(line);
    std::string field;
    while (std::getline(stream, field, '\t')) {
        found.push_back(field);
    }
    return found;
}

struct Case {
    k::Term term;
    k::Type type;
    k::Term expected;
};

// The term a row applies, its type, and the literal it must normalize to.
Case case_of(k::FloatOp op, k::FloatFormat format, const std::vector<std::string>& row) {
    const k::Type floating = k::Type::floating(format);
    if (op == k::FloatOp::FOfInt) {
        const std::size_t colon = row[3].find(':');
        const k::Term operand =
            k::Term::literal(integer_of(row[3].substr(0, colon)), value_of(row[3].substr(colon + 1)));
        return {k::Term::float_primitive(op, floating, {operand}), floating,
                k::Term::float_literal(format, bits_of(row[5]))};
    }
    const k::Term operand = k::Term::float_literal(format, bits_of(row[3]));
    if (op == k::FloatOp::FTrunc) {
        const k::IntType target = integer_of(row[4]);
        return {k::Term::float_primitive(op, k::Type{target}, {operand}), k::Type{target},
                k::Term::literal(target, value_of(row[5]))};
    }
    if (op == k::FloatOp::FConvert) {
        const k::FloatFormat target = format_of(row[4]);
        return {k::Term::float_primitive(op, k::Type::floating(target), {operand}), k::Type::floating(target),
                k::Term::float_literal(target, bits_of(row[5]))};
    }
    std::vector<k::Term> operands{operand};
    if (k::arity(op) == 2) {
        operands.push_back(k::Term::float_literal(format, bits_of(row[4])));
    }
    const k::Term term = k::Term::float_primitive(op, floating, std::move(operands));
    if (k::yields_boolean(op)) {
        return {term, k::Type{kBit}, k::Term::literal(kBit, value_of(row[5]))};
    }
    return {term, floating, k::Term::float_literal(format, bits_of(row[5]))};
}

} // namespace

CPPL_TEST(every_float_edge_row_normalizes_to_the_literal_it_states) {
    std::ifstream table(CPPL_FLOAT_EDGES);
    CPPL_CHECK(table.good());
    std::size_t rows = 0;
    std::string line;
    while (std::getline(table, line)) {
        if (line.empty() || line.front() == '#') {
            continue;
        }
        const std::vector<std::string> row = fields(line);
        CPPL_CHECK_EQ(row.size(), std::size_t{6});
        const k::FloatFormat format = format_of(row[2]);
        if (row[1] == "canonical") {
            const auto typed = k::type_of({}, {}, k::Term::float_literal(format, bits_of(row[3])), {});
            if (typed.has_value() != (row[5] == "1")) {
                ::cppl::testing::fail(__FILE__, __LINE__, "the kernel does not type the literal of '" + line + "'");
            }
            ++rows;
            continue;
        }
        const auto op = kOperations.find(row[1]);
        CPPL_CHECK(op != kOperations.end());
        const Case stated = case_of(op->second, format, row);
        const auto typed = k::type_of({}, {}, stated.term, {});
        const auto normalized = k::normalize({}, stated.term, {});
        if (!typed.has_value() || !(*typed == stated.type) || !normalized.has_value() ||
            !(*normalized == stated.expected)) {
            ::cppl::testing::fail(__FILE__, __LINE__,
                                  "the kernel does not normalize '" + line + "' to the literal it states");
        }
        ++rows;
    }
    CPPL_CHECK(rows >= 80u);
}
