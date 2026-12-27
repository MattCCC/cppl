#include "cppl/vir/capability.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"

#include <array>
#include <bit>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <type_traits>
#include <variant>

namespace cppl::vir {

std::string describe(const Type& type) {
    if (type.is_void())
        return "void";
    // A value that stands for a C++ representation is named the way it was
    // written, not by the scalar it is carried in: a diagnostic about a scoped
    // enum should say `State`, not `i32`.
    if (type.representation.is_known() && !type.representation.name.empty()) {
        return type.representation.name;
    }
    if (type.is_value())
        return "abstract value";
    if (type.is_proposition())
        return "Prop";
    if (type.is_boolean()) {
        return "bool";
    }
    if (const auto* floating = std::get_if<FloatType>(&type.node)) {
        return "binary" + std::to_string(floating->width);
    }
    const IntType& integer = type.integer_type();
    if (integer.width == 0) {
        return integer.is_signed ? "@Z" : "@N";
    }
    return (integer.is_signed ? "i" : "u") + std::to_string(integer.width);
}

// How a place is written, for diagnostics. The spelling the bridge recorded is
// what the author wrote, so it is preferred; the structural form is the
// fallback when a place was built without one.
std::string describe(const Place& place) {
    if (!place.spelling.empty()) {
        return place.spelling;
    }
    std::string text;
    switch (place.root.kind) {
        case PlaceRoot::Kind::Parameter:
            text = "parameter#" + std::to_string(place.root.id);
            break;
        case PlaceRoot::Kind::Deref:
            text = "*(#" + std::to_string(place.root.id) + "@" + std::to_string(place.root.version) + ")";
            break;
        case PlaceRoot::Kind::Local:
            text = "local#" + std::to_string(place.root.id);
            break;
    }
    for (const PlaceStep& step : place.path) {
        switch (step.kind) {
            case PlaceStep::Kind::Field:
                text += ".field" + std::to_string(step.index);
                break;
            case PlaceStep::Kind::Element:
                text += "[" + std::to_string(step.index) + "]";
                break;
            case PlaceStep::Kind::SymbolicElement:
                text += "[#" + std::to_string(step.symbol) + "]";
                break;
        }
    }
    return text;
}

std::string describe(CapabilityKind kind) {
    switch (kind) {
        case CapabilityKind::Readable:
            return "readable";
        case CapabilityKind::Writable:
            return "writable";
        case CapabilityKind::ValidRange:
            return "valid_range";
    }
    return "unknown capability";
}

std::string describe(const Capability& capability) {
    std::string text = (capability.nullable ? describe(capability.place) + " == nullptr || " : std::string()) +
                       describe(capability.kind) + "(" + describe(capability.place);
    if (!capability.extent.empty()) {
        text += ", " + describe(capability.extent.front());
    }
    return text + ")";
}

std::string describe(BinaryOp op) {
    switch (op) {
        case BinaryOp::Add:
            return "+";
        case BinaryOp::Sub:
            return "-";
        case BinaryOp::Mul:
            return "*";
        case BinaryOp::Equal:
            return "==";
        case BinaryOp::NotEqual:
            return "!=";
        case BinaryOp::Less:
            return "<";
        case BinaryOp::LessEqual:
            return "<=";
        case BinaryOp::Greater:
            return ">";
        case BinaryOp::GreaterEqual:
            return ">=";
        case BinaryOp::And:
            return "&&";
        case BinaryOp::Or:
            return "||";
        case BinaryOp::Div:
            return "/";
        case BinaryOp::Rem:
            return "%";
        case BinaryOp::ShiftLeft:
            return "<<";
        case BinaryOp::ShiftRight:
            return ">>";
        case BinaryOp::BitAnd:
            return "&";
        case BinaryOp::BitOr:
            return "|";
        case BinaryOp::BitXor:
            return "^";
        case BinaryOp::AddWrapping:
        case BinaryOp::AddOverflows:
            return "+";
        case BinaryOp::SubWrapping:
        case BinaryOp::SubOverflows:
            return "-";
        case BinaryOp::MulWrapping:
        case BinaryOp::MulOverflows:
            return "*";
    }
    return "<unknown-operator>";
}

std::string spelled(const Type& type) {
    return type.representation.name.empty() ? describe(type) : type.representation.name;
}

namespace {

// A floating literal as the shortest decimal that reads back as its value,
// marked `f` where it is binary32, as C++ would spell it.
std::string spelled_floating(std::uint64_t bits, const Type& type) {
    std::array<char, 64> text{};
    const auto* floating = std::get_if<FloatType>(&type.node);
    const bool single = floating != nullptr && floating->width == 32;
    const std::to_chars_result written =
        single ? std::to_chars(text.data(), text.data() + text.size(),
                               std::bit_cast<float>(static_cast<std::uint32_t>(bits)))
               : std::to_chars(text.data(), text.data() + text.size(), std::bit_cast<double>(bits));
    std::string spelled(text.data(), written.ptr);
    if (spelled.find_first_of(".ein") == std::string::npos) {
        spelled += ".0";
    }
    return single ? spelled + "f" : spelled;
}

// A floating operation as C++ spells it: a literal, `-x`, `(T)x` for a
// conversion to `type`, or `(x op y)`.
std::string describe_floating(const Floating& node, const Type& type) {
    using Op = Floating::Op;
    if (node.op == Op::Literal) {
        return spelled_floating(node.bits, type);
    }
    if (node.operands.size() == 1) {
        return (node.op == Op::Neg ? "-" : "(" + spelled(type) + ")") + describe(node.operands[0]);
    }
    if (node.operands.size() != 2) {
        return "<malformed-floating>";
    }
    std::string_view infix = "?";
    switch (node.op) {
        case Op::Add:
            infix = "+";
            break;
        case Op::Sub:
            infix = "-";
            break;
        case Op::Mul:
            infix = "*";
            break;
        case Op::Div:
            infix = "/";
            break;
        case Op::Equal:
            infix = "==";
            break;
        case Op::NotEqual:
            infix = "!=";
            break;
        case Op::Less:
            infix = "<";
            break;
        case Op::LessEqual:
            infix = "<=";
            break;
        case Op::Greater:
            infix = ">";
            break;
        case Op::GreaterEqual:
            infix = ">=";
            break;
        case Op::Literal:
        case Op::Neg:
        case Op::FromInteger:
        case Op::Truncate:
        case Op::Convert:
            return "<malformed-floating>";
    }
    return "(" + describe(node.operands[0]) + " " + std::string(infix) + " " + describe(node.operands[1]) + ")";
}

} // namespace

std::string describe(const Expr& expr) {
    // A conversion is spelled as the cast it is, or would be if written, so a
    // diagnostic shows where C++ converted a value and to what.
    if (const auto* conversion = std::get_if<Conversion>(&expr.node)) {
        return conversion->operands.size() == 1 ? "(" + spelled(expr.type) + ")" + describe(conversion->operands[0])
                                                : "<malformed-conversion>";
    }
    return std::visit(
        [&expr](const auto& node) -> std::string {
            using Node = std::decay_t<decltype(node)>;

            if constexpr (std::is_same_v<Node, ParameterRef>) {
                return node.name;
            } else if constexpr (std::is_same_v<Node, IntLiteral>) {
                return std::to_string(node.value);
            } else if constexpr (std::is_same_v<Node, Call>) {
                std::string text = node.callee_name + "(";
                for (std::size_t index = 0; index < node.arguments.size(); ++index) {
                    if (index != 0) {
                        text += ", ";
                    }
                    text += describe(node.arguments[index]);
                }
                text += ")";
                return text;
            } else if constexpr (std::is_same_v<Node, Universal>) {
                return node.body.size() == 1
                           ? "forall(" + std::to_string(node.binders.size()) + "). " + describe(node.body[0])
                           : "<malformed-universal>";
            } else if constexpr (std::is_same_v<Node, Existential>) {
                return node.body.size() == 1
                           ? "exists(" + std::to_string(node.binders.size()) + "). " + describe(node.body[0])
                           : "<malformed-existential>";
            } else if constexpr (std::is_same_v<Node, Implication>) {
                return node.operands.size() == 2
                           ? "(" + describe(node.operands[0]) + " ==> " + describe(node.operands[1]) + ")"
                           : "<malformed-implication>";
            } else if constexpr (std::is_same_v<Node, Connective>) {
                const auto op = node.kind == Connective::Kind::Conjunction   ? " && "
                                : node.kind == Connective::Kind::Disjunction ? " || "
                                                                             : " <==> ";
                return node.operands.size() == 2
                           ? "(" + describe(node.operands[0]) + op + describe(node.operands[1]) + ")"
                           : "<malformed-connective>";
            } else if constexpr (std::is_same_v<Node, Projection>) {
                return node.operands.size() == 1
                           ? "project<" + std::to_string(node.index) + ">(" + describe(node.operands[0]) + ")"
                           : "<malformed-projection>";
            } else if constexpr (std::is_same_v<Node, Element>) {
                // Spelled as the subscript it denotes: this reaches users in
                // goals and diagnostics.
                return node.operands.size() == 2 ? describe(node.operands[0]) + "[" + describe(node.operands[1]) + "]"
                                                 : "<malformed-element>";
            } else if constexpr (std::is_same_v<Node, FormalEquality>) {
                return node.operands.size() == 2
                           ? "Eq<" + describe(node.operand_type) + ">(" + describe(node.operands[0]) + ", " +
                                 describe(node.operands[1]) + ")"
                           : "<malformed-equality>";
            } else if constexpr (std::is_same_v<Node, Negation>) {
                return node.operands.size() == 1 ? "!(" + describe(node.operands[0]) + ")" : "<malformed-negation>";
            } else if constexpr (std::is_same_v<Node, Conditional>) {
                return node.operands.size() == 3
                           ? "if(" + describe(node.operands[0]) + ", " + describe(node.operands[1]) + ", " +
                                 describe(node.operands[2]) + ")"
                           : "<malformed-conditional>";
            } else if constexpr (std::is_same_v<Node, PlaceVersion>) {
                return node.operands.size() == 2
                           ? "let " + describe(node.place) + "#" + std::to_string(node.version) + " = " +
                                 describe(node.operands[0]) + " in " + describe(node.operands[1])
                           : "<malformed-place>";
            } else if constexpr (std::is_same_v<Node, PlaceRef>) {
                return describe(node.place) + "#" + std::to_string(node.version);
            } else if constexpr (std::is_same_v<Node, Loop>) {
                std::string text = "loop#" + std::to_string(node.loop) + "(";
                for (std::size_t index = 0; index < node.operands.size(); ++index) {
                    text += (index != 0 ? ", " : "") + describe(node.operands[index]);
                }
                return text + ")";
            } else if constexpr (std::is_same_v<Node, ReturnState>) {
                std::string text = "complete(";
                for (const auto& operand : node.operands)
                    text += describe(operand) + "; ";
                return text + ")";
            } else if constexpr (std::is_same_v<Node, UnknownVersion>) {
                return node.operands.size() == 1
                           ? std::string(node.confined ? "havoc-in-type " : "havoc ") + describe(node.place) + "#" +
                                 std::to_string(node.version) + " in " + describe(node.operands.front())
                           : "<malformed-mutation>";
            } else if constexpr (std::is_same_v<Node, InitializedRead>) {
                return node.operands.size() == 2
                           ? "initialized(" + describe(node.operands[0]) + ", " + describe(node.operands[1]) + ")"
                           : "<malformed-initialized-read>";
            } else if constexpr (std::is_same_v<Node, ElementBound>) {
                return node.operands.size() == 2 && node.extent.size() == 1
                           ? "bounded(" + describe(node.operands[0]) + " < " + describe(node.extent.front()) + ") in " +
                                 describe(node.operands[1])
                           : "<malformed-bound>";
            } else if constexpr (std::is_same_v<Node, Iterate>) {
                std::string text = "next#" + std::to_string(node.loop) + "(";
                for (std::size_t index = 0; index < node.operands.size(); ++index) {
                    text += (index != 0 ? ", " : "") + describe(node.operands[index]);
                }
                return text + ")";
            } else if constexpr (std::is_same_v<Node, PathContradiction>) {
                std::string text = node.omitted ? "omit " + *node.omitted + " by contradiction " + node.evidence + "("
                                                : "contradiction " + node.evidence + "(";
                for (std::size_t index = 0; index < node.operands.size(); ++index) {
                    text += (index != 0 ? ", " : "") + describe(node.operands[index]);
                }
                return text + ")";
            } else if constexpr (std::is_same_v<Node, ExceptionalExit>) {
                std::string text = "throw(";
                for (std::size_t index = 0; index < node.operands.size(); ++index) {
                    text += (index != 0 ? ", " : "") + describe(node.operands[index]);
                }
                return text + ")";
            } else if constexpr (std::is_same_v<Node, CaseSplit>) {
                const std::size_t first_arm = 1 + node.discriminators;
                if (node.operands.size() != first_arm + node.arms.size()) {
                    return "<malformed-split>";
                }
                std::string text = (node.product ? "decompose " : "cases ") + describe(node.operands[0]) + " {";
                for (std::size_t index = 0; index < node.arms.size(); ++index) {
                    text += " " + node.arms[index].label + " => " + describe(node.operands[first_arm + index]) + ";";
                }
                return text + " }";
            } else if constexpr (std::is_same_v<Node, ExceptionalEdge>) {
                return node.operands.size() == 2
                           ? "either " + describe(node.operands[0]) + " or unwind " + describe(node.operands[1])
                           : "<malformed-exceptional-edge>";
            } else if constexpr (std::is_same_v<Node, UnsafeRegion>) {
                return node.operands.size() == 1 ? "unsafe; " + describe(node.operands.front()) : "<malformed-unsafe>";
            } else if constexpr (std::is_same_v<Node, EntryValue>) {
                return node.operands.size() == 1 ? "old(" + describe(node.operands.front()) + ")"
                                                 : "<malformed-entry-value>";
            } else if constexpr (std::is_same_v<Node, Minus>) {
                return node.operands.size() == 1 ? "-" + describe(node.operands[0]) : "<malformed-minus>";
            } else if constexpr (std::is_same_v<Node, Floating>) {
                return describe_floating(node, expr.type);
            } else if constexpr (std::is_same_v<Node, Conversion>) {
                // Spelled with its target type above, where the type is known.
                return node.operands.size() == 1 ? describe(node.operands[0]) : "<malformed-conversion>";
            } else if constexpr (std::is_same_v<Node, Aggregate>) {
                // Spelled as the braced list of member values it was assembled
                // from, which is what a diagnostic needs to show.
                std::string text = "{";
                for (std::size_t index = 0; index < node.operands.size(); ++index) {
                    text += (index != 0 ? ", " : "") + describe(node.operands[index]);
                }
                return text + "}";
            } else {
                static_assert(std::is_same_v<Node, Binary>, "every VIR alternative is described by name");
                if (node.operands.size() != 2) {
                    return "<malformed-binary>";
                }
                const std::string exact =
                    describe(node.operands[0]) + " " + describe(node.op) + " " + describe(node.operands[1]);
                if (node.op == BinaryOp::AddWrapping || node.op == BinaryOp::SubWrapping ||
                    node.op == BinaryOp::MulWrapping) {
                    return "wrapped(" + exact + ")";
                }
                if (node.op == BinaryOp::AddOverflows || node.op == BinaryOp::SubOverflows ||
                    node.op == BinaryOp::MulOverflows) {
                    return "overflows(" + exact + ")";
                }
                return "(" + exact + ")";
            }
        },
        expr.node);
}

std::string describe(Floating::Op op) {
    switch (op) {
        case Floating::Op::Literal:
            return "flit";
        case Floating::Op::Add:
            return "fadd";
        case Floating::Op::Sub:
            return "fsub";
        case Floating::Op::Mul:
            return "fmul";
        case Floating::Op::Div:
            return "fdiv";
        case Floating::Op::Neg:
            return "fneg";
        case Floating::Op::Equal:
            return "feq";
        case Floating::Op::NotEqual:
            return "fne";
        case Floating::Op::Less:
            return "flt";
        case Floating::Op::LessEqual:
            return "fle";
        case Floating::Op::Greater:
            return "fgt";
        case Floating::Op::GreaterEqual:
            return "fge";
        case Floating::Op::FromInteger:
            return "fof_int";
        case Floating::Op::Truncate:
            return "ftrunc";
        case Floating::Op::Convert:
            return "fconvert";
    }
    return "<malformed-float>";
}

const Function* Module::find(const SymbolId& symbol) const {
    for (const Function& function : functions) {
        if (function.symbol == symbol) {
            return &function;
        }
    }
    return nullptr;
}

const RefinementDeclaration* Module::find_refinement(std::string_view name) const {
    for (const RefinementDeclaration& refinement : refinements) {
        if (refinement.name == name) {
            return &refinement;
        }
    }
    return nullptr;
}

} // namespace cppl::vir
