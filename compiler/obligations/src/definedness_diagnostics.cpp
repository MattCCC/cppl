#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"
#include "definedness.hpp"
#include "definedness_limits.hpp"

#include <string>
#include <variant>
#include <vector>

namespace cppl::obligations::detail {

namespace {

// SPEC: ARITH-006, ARITH-007, ARITH-008. The range is that of
// the promoted operation, or the destination of a conversion.
// The spelling alone does not determine it, especially for fields.
std::string range_of(const vir::Type& type) {
    if (!type.is_integer() || type.is_domain() || type.integer_type().width > 64)
        return "its values";
    const auto& integer = type.integer_type();
    return kernel::describe(least(integer)) + " to " + kernel::describe(greatest(integer));
}

std::string operation_name(const vir::Expr& expression) {
    if (const auto* binary = std::get_if<vir::Binary>(&expression.node)) {
        switch (binary->op) {
            case vir::BinaryOp::Add:
                return "addition";
            case vir::BinaryOp::Sub:
                return "subtraction";
            case vir::BinaryOp::Mul:
                return "multiplication";
            default:
                break;
        }
    }
    return "negation";
}

} // namespace

std::vector<std::string> explain(const DefinednessSite& site) {
    const vir::Expr& operation = *site.operation;
    const std::string type = vir::spelled(operation.type);
    switch (site.kind) {
        case Definedness::FloatDivisor:
        case Definedness::FloatRange:
        case Definedness::FloatTruncation:
            return explain_floating(site);
        case Definedness::SignedOverflow:
            return {"signed overflow: '" + written(operation) + "' on the signed type '" + type +
                        "' is not shown to stay within '" + type + "'",
                    "C++ leaves a signed " + operation_name(operation) +
                        " undefined unless its exact result is a value of its type, so every evaluation owes that "
                        "it is (SPEC.md ARITH-006, DEFINEDBEHAVIOR-001)",
                    "the exact result must be in the range " + range_of(operation.type)};
        case Definedness::ZeroDivisor: {
            const auto* binary = std::get_if<vir::Binary>(&operation.node);
            const std::string divisor =
                binary != nullptr && binary->operands.size() == 2 ? written(binary->operands[1]) : "the divisor";
            return {"division by zero: the divisor '" + divisor + "' of '" + written(operation) + "' ('" + type +
                        "') is not shown to be nonzero",
                    "C++ leaves '/' and '%' by zero undefined, so every evaluation owes a nonzero divisor (SPEC.md "
                    "ARITH-007, DEFINEDBEHAVIOR-002)"};
        }
        case Definedness::QuotientOverflow:
            return {"signed division overflow: '" + written(operation) + "' on the signed type '" + type +
                        "' is not shown to avoid the least value of '" + type + "' divided by -1",
                    "that quotient is not a value of the type, and C++ leaves both '/' and '%' of the pair "
                    "undefined (SPEC.md ARITH-007, DEFINEDBEHAVIOR-003)",
                    "the quotient must be in the range " + range_of(operation.type)};
        case Definedness::Natural: {
            const auto* conversion = std::get_if<vir::Conversion>(&operation.node);
            if (conversion != nullptr && conversion->operands.size() == 1) {
                return {"negative natural number: '" + written(conversion->operands[0]) +
                            "' is not shown to be nonnegative, so @N(" + written(conversion->operands[0]) +
                            ") is not a natural number",
                        "@N(x) is the value of x as a natural number, which requires proof that it is nonnegative "
                        "(SPEC.md 19.1)"};
            }
            return {"negative natural number: '" + written(operation) + "' on @N is not shown to be nonnegative",
                    "@N subtraction requires proof that the result remains a natural number (SPEC.md 19.1)"};
        }
        case Definedness::Conversion: {
            const auto* conversion = std::get_if<vir::Conversion>(&operation.node);
            const vir::Expr* operand =
                conversion != nullptr && conversion->operands.size() == 1 ? &conversion->operands[0] : nullptr;
            return {"unrepresentable conversion: '" + (operand != nullptr ? written(*operand) : written(operation)) +
                        "' of type '" + (operand != nullptr ? vir::spelled(operand->type) : type) +
                        "' is not shown to be a value of '" + type + "', to which it is " +
                        (conversion != nullptr && conversion->written ? "cast" : "implicitly converted"),
                    "a value converted to a signed type that cannot hold it is implementation-defined before "
                    "C++20 and reduced since; verification requires it to fit in every mode (SPEC.md ARITH-008)",
                    "the destination requires a value in the range " + range_of(operation.type)};
        }
        case Definedness::BitField: {
            const auto* conversion = std::get_if<vir::Conversion>(&operation.node);
            const vir::Expr* operand =
                conversion != nullptr && conversion->operands.size() == 1 ? &conversion->operands[0] : nullptr;
            const std::string bits =
                operation.type.is_integer()
                    ? std::string(operation.type.integer_type().is_signed ? "signed " : "unsigned ") +
                          std::to_string(operation.type.integer_type().width) + "-bit"
                    : type;
            return {"unrepresentable bit-field store: '" +
                        (operand != nullptr ? written(*operand) : written(operation)) + "' of type '" +
                        (operand != nullptr ? vir::spelled(operand->type) : type) +
                        "' is not shown to be a value of the " + bits + " bit-field it is stored into",
                    "a bit-field given a value it cannot represent holds an implementation-defined value "
                    "(C++20 [expr.ass], [dcl.init]), signed or not; verification requires the value to fit in "
                    "every mode (SPEC.md ARITH-008, DECLCOVER-011)",
                    "the bit-field requires a value in the range " + range_of(operation.type)};
        }
        case Definedness::Enumeration: {
            const auto* conversion = std::get_if<vir::Conversion>(&operation.node);
            const vir::Expr* operand =
                conversion != nullptr && conversion->operands.size() == 1 ? &conversion->operands[0] : nullptr;
            const std::string values = range_of(operation.type);
            return {"unrepresentable enumeration value: '" +
                        (operand != nullptr ? written(*operand) : written(operation)) + "' of type '" +
                        (operand != nullptr ? vir::spelled(operand->type) : type) +
                        "' is not shown to be a value of '" + type + "', whose values are " + values,
                    "an unscoped enumeration without a fixed underlying type holds the values of the narrowest "
                    "integer type that holds its enumerators, and C++ leaves a cast of any other value to it "
                    "undefined ([dcl.enum], [expr.static.cast]; SPEC.md ARITH-008, DECLCOVER-007)"};
        }
        case Definedness::ShiftCount: {
            const auto* binary = std::get_if<vir::Binary>(&operation.node);
            const bool counted = binary != nullptr && binary->operands.size() == 2;
            const std::string count = counted ? written(binary->operands[1]) : "the count";
            const std::string width =
                operation.type.is_integer() ? std::to_string(operation.type.integer_type().width) : "its width";
            return {"invalid shift count: the count '" + count + "' of '" + written(operation) +
                        "' is not shown to be at least 0 and less than " + width + ", the width of '" + type + "'",
                    "C++ leaves a shift by a negative count, or by the width of the promoted left operand or more, "
                    "undefined, so every evaluation owes a count in range (SPEC.md ARITH-005, DEFINEDBEHAVIOR-004)"};
        }
        case Definedness::NegativeShift: {
            const auto* binary = std::get_if<vir::Binary>(&operation.node);
            const std::string shifted =
                binary != nullptr && !binary->operands.empty() ? written(binary->operands[0]) : "the operand";
            return {"negative shift operand: '" + shifted + "' of '" + written(operation) + "' on the signed type '" +
                        type + "' is not shown to be nonnegative",
                    "before C++20 a left shift of a negative value is undefined and a right shift of one "
                    "implementation-defined; verification requires a nonnegative operand in those modes, and "
                    "C++20 defines both (SPEC.md ARITH-005, DEFINEDBEHAVIOR-005)"};
        }
        case Definedness::ShiftOverflow:
            return {"signed left shift overflow: '" + written(operation) + "' on the signed type '" + type +
                        "' is not shown to stay within '" + type + "'",
                    "before C++20 a signed left shift whose result the type cannot hold is undefined or reduced "
                    "by an implementation-defined conversion; verification requires it to fit in those modes, and "
                    "C++20 defines it as the reduced value (SPEC.md ARITH-005, DEFINEDBEHAVIOR-005)",
                    "the shifted value must be in the range " + range_of(operation.type)};
        case Definedness::ElementIndex:
            return {"array index is not shown to be within the extent",
                    "a subscript requires 0 <= index < extent wherever it is evaluated (SPEC.md STORAGE-005)"};
        case Definedness::FormalMembership:
            return {"formal equality operands are not shown to inhabit their declared verification type",
                    "both operands of Eq<R> must satisfy the membership of R (SPEC.md REFINE-003)"};
        case Definedness::CollectionAccess:
            return {"mathematical collection access is not shown to be defined",
                    "at(s,i) requires 0 <= i < size(s); at(m,k) requires contains(m,k); keys and returned values "
                    "must satisfy their declared verification types (SPEC.md CXXTYPE-006, REFINE-003)"};
        case Definedness::PayloadState: {
            const auto* call = std::get_if<vir::Call>(&operation.node);
            const std::string value =
                call != nullptr && call->arguments.size() == 1 ? written(call->arguments.front()) : "the value";
            return {"payload read in a specification: '" + written(operation) + "' reads a payload of '" + value +
                        "', which is not shown to hold it where the specification reads it",
                    "reading a payload requires the value to hold it, so a specification that reads one owes that "
                    "state where it would evaluate the read; state it with has_value(), index() or a case split "
                    "around the read (SPEC.md STDMODEL-003 to STDMODEL-005, TRUST.md TCB-LIB-012)"};
        }
        case Definedness::Precondition: {
            const auto* call = std::get_if<vir::Call>(&operation.node);
            const std::string name = site.applied != nullptr ? site.applied->name : "the function";
            return {"precondition of '" + name + "' at '" + written(operation) +
                        "': " + (site.applied != nullptr ? "'" + site.applied->statement + "'" : "it") +
                        " is not shown to hold of " +
                        (call != nullptr && call->arguments.size() == 1 ? "its argument" : "its arguments"),
                    site.applied != nullptr && site.applied->characterized
                        ? "a verified pure function's contract characterizes its value only where its "
                          "preconditions hold, so a contract clause that applies it owes them at its arguments, "
                          "and nothing supposes them there (SPEC.md SPECEXPR-006, PURE-008)"
                        : "a verified pure function's definition is unfolded only where its preconditions hold, so "
                          "a specification that applies it owes them at its arguments, and nothing supposes them "
                          "there (SPEC.md PURE-008, SPECEXPR-003)"};
        }
        case Definedness::Initialization: {
            const auto* checked = std::get_if<vir::InitializedRead>(&operation.node);
            if (checked && checked->operands.size() == 2) {
                const auto* value = std::get_if<vir::Projection>(&checked->operands[1].node);
                if (value && value->index == 1 && value->operands.size() == 1 &&
                    value->operands.front().type.representation.kind == source::RepresentationKind::UniquePtr)
                    return {"the unique_ptr is not shown to own an object on this path",
                            "readable(p) supplies initialized storage when present. Test the owner before "
                            "dereferencing it (SPEC.md STDOBL-024)"};
            }
            const vir::PlaceRef* read = checked != nullptr && checked->operands.size() == 2
                                            ? std::get_if<vir::PlaceRef>(&checked->operands[1].node)
                                            : nullptr;
            const std::string local = read != nullptr ? vir::describe(read->place) : "this local";
            if (checked != nullptr && checked->site == vir::InitializedRead::Site::Member) {
                return {"read of a member before it is initialized: '" + local +
                            "' is not shown to have been assigned on every path that reaches this read",
                        "a constructor's object holds no value until its construction gives it one: each member "
                        "in declaration order from its mem-initializer or its default member initializer, then "
                        "the body's writes; reading a member before then is undefined (SPEC.md CONTRACT-011, "
                        "DEFINEDBEHAVIOR-010)"};
            }
            if (checked != nullptr && checked->site == vir::InitializedRead::Site::Constructed) {
                return {"read of a member its constructor left uninitialized: '" + local +
                            "' is not shown to have been assigned on every path that reaches this read",
                        "a constructor tells its callers which members it initializes; any other holds an "
                        "indeterminate value until it is assigned, and C++ leaves reading one undefined (SPEC.md "
                        "CONTRACT-011, DEFINEDBEHAVIOR-010)"};
            }
            if (checked != nullptr && checked->site == vir::InitializedRead::Site::Return) {
                return {"member '" + local +
                            "', which this constructor initializes, is not shown to have been assigned on every path "
                            "by which it returns",
                        "a constructor tells its callers which members it initializes: those a mem-initializer or "
                        "a default member initializer gives a value, and those its body writes; each is owed "
                        "assigned wherever it returns normally, and a refined member is owed its predicate there "
                        "(SPEC.md CONTRACT-011, REFINEOBL-007, DEFINEDBEHAVIOR-010)"};
            }
            if (checked != nullptr && checked->site == vir::InitializedRead::Site::Parameter) {
                return {"read of parameter '" + local + "' before this function assigns it",
                        "a function that assigns a reference parameter for its caller on every path by which it "
                        "returns may be handed a local holding no value yet, so it may not read the parameter "
                        "before it assigns it (SPEC.md VERIFIED-041, DEFINEDBEHAVIOR-010)"};
            }
            if (checked != nullptr && checked->site == vir::InitializedRead::Site::Assigned) {
                return {"parameter '" + local +
                            "', which this function assigns for its caller, is not shown to have been assigned on "
                            "every path by which it returns",
                        "a caller may hand such a parameter a local declared without an initializer and read the "
                        "local after the call, so every normal return owes it assigned (SPEC.md VERIFIED-041, "
                        "DEFINEDBEHAVIOR-010)"};
            }
            if (checked != nullptr && checked->site == vir::InitializedRead::Site::Handed) {
                return {"local '" + local +
                            "', declared without an initializer, is handed by reference to a call that is not shown "
                            "to assign it before reading it, and is not shown to have been assigned before the call",
                        "binding a reference gives the local no value (SPEC.md VERIFIED-033); it may be handed "
                        "unassigned only to a verified function of this unit whose definition assigns that "
                        "parameter, before any other use of it, on every path by which it returns, which its own "
                        "verification checks (SPEC.md VERIFIED-041, DEFINEDBEHAVIOR-010, STORAGE-004)"};
            }
            if (checked != nullptr && checked->site == vir::InitializedRead::Site::Destroyed) {
                return {"the destructor run where its object's lifetime ends reads member '" + local +
                            "', which is not shown to have been assigned on every path that reaches that end",
                        "a destructor runs on its object where the object's lifetime ends and is handed each of its "
                        "members, as any member function is; a member holding an indeterminate value there is read "
                        "undefined (SPEC.md CLASS-005, DEFINEDBEHAVIOR-010)"};
            }
            return {"read of an uninitialized local: '" + local +
                        "', declared without an initializer, is not shown to have been assigned on every path "
                        "that reaches this read",
                    "a local declared without an initializer holds an indeterminate value until it is assigned, "
                    "and C++ leaves reading one undefined, so every evaluation of a read owes that the local was "
                    "assigned before it (SPEC.md DEFINEDBEHAVIOR-010, STORAGE-004)"};
        }
    }
    return {"an operation is not shown to have defined behavior"};
}

} // namespace cppl::obligations::detail
