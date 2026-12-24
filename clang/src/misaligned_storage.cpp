#include "misaligned_storage.hpp"

#include "call_objects.hpp"
#include "closures.hpp"
#include "constructors.hpp"
#include "decompositions.hpp"
#include "default_arguments.hpp"
#include "defaulted_members.hpp"
#include "ghost.hpp"
#include "nested_effects.hpp"
#include "places.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <bit>
#include <charconv>
#include <clang-c/CXString.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

// A packed class places its members without the gaps their types ask for, and
// an attribute may lower the alignment of an alias or of a variable. An access
// by name, `object.member` or `object.member[i]`, is compiled for the address
// it goes to. An access through a reference or a pointer, and what a member
// function does to its object, is compiled for the alignment of the type, and
// is undefined where the storage has less (SPEC.md DEFINEDBEHAVIOR-011). So a
// verified body forms none of the three to such storage. Where a member lies is
// what Clang's layout of the class says, so each platform's own rules of
// packing hold.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

bool is_reference(CXType type) {
    const CXTypeKind kind = clang_getCanonicalType(type).kind;
    return kind == CXType_LValueReference || kind == CXType_RValueReference;
}

bool is_record(CXType type) {
    return clang_getCanonicalType(type).kind == CXType_Record;
}

CXCursor definition_of(CXType record) {
    return clang_getCursorDefinition(clang_getTypeDeclaration(record));
}

// The members Clang places in an object of `record`, an anonymous one included.
std::vector<CXCursor> placed_members(CXType record) {
    std::vector<CXCursor> members;
    clang_Type_visitFields(
        clang_getCanonicalType(record),
        [](CXCursor field, CXClientData data) {
            static_cast<std::vector<CXCursor>*>(data)->push_back(field);
            return CXVisit_Continue;
        },
        &members);
    return members;
}

// Whether two types are one, whatever qualifies either.
bool same_type(CXType lhs, CXType rhs) {
    return clang_equalTypes(clang_getUnqualifiedType(clang_getCanonicalType(lhs)),
                            clang_getUnqualifiedType(clang_getCanonicalType(rhs))) != 0;
}

// The alignment an object of `type` has wherever nothing lowers it, by which an
// access to one through a reference is compiled.
long long alignment_of(CXType type) {
    return clang_Type_getAlignOf(clang_getCanonicalType(type));
}

// How storage is known to be aligned, in bytes, and the declaration it is named
// by. An alignment of 0 or less is not known: the type is not complete, or
// depends on a template's parameters.
struct Placed {
    long long alignment = 0;
    CXCursor named = clang_getNullCursor();
};

// How a part is aligned that begins `bits` bits into storage aligned to `whole`
// bytes: to the largest power of two that divides both. A part Clang places
// nowhere is known to be aligned to one byte.
long long part_alignment(long long whole, long long bits) {
    if (bits < 0) {
        return std::min<long long>(whole, 1);
    }
    const auto bytes = static_cast<std::uint64_t>(bits) / 8U;
    return bytes == 0 ? whole : std::min(whole, static_cast<long long>(std::uint64_t{1} << std::countr_zero(bytes)));
}

// How the subobject of class `base` is aligned in an object of class `derived`
// that is aligned to `whole` bytes. The object itself says where it holds a
// virtual base, whose place no layout of `derived` fixes.
long long base_alignment(CXType derived, CXType base, long long whole) {
    if (same_type(derived, base)) {
        return whole;
    }
    struct Search {
        CXType derived;
        CXType base;
        long long whole;
    } search{clang_getCanonicalType(derived), clang_getCanonicalType(base), whole};
    clang_visitCXXBaseClasses(
        search.derived,
        [](CXCursor specifier, CXClientData data) {
            auto& at = *static_cast<Search*>(data);
            const CXType direct = clang_getCanonicalType(clang_getCursorType(specifier));
            if (!same_type(direct, at.base) && !bridge::derives_from_class(direct, at.base)) {
                return CXVisit_Continue;
            }
            const long long held =
                clang_isVirtualBase(specifier) != 0
                    ? std::min(at.whole, alignment_of(direct))
                    : part_alignment(at.whole, clang_getOffsetOfBase(definition_of(at.derived), specifier));
            at.whole = base_alignment(direct, at.base, held);
            return CXVisit_Break;
        },
        &search);
    return search.whole;
}

// The member `member` of an object of class `record`, aligned to `whole` bytes.
// A member of an anonymous class is found in the class that holds it by its
// name. No reference binds a bit-field, but a temporary that holds its value.
Placed member_alignment(CXType record, CXCursor member, long long whole) {
    if (clang_Cursor_isBitField(member) != 0) {
        return {alignment_of(clang_getCursorType(member)), member};
    }
    const long long bits =
        clang_Type_getOffsetOf(clang_getCanonicalType(record), take(clang_getCursorSpelling(member)).c_str());
    return {part_alignment(whole, bits), member};
}

// The array `pointer` is the address of the first element of, by the conversion
// C++ makes of an array's name; null for any other pointer.
CXCursor decayed_array(CXCursor pointer) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        const std::vector<CXCursor> parts = children_of(pointer);
        const CXCursorKind kind = clang_getCursorKind(pointer);
        if ((kind != CXCursor_UnexposedExpr && kind != CXCursor_ParenExpr) || parts.size() != 1) {
            break;
        }
        pointer = parts.front();
        if (is_array(clang_getCursorType(pointer))) {
            return pointer;
        }
    }
    return clang_getNullCursor();
}

// Whether no function runs when an object of `type` is copied, assigned or
// destroyed nor, with `created`, when one is created: neither its class nor the
// class of a part of it has one for that. A specialization of a class template
// that is no plain data does not say.
bool runs_nothing(CXType type, bool created) {
    type = clang_getCanonicalType(type);
    while (is_array(type)) {
        type = clang_getCanonicalType(clang_getArrayElementType(type));
    }
    if (type.kind != CXType_Record || clang_isPODType(type) != 0) {
        return true;
    }
    const CXCursor definition = definition_of(type);
    if (clang_Cursor_isNull(definition) != 0 ||
        clang_Cursor_isNull(clang_getSpecializedCursorTemplate(definition)) == 0) {
        return false;
    }
    const auto runs = [&](CXCursor member) {
        const bool provided = clang_CXXMethod_isDeleted(member) == 0 && !first_defaulted(member);
        switch (clang_getCursorKind(member)) {
            case CXCursor_CXXBaseSpecifier:
                return clang_isVirtualBase(member) != 0 || !runs_nothing(clang_getCursorType(member), created);
            case CXCursor_Constructor:
                return provided && (created || clang_CXXConstructor_isCopyConstructor(member) != 0 ||
                                    clang_CXXConstructor_isMoveConstructor(member) != 0);
            case CXCursor_FunctionTemplate:
                return created && clang_getTemplateCursorKind(member) == CXCursor_Constructor;
            case CXCursor_CXXMethod:
                return clang_CXXMethod_isVirtual(member) != 0 ||
                       (provided && (clang_CXXMethod_isCopyAssignmentOperator(member) != 0 ||
                                     clang_CXXMethod_isMoveAssignmentOperator(member) != 0));
            case CXCursor_Destructor:
                return provided || clang_CXXMethod_isVirtual(member) != 0;
            default:
                return false;
        }
    };
    const auto held = [&](CXCursor field) {
        return !(created && has_default_member_initializer(field)) && runs_nothing(clang_getCursorType(field), created);
    };
    return std::ranges::none_of(children_of(definition), runs) && std::ranges::all_of(placed_members(type), held);
}

// Whether `call` copies or assigns an object whose bytes are all there is to
// copy. Clang copies them from where the one expression names them to where the
// other does, and calls nothing.
bool copies_data(CXCursor call) {
    const CXCursor callee = clang_getCursorReferenced(call);
    return (clang_CXXConstructor_isCopyConstructor(callee) != 0 ||
            clang_CXXConstructor_isMoveConstructor(callee) != 0 ||
            clang_CXXMethod_isCopyAssignmentOperator(callee) != 0 ||
            clang_CXXMethod_isMoveAssignmentOperator(callee) != 0) &&
           runs_nothing(clang_getCursorType(call), false);
}

// Whether the implicit node `outer` reads the value of what `inner` designates.
// Clang writes that reading as a node of the same type without a qualifier; a
// node that only adds one still designates the object.
bool reads_value(CXCursor outer, CXCursor inner) {
    const CXType type = clang_getCanonicalType(clang_getCursorType(outer));
    return !is_record(type) && !is_array(type) && clang_isConstQualifiedType(type) == 0 &&
           clang_isVolatileQualifiedType(type) == 0 && same_type(type, clang_getCursorType(inner));
}

// The alignment of a variable of a type aligned to `natural` bytes. The
// attribute `aligned` may lower it, which `alignas` may not. Clang's own
// spelling of the declaration holds the attribute, from a macro or not. One
// without an argument asks for the most the target has, and an argument that is
// no plain number is not followed.
long long declared_alignment(CXCursor variable, long long natural) {
    if (std::ranges::none_of(bridge::written_children_of(variable),
                             [](CXCursor child) { return clang_getCursorKind(child) == CXCursor_AlignedAttr; })) {
        return natural;
    }
    CXPrintingPolicy policy = clang_getCursorPrintingPolicy(variable);
    clang_PrintingPolicy_setProperty(policy, CXPrintingPolicy_SuppressInitializers, 1);
    const std::string written = take(clang_getCursorPrettyPrinted(variable, policy));
    clang_PrintingPolicy_dispose(policy);
    constexpr std::string_view attribute = "aligned(";
    long long alignment = natural;
    for (std::size_t at = written.find(attribute); at != std::string::npos; at = written.find(attribute, at + 1)) {
        const std::size_t begin = at + attribute.size();
        long long argument = 0;
        const char* const end = written.data() + written.size();
        const auto [rest, error] = std::from_chars(written.data() + begin, end, argument);
        const bool number = error == std::errc{} && rest != end && *rest == ')' && argument > 0;
        alignment = std::min(alignment, number ? argument : 1);
    }
    return alignment;
}

// What the declaration a name refers to says of the storage it names.
Placed named_alignment(CXCursor name, long long whole) {
    const CXCursor declaration = clang_getCursorReferenced(name);
    const CXCursorKind kind = clang_getCursorKind(declaration);
    // `&Class::member` names the member of whatever object it is used on.
    if (kind == CXCursor_FieldDecl) {
        const CXType record = clang_getCursorType(clang_getCursorSemanticParent(declaration));
        return member_alignment(record, declaration, alignment_of(record));
    }
    if (kind == CXCursor_VarDecl && !is_reference(clang_getCursorType(declaration))) {
        return {declared_alignment(declaration, whole), declaration};
    }
    // A structured binding names a member of the object the declaration holds or
    // refers to, or what a member that is a reference refers to.
    if (const std::optional<CXCursor> member = bound_member(declaration);
        member && !is_reference(clang_getCursorType(*member))) {
        const CXType record = clang_getCursorType(clang_getCursorSemanticParent(*member));
        return {member_alignment(record, *member, alignment_of(record)).alignment, declaration};
    }
    return {whole, declaration};
}

// How the storage `expression` designates is known to be aligned: as its type
// is, but for a part of an object that places it otherwise. `object` is the
// class of `*this` where the expression stands, if there is one.
Placed placed(CXCursor expression, CXType object, unsigned depth = 0) {
    const CXType type = clang_getCursorType(expression);
    const Placed whole{clang_Type_getAlignOf(type), clang_getCursorReferenced(expression)};
    const std::vector<CXCursor> parts = children_of(expression);
    if (depth > kMaxExpressionDepth) {
        return {std::min<long long>(whole.alignment, 1), whole.named};
    }
    const auto of = [&](CXCursor part) {
        return placed(part, object, depth + 1);
    };
    // The operand of a conversion, where the result still designates its object
    // or a base of that.
    const auto converted = [&](CXCursor operand) {
        const CXType from = clang_getCursorType(operand);
        if (is_record(type) && is_record(from)) {
            Placed held = of(operand);
            held.alignment = base_alignment(from, type, held.alignment);
            return held;
        }
        return same_type(type, from) && !reads_value(expression, operand) ? of(operand) : whole;
    };
    switch (clang_getCursorKind(expression)) {
        case CXCursor_ParenExpr:
            return parts.empty() ? whole : of(parts.back());
        case CXCursor_UnexposedExpr:
            return parts.size() == 1 ? converted(parts.front()) : whole;
        // A cast to a reference designates what its operand does, which stands
        // beneath it without a node that reads it.
        case CXCursor_CStyleCastExpr:
        case CXCursor_CXXStaticCastExpr:
        case CXCursor_CXXConstCastExpr:
        case CXCursor_CXXFunctionalCastExpr: {
            const std::optional<CXCursor> operand = bridge::cast_operand(expression);
            const std::vector<CXCursor> within = operand ? children_of(*operand) : std::vector<CXCursor>{};
            const bool value = operand && clang_getCursorKind(*operand) == CXCursor_UnexposedExpr &&
                               within.size() == 1 && reads_value(*operand, within.front());
            return operand && !value ? converted(*operand) : whole;
        }
        case CXCursor_MemberRefExpr: {
            const CXCursor member = clang_getCursorReferenced(expression);
            if (clang_getCursorKind(member) != CXCursor_FieldDecl || is_reference(clang_getCursorType(member))) {
                return whole;
            }
            if (!parts.empty()) {
                const CXType named = clang_getCanonicalType(clang_getCursorType(parts.front()));
                const CXCursor array = decayed_array(parts.front());
                if (named.kind != CXType_Pointer) {
                    return member_alignment(named, member, of(parts.front()).alignment);
                }
                const CXType record = clang_getPointeeType(named);
                return member_alignment(record, member,
                                        clang_Cursor_isNull(array) != 0 ? alignment_of(record) : of(array).alignment);
            }
            const CXType record = clang_getCursorType(clang_getCursorSemanticParent(member));
            const bool inherited = object.kind != CXType_Invalid && bridge::derives_from_class(object, record);
            return member_alignment(record, member,
                                    inherited ? base_alignment(object, record, alignment_of(object))
                                              : alignment_of(record));
        }
        case CXCursor_DeclRefExpr:
            return named_alignment(expression, whole.alignment);
        case CXCursor_ArraySubscriptExpr:
            for (const CXCursor part : parts) {
                if (const CXCursor array = decayed_array(part); clang_Cursor_isNull(array) == 0) {
                    const Placed held = of(array);
                    return {part_alignment(held.alignment, 8 * clang_Type_getSizeOf(type)), held.named};
                }
            }
            return whole;
        case CXCursor_UnaryOperator: {
            const enum CXUnaryOperatorKind kind = clang_getCursorUnaryOperatorKind(expression);
            if (kind == CXUnaryOperator_Deref && !parts.empty()) {
                const CXCursor array = decayed_array(parts.back());
                return clang_Cursor_isNull(array) != 0 ? whole : of(array);
            }
            const bool same =
                kind == CXUnaryOperator_PreInc || kind == CXUnaryOperator_PreDec || kind == CXUnaryOperator_Extension;
            return same && !parts.empty() ? of(parts.back()) : whole;
        }
        case CXCursor_BinaryOperator:
            if (parts.size() == 2 && clang_getCursorBinaryOperatorKind(expression) == CXBinaryOperator_Comma) {
                return of(parts.back());
            }
            return parts.size() == 2 && clang_getCursorBinaryOperatorKind(expression) == CXBinaryOperator_Assign
                       ? of(parts.front())
                       : whole;
        case CXCursor_CompoundAssignOperator:
            return parts.empty() ? whole : of(parts.front());
        case CXCursor_ConditionalOperator: {
            if (parts.size() != 3) {
                return whole;
            }
            const Placed taken = of(parts[1]);
            const Placed otherwise = of(parts[2]);
            return otherwise.alignment < taken.alignment ? otherwise : taken;
        }
        // `a = b` of a class designates `a`.
        case CXCursor_CallExpr:
            return copies_data(expression) &&
                           clang_getCursorKind(clang_getCursorReferenced(expression)) == CXCursor_CXXMethod
                       ? of(clang_Cursor_getArgument(expression, 0))
                       : whole;
        default:
            return whole;
    }
}

// The part of an object of `type`, aligned to `whole` bytes, that lies where its
// class does not allow, where a function of that class runs on it: one that
// creates, assigns or destroys it where it lies.
std::optional<Placed> misplaced_part(CXType type, long long whole) {
    type = clang_getCanonicalType(type);
    if (is_array(type)) {
        const CXType element = clang_getArrayElementType(type);
        return misplaced_part(element, part_alignment(whole, 8 * clang_Type_getSizeOf(element)));
    }
    if (runs_nothing(type, true)) {
        return std::nullopt;
    }
    struct Search {
        CXType type;
        long long whole;
        std::optional<Placed> found;
        void part(CXCursor declared, long long bits) {
            const CXType held = clang_getCanonicalType(clang_getCursorType(declared));
            const long long alignment = part_alignment(whole, bits);
            const CXType element = is_array(held) ? clang_getArrayElementType(held) : held;
            if (!runs_nothing(element, true) && alignment < alignment_of(element)) {
                found = Placed{alignment, declared};
            } else {
                found = misplaced_part(held, alignment);
            }
        }
    } search{type, whole, std::nullopt};
    clang_visitCXXBaseClasses(
        type,
        [](CXCursor specifier, CXClientData data) {
            auto& at = *static_cast<Search*>(data);
            if (clang_isVirtualBase(specifier) == 0) {
                at.part(specifier, clang_getOffsetOfBase(definition_of(at.type), specifier));
            }
            return at.found.has_value() ? CXVisit_Break : CXVisit_Continue;
        },
        &search);
    for (const CXCursor member : placed_members(type)) {
        if (!search.found.has_value()) {
            search.part(member, clang_Cursor_getOffsetOfField(member));
        }
    }
    return search.found;
}

std::string type_name(CXType type) {
    return "'" + take(clang_getTypeSpelling(clang_getUnqualifiedType(clang_getCanonicalType(type)))) + "'";
}

// "at an address aligned to 1 byte where 'T' is aligned to 4"
std::string less_aligned(const Placed& storage, CXType type, long long asked) {
    return "at an address aligned to " + std::to_string(storage.alignment) +
           (storage.alignment == 1 ? " byte" : " bytes") + " where " + type_name(type) + " is aligned to " +
           std::to_string(asked);
}

class Scan {
  public:
    explicit Scan(const std::string& prefix) : prefix_(prefix) {}

    std::optional<std::string> run(CXCursor body) {
        const CXCursor function =
            clang_isStatement(clang_getCursorKind(body)) != 0 ? clang_getCursorSemanticParent(body) : body;
        // A specification is evaluated by no run of the program.
        if (generated(function)) {
            return std::nullopt;
        }
        returns_reference_ = is_reference(clang_getCursorResultType(function));
        for (CXCursor scope = function; clang_isDeclaration(clang_getCursorKind(scope)) != 0;
             scope = clang_getCursorSemanticParent(scope)) {
            const CXCursor record = clang_getCursorSemanticParent(scope);
            if (is_record(clang_getCursorType(record)) && !closure_record(record)) {
                object_ = clang_getCursorType(record);
                break;
            }
        }
        const CXCursorKind kind = clang_getCursorKind(body);
        if (kind == CXCursor_Constructor || kind == CXCursor_Destructor) {
            creates(object_, body);
        }
        by_name(body);
        while (!open_.empty() && !refusal_.has_value()) {
            const Open next = open_.back();
            open_.pop_back();
            read(next);
        }
        return std::move(refusal_);
    }

  private:
    // An expression, statement or declaration still to be read. `asked` is the
    // alignment that a reference, a pointer or a member function takes the
    // storage it designates to have; 0 where the storage is read, written or
    // selected from by name.
    struct Open {
        CXCursor cursor;
        long long asked = 0;
        bool returns_reference = false;
    };

    // Whether the projector declared `declaration`, which states a clause.
    bool generated(CXCursor declaration) const {
        return !prefix_.empty() && take(clang_getCursorSpelling(declaration)).starts_with(prefix_);
    }

    void by_name(CXCursor part) {
        open_.push_back({part, 0, returns_reference_});
    }

    void handed(CXCursor part) {
        open_.push_back({part, alignment_of(clang_getCursorType(part)), returns_reference_});
    }

    // An alias may state a lower alignment for what a reference to it designates.
    void handed_as(CXCursor part, CXType reference) {
        const long long asked = clang_Type_getAlignOf(clang_getPointeeType(reference));
        open_.push_back({part, asked > 0 ? asked : alignment_of(clang_getCursorType(part)), returns_reference_});
    }

    // An operand of type `type`: a reference to it, or a value of its own.
    void bound(CXCursor part, CXType type) {
        if (is_reference(type)) {
            handed_as(part, type);
        } else {
            by_name(part);
        }
    }

    // What a subscript, `*` or `->` selects from: the elements of an array it
    // names, or what a pointer that it reads points to.
    void selected(CXCursor pointer) {
        const CXCursor array = decayed_array(pointer);
        by_name(clang_Cursor_isNull(array) != 0 ? pointer : array);
    }

    void refuse(CXCursor at, const std::string& before, const std::string& after) {
        refusal_ = before + " at line " + std::to_string(bridge::presumed_location(clang_getCursorLocation(at)).line) +
                   after + " (SPEC.md DEFINEDBEHAVIOR-011)";
    }

    void creates(CXType type, CXCursor at) {
        const std::optional<Placed> part = misplaced_part(type, alignment_of(type));
        if (!part.has_value()) {
            return;
        }
        CXType held = clang_getCanonicalType(clang_getCursorType(part->named));
        held = is_array(held) ? clang_getArrayElementType(held) : held;
        refuse(at, "it creates or destroys an object of " + type_name(type),
               ", which holds '" + take(clang_getCursorSpelling(part->named)) + "' " +
                   less_aligned(*part, held, alignment_of(held)) + ": what the functions of " + type_name(held) +
                   " do to it there is undefined");
    }

    // Whether the storage `open` designates is aligned as what takes it assumes.
    // A reference binds what stands beneath the nodes Clang leaves implicit
    // around a full-expression.
    void judge(const Open& open) {
        CXCursor object = open.cursor;
        for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
            const std::vector<CXCursor> parts = children_of(object);
            const CXCursorKind kind = clang_getCursorKind(object);
            if ((kind != CXCursor_UnexposedExpr && kind != CXCursor_ParenExpr) || parts.size() != 1 ||
                !same_type(clang_getCursorType(object), clang_getCursorType(parts.front()))) {
                break;
            }
            object = parts.front();
        }
        const Placed storage = placed(object, object_);
        if (storage.alignment <= 0 || storage.alignment >= open.asked) {
            return;
        }
        refuse(open.cursor, "it hands on '" + take(clang_getCursorSpelling(storage.named)) + "'",
               ", which lies " + less_aligned(storage, clang_getCursorType(object), open.asked) +
                   ": what a reference, a pointer or a member function does there is undefined; read and write it by "
                   "its name, or copy it");
    }

    void read(const Open& open) {
        const CXCursor cursor = open.cursor;
        const CXCursorKind kind = clang_getCursorKind(cursor);
        // Code an unsafe block holds is not verified code (SPEC.md 26), and the
        // operand of `sizeof`, `noexcept` or `typeid` is not run.
        if (kind == CXCursor_UnaryExpr || kind == CXCursor_CXXTypeidExpr || clang_isReference(kind) != 0 ||
            unsafe_marker_of(cursor, prefix_).has_value()) {
            return;
        }
        if (open.asked > 0) {
            judge(open);
        }
        returns_reference_ = open.returns_reference;
        const std::vector<CXCursor> parts = children_of(cursor);
        switch (kind) {
            case CXCursor_VarDecl:
            case CXCursor_UnexposedDecl:
                if (const CXCursor initializer = clang_Cursor_getVarDeclInitializer(cursor);
                    clang_Cursor_isNull(initializer) == 0 && !generated(cursor)) {
                    bound(initializer, clang_getCursorType(cursor));
                }
                return;
            // A ghost declaration follows its mark, and is erased with it.
            case CXCursor_CompoundStmt:
                for (std::size_t at = 0; at < parts.size(); ++at) {
                    if (ghost_marker_of(parts[at], prefix_)) {
                        ++at;
                    } else {
                        by_name(parts[at]);
                    }
                }
                return;
            case CXCursor_CallExpr:
                read_call(cursor, parts);
                return;
            case CXCursor_InitListExpr:
            case CXCursor_CXXParenListInitExpr:
                read_list(cursor, parts);
                return;
            case CXCursor_LambdaExpr:
                read_lambda(cursor, parts);
                return;
            case CXCursor_Constructor:
                read_initializers(parts);
                return;
            case CXCursor_MemberRefExpr: {
                if (parts.empty()) {
                    return;
                }
                // A member function is called on the object; anything else is a
                // part of it, or needs none.
                const CXCursor member = clang_getCursorReferenced(cursor);
                const CXCursorKind named = clang_getCursorKind(member);
                const bool function = (named == CXCursor_CXXMethod && clang_CXXMethod_isStatic(member) == 0) ||
                                      named == CXCursor_ConversionFunction || named == CXCursor_Destructor ||
                                      named == CXCursor_FunctionTemplate;
                const CXCursor array = decayed_array(parts.front());
                if (!function) {
                    selected(parts.front());
                } else if (clang_Cursor_isNull(array) == 0) {
                    handed(array);
                } else if (clang_getCanonicalType(clang_getCursorType(parts.front())).kind == CXType_Pointer) {
                    by_name(parts.front());
                } else {
                    handed(parts.front());
                }
                return;
            }
            case CXCursor_ArraySubscriptExpr:
                std::ranges::for_each(parts, [&](CXCursor part) { selected(part); });
                return;
            case CXCursor_UnaryOperator:
                for (const CXCursor part : parts) {
                    switch (clang_getCursorUnaryOperatorKind(cursor)) {
                        case CXUnaryOperator_AddrOf:
                            handed(part);
                            break;
                        case CXUnaryOperator_Deref:
                            selected(part);
                            break;
                        default:
                            by_name(part);
                    }
                }
                return;
            case CXCursor_UnexposedExpr: {
                // One operand is what the node converts: an array to a pointer
                // hands on its elements. An array is copied element by element,
                // and the array and the copy of one stand beneath the node.
                const bool array = is_array(clang_getCursorType(cursor));
                const bool converts = parts.size() == 1 && !is_array(clang_getCursorType(parts.front()));
                if (array || converts) {
                    break;
                }
                std::ranges::for_each(parts, [&](CXCursor part) { handed(part); });
                return;
            }
            case CXCursor_ReturnStmt:
                for (const CXCursor part : parts) {
                    if (open.returns_reference) {
                        handed(part);
                    } else {
                        by_name(part);
                    }
                }
                return;
            // The body stands last, and the range before it.
            case CXCursor_CXXForRangeStmt:
                for (std::size_t at = 0; at < parts.size(); ++at) {
                    if (clang_isExpression(clang_getCursorKind(parts[at])) != 0 && at + 1 != parts.size()) {
                        handed(parts[at]);
                    } else {
                        by_name(parts[at]);
                    }
                }
                return;
            case CXCursor_ParenExpr:
            case CXCursor_BinaryOperator:
            case CXCursor_CompoundAssignOperator:
            case CXCursor_ConditionalOperator:
            case CXCursor_CStyleCastExpr:
            case CXCursor_CXXStaticCastExpr:
            case CXCursor_CXXConstCastExpr:
            case CXCursor_CXXFunctionalCastExpr:
            case CXCursor_CXXThrowExpr:
            case CXCursor_DeclStmt:
            case CXCursor_Destructor:
                break;
            default:
                // What an expression this does not know does to its operands is
                // not known either.
                if (clang_isExpression(kind) != 0) {
                    std::ranges::for_each(parts, [&](CXCursor part) { handed(part); });
                    return;
                }
                if (clang_isStatement(kind) == 0) {
                    return;
                }
        }
        std::ranges::for_each(parts, [&](CXCursor part) { by_name(part); });
    }

    void read_call(CXCursor call, const std::vector<CXCursor>& parts) {
        const CXCursor callee = clang_getCursorReferenced(call);
        const bool constructs = clang_getCursorKind(callee) == CXCursor_Constructor;
        if (copies_data(call)) {
            std::ranges::for_each(parts, [&](CXCursor part) { by_name(part); });
            return;
        }
        if (constructs) {
            creates(clang_getCursorType(call), call);
        }
        CXType function = clang_getCanonicalType(clang_getCursorType(callee));
        if (clang_getNumArgTypes(function) < 0 && !parts.empty()) {
            function = clang_getCanonicalType(clang_getCursorType(parts.front()));
            function = function.kind == CXType_Pointer ? clang_getPointeeType(function) : function;
        } else {
            function = clang_getCursorType(callee);
        }
        const int object = operator_form(call, callee) || static_operator_form(call, callee) ? 1 : 0;
        const int count = clang_Cursor_getNumArguments(call);
        for (int at = 0; at < count; ++at) {
            const int parameter = at - object;
            CXCursor argument = clang_Cursor_getArgument(call, static_cast<unsigned>(at));
            // An argument the call leaves out stands at its parameter.
            if (parameter >= 0 && is_default_argument(argument)) {
                argument = default_argument_of(callee, static_cast<unsigned>(parameter)).value_or(argument);
            }
            if (parameter < 0 || clang_getNumArgTypes(function) < 0) {
                handed(argument);
            } else if (parameter < clang_getNumArgTypes(function)) {
                bound(argument, clang_getArgType(function, static_cast<unsigned>(parameter)));
            } else {
                by_name(argument);
            }
        }
        for (const CXCursor part : parts) {
            bool passed = false;
            for (int at = 0; at < count && !passed; ++at) {
                passed = same_node(part, clang_Cursor_getArgument(call, static_cast<unsigned>(at)));
            }
            if (!passed) {
                by_name(part);
            }
        }
    }

    // An element of a braced list initializes a part of the object: by its
    // value, which a class that copies by a function hands on by reference, or a
    // member that is a reference itself.
    void read_list(CXCursor list, const std::vector<CXCursor>& parts) {
        const CXType type = clang_getCanonicalType(clang_getCursorType(list));
        creates(type, list);
        const bool refers = std::ranges::any_of(
            placed_members(type), [](CXCursor member) { return is_reference(clang_getCursorType(member)); });
        for (CXCursor part : parts) {
            // `.member = value` stands as a node of no type, with the value last.
            if (clang_getCursorType(part).kind == CXType_Void) {
                const std::vector<CXCursor> designated = children_of(part);
                part = designated.empty() ? part : designated.back();
            }
            if (refers || !runs_nothing(clang_getCursorType(part), false)) {
                handed(part);
            } else {
                by_name(part);
            }
        }
    }

    // libclang shows an init-capture by the variable it declares, and the pieces
    // of its initializer beside it.
    void read_lambda(CXCursor lambda, const std::vector<CXCursor>& parts) {
        for (const CXCursor part : parts) {
            const CXCursorKind kind = clang_getCursorKind(part);
            if (const CXCursor initializer = capture_initializer(part, lambda); clang_Cursor_isNull(initializer) == 0) {
                bound(initializer, clang_getCursorType(clang_getCursorReferenced(part)));
            } else if (clang_isStatement(kind) != 0) {
                bool refers = false;
                for (const CXCursor method : bridge::record_methods(clang_getCursorType(lambda))) {
                    refers = refers || (take(clang_getCursorSpelling(method)) == "operator()" &&
                                        is_reference(clang_getCursorResultType(method)));
                }
                open_.push_back({part, 0, refers});
            }
        }
    }

    // A constructor's own parts: what each member is initialized by stands after
    // the member, and the body last.
    void read_initializers(const std::vector<CXCursor>& parts) {
        CXType member = clang_getCursorType(clang_getNullCursor());
        for (const CXCursor part : parts) {
            const CXCursorKind kind = clang_getCursorKind(part);
            if (clang_isReference(kind) != 0) {
                member = kind == CXCursor_MemberRef ? clang_getCursorType(clang_getCursorReferenced(part))
                                                    : clang_getCursorType(clang_getNullCursor());
            } else if (clang_isExpression(kind) != 0) {
                bound(part, member);
            } else if (clang_isStatement(kind) != 0) {
                by_name(part);
            }
        }
    }

    const std::string& prefix_;
    CXType object_ = clang_getCursorType(clang_getNullCursor());
    bool returns_reference_ = false;
    std::vector<Open> open_;
    std::optional<std::string> refusal_;
};

} // namespace

std::optional<std::string> misaligned_storage(CXCursor body, const std::string& prefix) {
    return Scan(prefix).run(body);
}

} // namespace cppl::clangbridge::detail
