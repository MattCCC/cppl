#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// Objects of class type (SPEC.md 32.10, MEM-066).
//
// A trivial class is laid out once: its leaves are its scalar subobjects in
// declaration order, each member a leaf interval, an array member its
// elements and a member of class type its own leaves. An object of one is an
// automatic object of the program whose leaves the lowering follows as runs,
// as it follows an array's elements (MEM-057), so each member is initialized
// and versioned on its own. A member access forms a pointer to the member by
// `Member`, and the read or write through it is the checker's to admit;
// whole-object copy and assignment are the trivial special members' memberwise
// reads and writes. Every other use of a class object is refused by name.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

constexpr std::string_view kCorrespondence = "MEM-047";
constexpr std::string_view kObjects = "MEM-066";

// Deeper nesting of classes, or more leaves, than this is refused.
constexpr unsigned kMaxClassDepth = 8;
constexpr std::uint32_t kMaxClassLeaves = 4096;

std::vector<CXCursor> operands_of(CXCursor expression) {
    std::vector<CXCursor> found;
    for (const CXCursor child : children_of(expression)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            found.push_back(child);
        }
    }
    return found;
}

CXCursor without_parentheses(CXCursor expression) {
    CXCursor inner = expression;
    while (clang_getCursorKind(inner) == CXCursor_ParenExpr && operands_of(inner).size() == 1) {
        inner = operands_of(inner).front();
    }
    return inner;
}

ResourceRefusal refuse(CXCursor at, std::string message) {
    return resource_refusal(at, std::string(kObjects), std::move(message));
}

std::string spelling_of(CXType type) {
    return take(clang_getTypeSpelling(type));
}

// The spellings of the tokens of `cursor`'s extent.
std::vector<std::string> tokens_of(CXCursor cursor) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(cursor);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(cursor), &tokens, &count);
    std::vector<std::string> spelled;
    spelled.reserve(count);
    for (unsigned index = 0; index < count; ++index) {
        spelled.push_back(take(clang_getTokenSpelling(unit, tokens[index])));
    }
    if (tokens != nullptr) {
        clang_disposeTokens(unit, tokens, count);
    }
    return spelled;
}

bool record(CXType type) {
    return clang_getCanonicalType(type).kind == CXType_Record;
}

// The literal leaf an element term spells, or none for the first.
std::uint32_t leaf_of(const std::optional<kernel::Term>& element) {
    if (!element.has_value()) {
        return 0;
    }
    const auto value = resource::integer_value(*element);
    return value.has_value() && *value >= 0 ? static_cast<std::uint32_t>(*value) : 0;
}

std::optional<kernel::Term> element_at(std::uint32_t leaf) {
    if (leaf == 0) {
        return std::nullopt;
    }
    return resource::integer(leaf);
}

// What a record's own declarations make of it: why it is neither a trivial
// class (MEM-066) nor one whose constructors and destructor MEM-067 lowers,
// or whether it declares a user-provided constructor or destructor, and that
// destructor's definition. A deleted or defaulted declaration provides none.
struct Declared {
    std::optional<std::string> refused;
    bool special = false;
    CXCursor destructor = clang_getNullCursor();
};

Declared declared_members(CXCursor declaration) {
    Declared found;
    const auto refuse_with = [&](std::string why) {
        found.refused = std::move(why);
        return found;
    };
    for (const CXCursor child : children_of(declaration)) {
        const bool provided = clang_CXXMethod_isDeleted(child) == 0 && clang_CXXMethod_isDefaulted(child) == 0;
        switch (clang_getCursorKind(child)) {
            case CXCursor_CXXBaseSpecifier:
                return refuse_with("a base class");
            case CXCursor_Constructor:
                found.special = found.special || provided;
                break;
            case CXCursor_Destructor: {
                if (clang_CXXMethod_isVirtual(child) != 0) {
                    return refuse_with("a virtual destructor");
                }
                if (clang_CXXMethod_isDeleted(child) != 0) {
                    return refuse_with("a deleted destructor");
                }
                if (!provided) {
                    break;
                }
                // A destructor is noexcept unless declared otherwise
                // ([except.spec]); one that may throw is not modeled.
                const auto thrown = clang_getCursorExceptionSpecificationType(child);
                if (thrown != CXCursor_ExceptionSpecificationKind_BasicNoexcept &&
                    thrown != CXCursor_ExceptionSpecificationKind_DynamicNone) {
                    return refuse_with("a destructor that may exit by an exception");
                }
                found.special = true;
                found.destructor = clang_getCursorDefinition(child);
                if (clang_Cursor_isNull(found.destructor) != 0) {
                    return refuse_with("a destructor this unit does not define");
                }
                break;
            }
            case CXCursor_CXXMethod:
                if (clang_CXXMethod_isVirtual(child) != 0) {
                    return refuse_with("a virtual function");
                }
                if ((clang_CXXMethod_isCopyAssignmentOperator(child) != 0 ||
                     clang_CXXMethod_isMoveAssignmentOperator(child) != 0) &&
                    provided) {
                    return refuse_with("an assignment operator it declares");
                }
                break;
            case CXCursor_FunctionTemplate:
                if (take(clang_getCursorSpelling(child)) == take(clang_getCursorSpelling(declaration))) {
                    return refuse_with("a constructor template");
                }
                break;
            default:
                break;
        }
    }
    return found;
}

// Whether a member has a default member initializer: found by its spelling,
// `=` or a brace after the member's name, since the array bound of a member
// is an expression of the declaration too.
bool initialized(CXCursor field) {
    for (const std::string& token : tokens_of(field)) {
        if (token == "=" || token == "{") {
            return true;
        }
    }
    return false;
}

// What the first member of a trivial class's record that has a default
// member initializer or is not public has, worded; none otherwise. These
// make a record other than trivial or standard-layout too, so they are named
// before its special members are (MEM-066).
std::optional<std::string> unmodeled_member(CXCursor declaration) {
    for (const CXCursor child : children_of(declaration)) {
        if (clang_getCursorKind(child) != CXCursor_FieldDecl) {
            continue;
        }
        const std::string member = take(clang_getCursorSpelling(child));
        if (initialized(child)) {
            return "a default member initializer of '" + member + "'";
        }
        if (clang_getCXXAccessSpecifier(child) != CX_CXXPublic) {
            return "the member '" + member + "' that is not public";
        }
    }
    return std::nullopt;
}

} // namespace

bool resource_names_class(CXType type) {
    const CXType canonical = clang_getCanonicalType(type);
    if (canonical.kind == CXType_LValueReference || canonical.kind == CXType_RValueReference ||
        canonical.kind == CXType_Pointer) {
        return record(clang_getPointeeType(canonical));
    }
    return canonical.kind == CXType_Record;
}

// The layout of a trivial class, laid out once and kept by its canonical
// type; why it is not one otherwise (MEM-066).
std::expected<std::size_t, std::string> ResourceLowering::class_layout(CXType type, unsigned depth) {
    const CXType canonical = clang_getUnqualifiedType(clang_getCanonicalType(type));
    for (std::size_t index = 0; index < classes_.size(); ++index) {
        if (clang_equalTypes(classes_[index].type, canonical) != 0) {
            return index;
        }
    }
    const std::string name = spelling_of(canonical);
    if (depth == 0) {
        class_rule_ = std::string(kObjects);
    }
    const auto not_trivial = [&](const std::string& why) {
        return std::unexpected("an object of class '" + name + "', which has " + why +
                               ", is not a trivial class the resource program models");
    };
    const auto holds_pointer = [&](const std::string& member) {
        return std::unexpected("an object of class '" + name + "', whose member '" + member +
                               "' is a pointer or reference, which would own or designate storage through the "
                               "object: a pointer stored in an object has no provenance in the resource "
                               "calculus, so neither an owning class nor one designating other storage is "
                               "modeled by the resource program");
    };
    if (depth > kMaxClassDepth) {
        return not_trivial("members of class type nested more deeply than the lowering follows");
    }
    if (canonical.kind != CXType_Record) {
        return std::unexpected("a value of type '" + name + "' is not of class type");
    }
    const CXCursor declaration = clang_getTypeDeclaration(canonical);
    const CXCursor defined = clang_getCursorDefinition(declaration);
    if (clang_Cursor_isNull(defined) != 0) {
        return not_trivial("no definition");
    }
    const CXCursorKind kind = clang_getCursorKind(defined);
    if (kind == CXCursor_UnionDecl) {
        return not_trivial("the form of a union");
    }
    if (kind != CXCursor_StructDecl && kind != CXCursor_ClassDecl) {
        return not_trivial("the form of a " + take(clang_getCursorKindSpelling(kind)));
    }
    if (clang_Cursor_isNull(clang_getSpecializedCursorTemplate(defined)) == 0 ||
        clang_Type_getNumTemplateArguments(canonical) > 0) {
        return not_trivial("the form of a specialization of a template");
    }
    if (clang_Cursor_isAnonymousRecordDecl(defined) != 0 || clang_Cursor_isAnonymous(defined) != 0) {
        return not_trivial("no name");
    }
    const Declared members = declared_members(defined);
    if (members.refused.has_value()) {
        return not_trivial(*members.refused);
    }
    // A class with a user-provided constructor or destructor is MEM-067's:
    // its members may be of any access and have default initializers.
    if (!members.special) {
        if (const auto member = unmodeled_member(defined)) {
            return not_trivial(*member);
        }
        if (clang_isPODType(canonical) == 0) {
            return not_trivial("a special member that is not trivial");
        }
    }
    ClassLayout layout;
    layout.type = canonical;
    layout.name = name;
    layout.special = members.special;
    layout.destructor = members.destructor;
    std::optional<std::string> refused;
    std::vector<CXCursor> fields;
    for (const CXCursor child : children_of(defined)) {
        const CXCursorKind child_kind = clang_getCursorKind(child);
        if (child_kind == CXCursor_FieldDecl) {
            fields.push_back(child);
        } else if (child_kind == CXCursor_UnionDecl || child_kind == CXCursor_StructDecl ||
                   child_kind == CXCursor_ClassDecl) {
            if (clang_Cursor_isAnonymousRecordDecl(child) != 0) {
                return not_trivial("an anonymous member");
            }
        }
    }
    for (const CXCursor field : fields) {
        const std::string member = take(clang_getCursorSpelling(field));
        if (member.empty()) {
            return not_trivial("an anonymous member");
        }
        if (clang_Cursor_isBitField(field) != 0) {
            return not_trivial("the bit-field '" + member + "'");
        }
        if (!layout.special && clang_getCXXAccessSpecifier(field) != CX_CXXPublic) {
            return not_trivial("the member '" + member + "' that is not public");
        }
        layout.initializers = layout.initializers || initialized(field);
        for (const CXCursor part : children_of(field)) {
            if (clang_isAttribute(clang_getCursorKind(part)) != 0) {
                return not_trivial("an attribute on the member '" + member + "'");
            }
        }
        const CXType declared = clang_getCanonicalType(clang_getCursorType(field));
        // A pointer stored in an object has no provenance in the calculus: a
        // pointer read from storage designates nothing (ReadPointer), and no
        // summary carries what a member owns with the object (MEM-068).
        if (declared.kind == CXType_Pointer || declared.kind == CXType_LValueReference ||
            declared.kind == CXType_RValueReference || declared.kind == CXType_MemberPointer) {
            class_rule_ = "MEM-068";
            return holds_pointer(member);
        }
        ClassField made;
        made.declaration = field;
        made.name = member;
        made.offset = layout.leaves;
        if (declared.kind == CXType_ConstantArray) {
            const CXType element = clang_getArrayElementType(declared);
            const auto scalar = resource_scalar(element);
            const long long extent = clang_getArraySize(declared);
            if (!scalar || extent <= 0 || extent > kMaxClassLeaves) {
                return not_trivial("the array member '" + member + "' of type '" + spelling_of(declared) + "'");
            }
            made.scalar = *scalar;
            made.extent = static_cast<std::uint32_t>(extent);
            made.leaves = made.extent;
            for (std::uint32_t leaf = 0; leaf < made.extent; ++leaf) {
                layout.leaf_types.push_back(*scalar);
            }
        } else if (declared.kind == CXType_Record) {
            auto nested = class_layout(declared, depth + 1);
            if (!nested) {
                return std::unexpected(std::move(nested.error()));
            }
            if (classes_[*nested].special) {
                return not_trivial("the member '" + member + "' of class '" + classes_[*nested].name +
                                   "', which declares a constructor or destructor (MEM-067)");
            }
            // A layout may be added while the nested one is laid out, so the
            // nested one is read by its index.
            made.layout = *nested;
            made.leaves = classes_[*nested].leaves;
            const std::vector<kernel::IntType> types = classes_[*nested].leaf_types;
            layout.leaf_types.insert(layout.leaf_types.end(), types.begin(), types.end());
        } else {
            const auto scalar = resource_scalar(declared);
            if (!scalar) {
                return not_trivial("the member '" + member + "', " + scalar.error());
            }
            made.scalar = *scalar;
            layout.leaf_types.push_back(*scalar);
        }
        layout.leaves += made.leaves;
        if (layout.leaves > kMaxClassLeaves) {
            return not_trivial("more scalar members than the lowering follows");
        }
        layout.fields.push_back(std::move(made));
    }
    if (layout.leaves == 0) {
        return not_trivial("no scalar member");
    }
    classes_.push_back(std::move(layout));
    return classes_.size() - 1;
}

const ResourceLowering::ClassField* ResourceLowering::field_of(std::size_t layout, CXCursor member) const {
    for (const ClassField& field : classes_[layout].fields) {
        if (clang_equalCursors(field.declaration, member) != 0) {
            return &field;
        }
    }
    return nullptr;
}

// A local of class type, or a local reference or pointer to one (MEM-066).
ResourceLowering::Done ResourceLowering::lower_class_variable(CXCursor variable, const std::string& name,
                                                              std::vector<CXCursor> initializer) {
    const CXType declared = clang_getCanonicalType(clang_getCursorType(variable));
    if (declared.kind != CXType_Record) {
        return lower_class_alias(variable, name, std::move(initializer));
    }
    if (clang_isVolatileQualifiedType(declared) != 0) {
        return std::unexpected(
            refuse(variable, "the volatile object '" + name + "' is not modeled by the resource program"));
    }
    auto layout = class_layout(declared);
    if (!layout) {
        return std::unexpected(resource_refusal(variable, class_rule_, "local '" + name + "' is " + layout.error()));
    }
    const std::uint32_t leaves = classes_[*layout].leaves;
    if (initializer.size() > 1) {
        return std::unexpected(resource_refusal(variable, std::string(kCorrespondence),
                                                "the initializer of local '" + name + "' could not be resolved"));
    }
    Live live;
    live.declaration = variable;
    live.layout = *layout;
    live.object.name = name;
    live.object.leaves = leaves;
    live.object.storage = resource::PointerVar{program_.pointers++};
    live.object.pointer = live.object.storage;
    live.object.region = resource::RegionVar{program_.regions++};
    emit(resource::Acquire{live.object.storage,
                           live.object.region,
                           resource::StorageKind::Automatic,
                           resource::ReleaseForm::ScopeEnd,
                           {},
                           resource::integer(leaves),
                           leaves,
                           false},
         variable);
    live.object.version = fresh_version();
    live.object.runs = {LiveRun{0, leaves, resource::ObjectState::Absent, live.object.version}};
    // The name is in scope in its own initializer (C++ [basic.scope.pdecl]):
    // a member read there is read from storage whose objects have not begun.
    state_.live.push_back(live);
    // A user-provided constructor begins the object itself (MEM-067).
    auto constructed = construct_object(variable, name, *layout, initializer);
    if (!constructed) {
        return std::unexpected(std::move(constructed.error()));
    }
    if (*constructed) {
        return {};
    }
    auto established = initialize_object(variable, name, *layout, initializer);
    if (!established) {
        return std::unexpected(std::move(established.error()));
    }
    const resource::PointerVar object{program_.pointers++};
    const resource::Version contents = fresh_version();
    emit(resource::Begin{object, state_.live.back().object.storage, leaves, leaves, *established, contents}, variable);
    LiveObject& begun = state_.live.back().object;
    begun.pointer = object;
    begun.state = *established;
    begun.version = contents;
    begun.runs = {LiveRun{0, leaves, *established, contents}};
    return {};
}

// How a class object's initializer initializes it, its reads made in order:
// none for default-initialization by the trivial default constructor, a
// braced list for aggregate initialization, and an lvalue of the class for
// its trivial copy or move constructor (MEM-066; C++ [dcl.init]).
ResourceLowering::Lowered<resource::ObjectState> ResourceLowering::initialize_object(
    CXCursor variable, const std::string& name, std::size_t layout, const std::vector<CXCursor>& initializer) {
    if (initializer.empty()) {
        return resource::ObjectState::Indeterminate;
    }
    const CXCursor value = without_parentheses(initializer.front());
    const CXCursorKind kind = clang_getCursorKind(value);
    if (kind == CXCursor_InitListExpr) {
        const std::vector<CXCursor> elements = operands_of(value);
        // `S s{t}` with `t` of the class copies it (C++ [dcl.init.list]).
        if (elements.size() == 1 && record(clang_getCursorType(elements.front()))) {
            if (auto copied = copy_source(elements.front(), layout); !copied) {
                return std::unexpected(std::move(copied.error()));
            }
            return resource::ObjectState::Initialized;
        }
        if (Done read = aggregate_reads(value, layout, 0); !read) {
            return std::unexpected(std::move(read.error()));
        }
        return resource::ObjectState::Initialized;
    }
    if (kind == CXCursor_CallExpr && clang_getCursorKind(clang_getCursorReferenced(value)) == CXCursor_Constructor) {
        const CXCursor constructor = clang_getCursorReferenced(value);
        const std::vector<CXCursor> arguments = operands_of(value);
        if (clang_CXXConstructor_isDefaultConstructor(constructor) != 0 && arguments.empty()) {
            // Default-initialization names nothing but the variable; any
            // other spelling of the default constructor makes a temporary
            // or value-initializes.
            const std::vector<std::string> tokens = tokens_of(value);
            if (tokens.size() == 1 && tokens.front() == name) {
                return resource::ObjectState::Indeterminate;
            }
        } else if ((clang_CXXConstructor_isCopyConstructor(constructor) != 0 ||
                    clang_CXXConstructor_isMoveConstructor(constructor) != 0) &&
                   arguments.size() == 1) {
            if (auto copied = copy_source(arguments.front(), layout); !copied) {
                return std::unexpected(std::move(copied.error()));
            }
            return resource::ObjectState::Initialized;
        }
    }
    return std::unexpected(refuse(variable, "the initializer of class object '" + name +
                                                "' is a temporary of class type or another form than default-"
                                                "initialization, a braced list or an object of its class, which the "
                                                "resource program does not model"));
}

// The reads of a braced list aggregate-initializing a class: each element
// initializes its member, in declaration order; the members it does not name
// are value-initialized and make no read (C++ [dcl.init.aggr]).
ResourceLowering::Done ResourceLowering::aggregate_reads(CXCursor list, std::size_t layout, unsigned depth) {
    if (depth > kMaxClassDepth) {
        return std::unexpected(refuse(list, "a braced list nested more deeply than the lowering follows"));
    }
    const std::vector<CXCursor> elements = operands_of(list);
    const std::vector<ClassField> fields = classes_[layout].fields;
    if (elements.size() > fields.size()) {
        return std::unexpected(refuse(list, "a braced list with more elements than its class has members, by brace "
                                            "elision, is not modeled by the resource program"));
    }
    for (std::size_t index = 0; index < elements.size(); ++index) {
        const CXCursor element = elements[index];
        const ClassField& field = fields[index];
        const std::vector<std::string> tokens = tokens_of(element);
        if (!tokens.empty() && (tokens.front() == "." || tokens.front() == "[")) {
            return std::unexpected(refuse(element, "a designated initializer is not modeled by the resource program"));
        }
        const bool braced = clang_getCursorKind(element) == CXCursor_InitListExpr;
        if (field.layout.has_value()) {
            if (!braced) {
                return std::unexpected(refuse(element, "member '" + field.name +
                                                           "' of class type initialized other than by a braced "
                                                           "list of its own is not modeled by the resource program"));
            }
            if (Done read = aggregate_reads(element, *field.layout, depth + 1); !read) {
                return read;
            }
            continue;
        }
        if (field.extent != 0) {
            if (!braced) {
                return std::unexpected(refuse(element, "array member '" + field.name +
                                                           "' initialized other than by a braced list of its own, "
                                                           "by brace elision or from a string, is not modeled by "
                                                           "the resource program"));
            }
            const std::vector<CXCursor> values = operands_of(element);
            if (values.size() > field.extent) {
                return std::unexpected(
                    resource_refusal(element, std::string(kCorrespondence),
                                     "the initializer of member '" + field.name + "' could not be resolved"));
            }
            for (const CXCursor each : values) {
                if (Done read = element_read(each, field); !read) {
                    return read;
                }
            }
            continue;
        }
        if (braced) {
            return std::unexpected(refuse(element, "a braced initializer of the scalar member '" + field.name +
                                                       "' is not modeled by the resource program"));
        }
        if (Done read = element_read(element, field); !read) {
            return read;
        }
    }
    return {};
}

// One scalar's initializer in a braced list: its value, of the member's type.
ResourceLowering::Done ResourceLowering::element_read(CXCursor element, const ClassField& field) {
    const std::vector<std::string> tokens = tokens_of(element);
    if (clang_getCursorKind(element) == CXCursor_InitListExpr ||
        (!tokens.empty() && (tokens.front() == "." || tokens.front() == "["))) {
        return std::unexpected(refuse(element, "a braced or designated initializer of an element of member '" +
                                                   field.name + "' is not modeled by the resource program"));
    }
    auto value = value_of(element, 0);
    if (!value) {
        return std::unexpected(std::move(value.error()));
    }
    if (!(value->type == field.scalar)) {
        return std::unexpected(resource_refusal(element, std::string(kCorrespondence),
                                                "an initializer of member '" + field.name + "' is not of its type"));
    }
    return {};
}

// The source a trivial copy or move constructor copies: every leaf read, in
// declaration order (C++ [class.copy.ctor]).
ResourceLowering::Done ResourceLowering::copy_source(CXCursor source, std::size_t layout) {
    if (classes_[layout].special) {
        return std::unexpected(resource_refusal(source, "MEM-067",
                                                "a copy or a move of an object of class '" + classes_[layout].name +
                                                    "', which declares a constructor or destructor, is not modeled "
                                                    "by the resource program"));
    }
    auto from = object_place(source, 0);
    if (!from) {
        return std::unexpected(std::move(from.error()));
    }
    if (from->layout != layout) {
        return std::unexpected(resource_refusal(source, std::string(kCorrespondence),
                                                "the object copied here is not of the class it initializes"));
    }
    for (std::uint32_t leaf = 0; leaf < classes_[layout].leaves; ++leaf) {
        auto read = read_place(leaf_place(*from, leaf, source), source);
        if (!read) {
            return std::unexpected(std::move(read.error()));
        }
    }
    return {};
}

// The place of leaf `leaf` of a class place: a pointer to it formed by
// `Member`, one leaf of stride one.
ResourceLowering::Place ResourceLowering::leaf_place(const ObjectPlace& place, std::uint32_t leaf, CXCursor at) {
    const resource::PointerVar result{program_.pointers++};
    emit(resource::Member{result, place.pointer, place.offset + leaf, 1, 1}, at);
    Place made{result, place.region, place.object, classes_[place.layout].leaf_types[leaf],
               element_at(place.first + leaf)};
    made.member = true;
    return made;
}

// The class object, or subobject of class type, an lvalue designates: a
// local object, the referent of a local reference, `*p` of a local pointer,
// or a member of class type of one of them (MEM-066).
ResourceLowering::Lowered<ResourceLowering::ObjectPlace> ResourceLowering::object_place(CXCursor expression,
                                                                                        unsigned depth) {
    if (depth > kMaxClassDepth * 4) {
        return std::unexpected(refuse(expression, "an object designated more deeply than the lowering follows"));
    }
    CXCursor designated = without_parentheses(expression);
    // A conversion adding qualifiers to an lvalue of class type designates
    // the same object.
    for (std::optional<CXCursor> converted = bridge::implicit_operand(designated);
         converted.has_value() && record(clang_getCursorType(designated)) &&
         clang_equalTypes(clang_getUnqualifiedType(clang_getCanonicalType(clang_getCursorType(designated))),
                          clang_getUnqualifiedType(clang_getCanonicalType(clang_getCursorType(*converted)))) != 0;
         converted = bridge::implicit_operand(designated)) {
        designated = without_parentheses(*converted);
    }
    const CXCursorKind kind = clang_getCursorKind(designated);
    if (kind == CXCursor_DeclRefExpr) {
        Live* live = find_live(clang_getCursorReferenced(designated));
        if (live == nullptr || !live->layout.has_value()) {
            return std::unexpected(refuse(designated, "'" + take(clang_getCursorSpelling(designated)) +
                                                          "' is not a class object of this function the resource "
                                                          "program models"));
        }
        switch (live->naming) {
            case Naming::Object:
                return ObjectPlace{live->object.pointer, live->object.region, live, *live->layout, 0, 0, true};
            case Naming::Reference: {
                const Place through = place_through(live->alias, live->designates, kernel::IntType{}, live->element);
                return ObjectPlace{
                    live->alias, live->designates, through.object, *live->layout, 0, leaf_of(live->element), true};
            }
            case Naming::Pointer:
                break;
        }
        return std::unexpected(refuse(designated, "pointer '" + live->object.name +
                                                      "' to a class object used other than by '->', '*' or being "
                                                      "assigned is not modeled by the resource program"));
    }
    if (kind == CXCursor_UnaryOperator && clang_getCursorUnaryOperatorKind(designated) == CXUnaryOperator_Deref) {
        const std::vector<CXCursor> operands = operands_of(designated);
        if (operands.size() != 1) {
            return std::unexpected(resource_refusal(designated, std::string(kCorrespondence),
                                                    "the operand of this '*' could not be resolved"));
        }
        return pointed_object(operands.front(), depth + 1);
    }
    if (kind == CXCursor_MemberRefExpr && record(clang_getCursorType(designated))) {
        auto base = member_base(designated, depth + 1);
        if (!base) {
            return std::unexpected(std::move(base.error()));
        }
        const ClassField* field = field_of(base->layout, clang_getCursorReferenced(designated));
        if (field == nullptr || !field->layout.has_value()) {
            return std::unexpected(resource_refusal(designated, std::string(kCorrespondence),
                                                    "the member this access names could not be resolved"));
        }
        return ObjectPlace{base->pointer,
                           base->region,
                           base->object,
                           *field->layout,
                           base->offset + field->offset,
                           base->first + field->offset,
                           false};
    }
    return std::unexpected(refuse(designated, "a class object designated by a " + resource_kind_name(designated) +
                                                  ", a temporary of class type among them, is not modeled by the "
                                                  "resource program"));
}

// The class object a pointer designates, for `*p` and `p->m`.
ResourceLowering::Lowered<ResourceLowering::ObjectPlace> ResourceLowering::pointed_object(CXCursor pointer,
                                                                                          unsigned depth) {
    auto value = object_pointer(pointer, depth + 1);
    if (!value) {
        return std::unexpected(std::move(value.error()));
    }
    if (!value->pointer.has_value() || !value->layout.has_value()) {
        return std::unexpected(refuse(pointer, "'*' or '->' of a null pointer constant is not modeled by the "
                                               "resource program"));
    }
    const Place through = place_through(*value->pointer, value->region, kernel::IntType{}, value->element);
    return ObjectPlace{*value->pointer,         value->region, through.object, *value->layout, 0,
                       leaf_of(value->element), true};
}

// The object whose member `access` names: the left operand of `.`, or what
// the pointer of `->` designates.
ResourceLowering::Lowered<ResourceLowering::ObjectPlace> ResourceLowering::member_base(CXCursor access,
                                                                                       unsigned depth) {
    const std::vector<CXCursor> operands = operands_of(access);
    // A member named alone in a constructor or destructor is one of the
    // object `this` designates (MEM-067).
    if (Live* object = self(); operands.empty() && object != nullptr && object->layout.has_value()) {
        return ObjectPlace{object->object.pointer, object->object.region, object, *object->layout, 0, 0, true};
    }
    if (operands.size() != 1) {
        return std::unexpected(refuse(access, "a member access with no object, an implicit 'this' among them, is "
                                              "not modeled by the resource program yet"));
    }
    const CXType base = clang_getCanonicalType(clang_getCursorType(operands.front()));
    if (base.kind == CXType_Pointer) {
        return pointed_object(operands.front(), depth + 1);
    }
    return object_place(operands.front(), depth + 1);
}

// `s.m` or `p->m` of a scalar member: a pointer to it formed by `Member`,
// then the place an access goes through (MEM-066).
ResourceLowering::Lowered<ResourceLowering::Place> ResourceLowering::member_place(CXCursor access, unsigned depth) {
    const CXCursor member = clang_getCursorReferenced(access);
    if (clang_getCursorKind(member) != CXCursor_FieldDecl) {
        return std::unexpected(refuse(access, "a member access naming a " + resource_kind_name(member) +
                                                  " is not modeled by the resource program"));
    }
    auto base = member_base(access, depth + 1);
    if (!base) {
        return std::unexpected(std::move(base.error()));
    }
    const ClassField* field = field_of(base->layout, member);
    if (field == nullptr) {
        return std::unexpected(resource_refusal(access, std::string(kCorrespondence),
                                                "the member this access names could not be resolved"));
    }
    if (field->layout.has_value() || field->extent != 0) {
        return std::unexpected(refuse(access, "member '" + field->name +
                                                  "', a class object or an array, used other than by a member "
                                                  "access, its conversion to a pointer or a copy is not modeled by "
                                                  "the resource program"));
    }
    const resource::PointerVar result{program_.pointers++};
    emit(resource::Member{result, base->pointer, base->offset + field->offset, 1, 1}, access);
    Place place{result, base->region, base->object, field->scalar, element_at(base->first + field->offset)};
    place.member = true;
    return place;
}

// An array member converted to a pointer to its first element, in the array
// object of its elements (MEM-057, MEM-066).
ResourceLowering::Lowered<ResourceLowering::PointerValue> ResourceLowering::member_array(CXCursor access,
                                                                                         unsigned depth) {
    auto base = member_base(access, depth + 1);
    if (!base) {
        return std::unexpected(std::move(base.error()));
    }
    const ClassField* field = field_of(base->layout, clang_getCursorReferenced(access));
    if (field == nullptr || field->extent == 0) {
        return std::unexpected(resource_refusal(access, std::string(kCorrespondence),
                                                "the array member this access names could not be resolved"));
    }
    const resource::PointerVar result{program_.pointers++};
    emit(resource::Member{result, base->pointer, base->offset + field->offset, field->leaves, 1}, access);
    return PointerValue{result, base->region, field->scalar, element_at(base->first + field->offset)};
}

// A pointer to a class object: `&` of one, a local pointer to one, or
// `nullptr` (MEM-055, MEM-066).
ResourceLowering::Lowered<ResourceLowering::PointerValue> ResourceLowering::object_pointer(CXCursor expression,
                                                                                           unsigned depth) {
    const CXCursor value = without_parentheses(expression);
    const CXType type = clang_getCanonicalType(clang_getCursorType(value));
    if (type.kind != CXType_Pointer) {
        return std::unexpected(
            resource_refusal(value, std::string(kCorrespondence), "the pointer here could not be resolved"));
    }
    auto layout = class_layout(clang_getPointeeType(type));
    if (!layout) {
        return std::unexpected(resource_refusal(value, class_rule_, "a pointer to " + layout.error()));
    }
    const CXCursorKind kind = clang_getCursorKind(value);
    const std::vector<CXCursor> operands = operands_of(value);
    // `this` in a constructor or destructor (MEM-067).
    if (kind == CXCursor_CXXThisExpr && self() != nullptr && self()->layout == *layout) {
        PointerValue pointer{self()->object.pointer, self()->object.region, kernel::IntType{}};
        pointer.layout = *layout;
        return pointer;
    }
    if (kind == CXCursor_UnaryOperator && clang_getCursorUnaryOperatorKind(value) == CXUnaryOperator_AddrOf &&
        operands.size() == 1) {
        auto place = object_place(operands.front(), depth + 1);
        if (!place) {
            return std::unexpected(std::move(place.error()));
        }
        if (place->layout != *layout) {
            return std::unexpected(resource_refusal(value, std::string(kCorrespondence),
                                                    "the object '&' designates here is not of the class it points to"));
        }
        PointerValue pointer{place->pointer, place->region, kernel::IntType{}, element_at(place->first)};
        pointer.layout = *layout;
        if (!place->whole) {
            const resource::PointerVar result{program_.pointers++};
            const std::uint32_t leaves = classes_[*layout].leaves;
            emit(resource::Member{result, place->pointer, place->offset, leaves, leaves}, value);
            pointer.pointer = result;
        }
        return pointer;
    }
    if (kind == CXCursor_DeclRefExpr) {
        const Live* live = find_live(clang_getCursorReferenced(value));
        if (live == nullptr || live->naming != Naming::Pointer || live->layout != *layout) {
            return std::unexpected(refuse(value, "'" + take(clang_getCursorSpelling(value)) +
                                                     "' is not a local pointer to a class object of this function, "
                                                     "which the resource program does not model"));
        }
        PointerValue pointer{live->alias, live->designates, kernel::IntType{}, live->element};
        pointer.layout = *layout;
        return pointer;
    }
    if (const std::optional<CXCursor> converted = bridge::implicit_operand(value)) {
        const CXCursor operand = without_parentheses(*converted);
        if (clang_getCursorKind(operand) == CXCursor_CXXNullPtrLiteralExpr) {
            PointerValue pointer{std::nullopt, std::nullopt, kernel::IntType{}};
            pointer.layout = *layout;
            return pointer;
        }
        const CXType from = clang_getCanonicalType(clang_getCursorType(operand));
        if (from.kind == CXType_Pointer &&
            clang_equalTypes(clang_getUnqualifiedType(clang_getCanonicalType(clang_getPointeeType(from))),
                             clang_getUnqualifiedType(clang_getCanonicalType(clang_getPointeeType(type)))) != 0) {
            return object_pointer(operand, depth + 1);
        }
    }
    return std::unexpected(refuse(value, "a pointer to a class object given by a " + resource_kind_name(value) +
                                             " is not modeled by the resource program"));
}

// A local reference or pointer to a class object: a pointer of the program
// bound to what its initializer designates (MEM-055, MEM-066). A reference
// binds only an lvalue of its class; one bound to a temporary, which would
// extend its lifetime, is refused (C++ [class.temporary]).
ResourceLowering::Done ResourceLowering::lower_class_alias(CXCursor variable, const std::string& name,
                                                           std::vector<CXCursor> initializer) {
    const CXType declared = clang_getCanonicalType(clang_getCursorType(variable));
    const bool reference = declared.kind == CXType_LValueReference;
    const std::string noun = reference ? "reference" : "pointer";
    if (declared.kind == CXType_RValueReference) {
        return std::unexpected(refuse(variable, "local '" + name +
                                                    "', an rvalue reference to a class object, is not modeled by the "
                                                    "resource program"));
    }
    auto layout = class_layout(clang_getPointeeType(declared));
    if (!layout) {
        return std::unexpected(
            resource_refusal(variable, class_rule_, "local " + noun + " '" + name + "' to " + layout.error()));
    }
    bool null = false;
    if (initializer.size() == 1 && clang_getCursorKind(initializer.front()) == CXCursor_InitListExpr) {
        std::vector<CXCursor> elements = operands_of(initializer.front());
        null = elements.empty() && !reference;
        initializer = std::move(elements);
    }
    if ((initializer.empty() && !null) || initializer.size() > 1) {
        return std::unexpected(refuse(variable, "local " + noun + " '" + name +
                                                    "' to a class object with no single initializer is not modeled "
                                                    "by the resource program"));
    }
    Live live;
    live.declaration = variable;
    live.naming = reference ? Naming::Reference : Naming::Pointer;
    live.layout = *layout;
    live.object.name = name;
    live.alias = resource::PointerVar{program_.pointers++};
    if (null) {
        emit(resource::Null{live.alias}, variable);
    } else if (reference) {
        auto place = object_place(initializer.front(), 0);
        if (!place) {
            return std::unexpected(refuse(initializer.front(), "reference '" + name +
                                                                   "' bound to anything but a class object the "
                                                                   "resource program models, a temporary whose "
                                                                   "lifetime it would extend among them, is not "
                                                                   "modeled: " +
                                                                   place.error().message));
        }
        if (place->layout != *layout) {
            return std::unexpected(
                resource_refusal(variable, std::string(kCorrespondence),
                                 "the object reference '" + name + "' is bound to is not of its class"));
        }
        if (place->object == nullptr || place->object->object.state == resource::ObjectState::Absent) {
            return std::unexpected(refuse(variable, "a reference must bind to a live class object"));
        }
        if (place->whole) {
            emit(resource::Copy{live.alias, place->pointer}, variable);
        } else {
            const std::uint32_t leaves = classes_[*layout].leaves;
            emit(resource::Member{live.alias, place->pointer, place->offset, leaves, leaves}, variable);
        }
        live.designates = place->region;
        live.element = element_at(place->first);
    } else {
        auto value = object_pointer(initializer.front(), 0);
        if (!value) {
            return std::unexpected(std::move(value.error()));
        }
        if (value->pointer.has_value()) {
            emit(resource::Copy{live.alias, *value->pointer}, variable);
        } else {
            emit(resource::Null{live.alias}, variable);
        }
        live.designates = value->region;
        live.element = value->element;
    }
    state_.live.push_back(std::move(live));
    return {};
}

// `a = b` of two objects of one trivial class at the top of an expression
// statement: its trivial assignment operator reads each leaf of `b` and
// writes the same leaf of `a`, in declaration order (C++ [class.copy.assign]).
// False where `expression` is no such assignment.
ResourceLowering::Lowered<bool> ResourceLowering::assign_object(CXCursor expression) {
    const CXCursor method = clang_getCursorReferenced(expression);
    if (clang_getCursorKind(expression) == CXCursor_CallExpr && clang_getCursorKind(method) == CXCursor_Destructor) {
        return destroy_explicitly(expression); // MEM-067
    }
    if (clang_getCursorKind(expression) != CXCursor_CallExpr || clang_getCursorKind(method) != CXCursor_CXXMethod ||
        (clang_CXXMethod_isCopyAssignmentOperator(method) == 0 &&
         clang_CXXMethod_isMoveAssignmentOperator(method) == 0)) {
        return false;
    }
    auto layout = class_layout(clang_getCursorType(clang_getCursorSemanticParent(method)));
    if (!layout) {
        return std::unexpected(resource_refusal(expression, class_rule_, "an assignment of " + layout.error()));
    }
    if (clang_Cursor_getNumArguments(expression) != 2) {
        return std::unexpected(resource_refusal(expression, std::string(kCorrespondence),
                                                "the operands of this assignment could not be resolved"));
    }
    auto from = object_place(clang_Cursor_getArgument(expression, 1), 0);
    if (!from) {
        return std::unexpected(std::move(from.error()));
    }
    auto to = object_place(clang_Cursor_getArgument(expression, 0), 0);
    if (!to) {
        return std::unexpected(std::move(to.error()));
    }
    if (from->layout != *layout || to->layout != *layout) {
        return std::unexpected(resource_refusal(expression, std::string(kCorrespondence),
                                                "the objects of this assignment are not of its class"));
    }
    if (classes_[*layout].special) {
        return std::unexpected(resource_refusal(expression, "MEM-067",
                                                "an assignment of an object of class '" + classes_[*layout].name +
                                                    "', which declares a constructor or destructor, is not modeled "
                                                    "by the resource program"));
    }
    for (std::uint32_t leaf = 0; leaf < classes_[*layout].leaves; ++leaf) {
        auto read = read_place(leaf_place(*from, leaf, expression), expression);
        if (!read) {
            return std::unexpected(std::move(read.error()));
        }
        if (Done written = write_place(leaf_place(*to, leaf, expression), expression); !written) {
            return std::unexpected(std::move(written.error()));
        }
    }
    return true;
}

ResourceRefusal resource_class_unmodeled(CXCursor at, std::string what) {
    return refuse(at, std::move(what));
}

} // namespace cppl::clangbridge::detail
