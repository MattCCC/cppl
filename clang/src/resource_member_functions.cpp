#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"

#include <algorithm>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// Member functions (SPEC.md 32.10, MEM-065).
//
// A non-static member function of a class MEM-066 or MEM-067 lays out is
// lowered as a function of its own whose first pointer parameter is `this`,
// as a constructor or destructor is. No contract form states a capability of
// the implicit object, so its summary of `this` is derived, in the one form
// whether it is `const` fixes: the object initialized and held whole, given
// back initialized and whole at a version of its own; or a share of it
// initialized, given back as it was taken. A call of one passes the object it
// is called for; whether that object is alive and initialized, and whether the
// pointer holds what the summary takes, is the checker's to decide.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

constexpr std::string_view kCorrespondence = "MEM-047";
constexpr std::string_view kCalls = "MEM-058";
constexpr std::string_view kMembers = "MEM-065";

ResourceRefusal refuse(CXCursor at, std::string message) {
    return resource_refusal(at, std::string(kMembers), std::move(message));
}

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

// Whether `cursor`'s extent is written within `outer`'s: an argument a call
// spells, and not a default argument spelled at the callee's declaration.
bool within(CXSourceRange inner, CXSourceRange outer) {
    if (clang_Range_isNull(inner) != 0 || clang_Range_isNull(outer) != 0) {
        return false;
    }
    unsigned inner_begin = 0;
    unsigned inner_end = 0;
    unsigned outer_begin = 0;
    unsigned outer_end = 0;
    CXFile inner_file = nullptr;
    CXFile outer_file = nullptr;
    clang_getFileLocation(clang_getRangeStart(inner), &inner_file, nullptr, nullptr, &inner_begin);
    clang_getFileLocation(clang_getRangeEnd(inner), nullptr, nullptr, nullptr, &inner_end);
    clang_getFileLocation(clang_getRangeStart(outer), &outer_file, nullptr, nullptr, &outer_begin);
    clang_getFileLocation(clang_getRangeEnd(outer), nullptr, nullptr, nullptr, &outer_end);
    return inner_file != nullptr && clang_File_isEqual(inner_file, outer_file) != 0 && outer_begin <= inner_begin &&
           inner_end <= outer_end && inner_begin < inner_end;
}

// The first token of `cursor`'s extent.
std::string first_token(CXCursor cursor) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(cursor);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(cursor), &tokens, &count);
    std::string spelled = count > 0 ? take(clang_getTokenSpelling(unit, tokens[0])) : std::string();
    if (tokens != nullptr) {
        clang_disposeTokens(unit, tokens, count);
    }
    return spelled;
}

// The chunk of region 0 a member function's summary takes of the object
// `this` designates: all its leaves, held whole or as a share.
resource::Chunk object_chunk(std::uint32_t leaves, bool share, resource::Version version) {
    return resource::Chunk{resource::Footprint{resource::RegionVar{0}, resource::Generation{0}, resource::integer(0),
                                               resource::integer(leaves)},
                           share ? resource::Fraction{1, 1} : resource::Fraction::whole(),
                           resource::ObjectState::Initialized, version};
}

bool non_static_member(CXCursor function) {
    return clang_getCursorKind(function) == CXCursor_CXXMethod && clang_CXXMethod_isStatic(function) == 0;
}

} // namespace

std::optional<ResourceRefusal> resource_member_refusal(CXCursor function) {
    if (!non_static_member(function)) {
        return std::nullopt;
    }
    const CXCursor owner = clang_getCursorSemanticParent(function);
    const std::string name = take(clang_getCursorSpelling(function));
    const std::string owner_name = take(clang_getCursorSpelling(owner));
    if (clang_getCursorKind(owner) == CXCursor_ClassDecl && clang_Cursor_isAnonymous(owner) != 0 &&
        name == "operator()") {
        return refuse(function, "a lambda's function call operator is not modeled by the resource program");
    }
    if (clang_CXXMethod_isVirtual(function) != 0) {
        return refuse(function, "the virtual function '" + name + "' is not modeled by the resource program");
    }
    if (name.starts_with("operator")) {
        return refuse(function, "the overloaded operator '" + name + "' is not modeled by the resource program");
    }
    if (clang_Cursor_isNull(clang_getSpecializedCursorTemplate(function)) == 0 ||
        clang_Cursor_isNull(clang_getSpecializedCursorTemplate(owner)) == 0) {
        return refuse(function, "member function '" + name +
                                    "', a specialization of a member function template or a member of a class "
                                    "template, is not modeled by the resource program");
    }
    const auto of_class_with = [&](const std::string& part) {
        return refuse(function, "member function '" + name + "' of class '" + owner_name + "', which has " + part +
                                    ", is not modeled by the resource program");
    };
    for (const CXCursor part : children_of(owner)) {
        const CXCursorKind kind = clang_getCursorKind(part);
        if (kind == CXCursor_CXXBaseSpecifier) {
            return of_class_with("a base class");
        }
        if ((kind == CXCursor_CXXMethod || kind == CXCursor_Destructor) && clang_CXXMethod_isVirtual(part) != 0) {
            return of_class_with("a virtual function");
        }
    }
    const CXType type = clang_getCursorType(function);
    if (clang_Type_getCXXRefQualifier(type) != CXRefQualifier_None) {
        return refuse(function, "the ref-qualified member function '" + name +
                                    "' is not modeled by the resource program: the summary does not distinguish the "
                                    "value category of its implicit object");
    }
    // A function type's spelling ends in its qualifiers, after its
    // parameters' closing parenthesis.
    const std::string spelled = take(clang_getTypeSpelling(type));
    const std::size_t closed = spelled.rfind(')');
    if (closed != std::string::npos && spelled.find("volatile", closed) != std::string::npos) {
        return refuse(function, "the volatile member function '" + name + "' is not modeled by the resource program");
    }
    const int count = clang_Cursor_getNumArguments(function);
    for (int index = 0; index < count; ++index) {
        const CXCursor parameter = clang_Cursor_getArgument(function, static_cast<unsigned>(index));
        if (index == 0 && first_token(parameter) == "this") {
            return refuse(function, "member function '" + name +
                                        "', with an explicit object parameter, is not modeled by the resource program");
        }
        // A reference parameter is MEM-069's to admit or refuse by name.
        if (resource_reference_parameter(parameter)) {
            if (std::optional<ResourceRefusal> refused = resource_reference_refusal(function, parameter)) {
                return refused;
            }
            continue;
        }
        if (const auto scalar = resource_scalar(clang_getCursorType(parameter)); !scalar) {
            return refuse(function, "member function '" + name + "', whose parameter '" +
                                        take(clang_getCursorSpelling(parameter)) + "' is " + scalar.error() +
                                        ", is not modeled by the resource program: no contract form states a "
                                        "capability of a member function's parameters past its implicit object");
        }
    }
    return std::nullopt;
}

// Before its parameters: the summary of a non-static member function and its
// pointer parameter `this`. A static one is a function as any other.
ResourceLowering::Done ResourceLowering::prepare_member(CXCursor definition) {
    if (!non_static_member(definition)) {
        return {};
    }
    const std::string name = take(clang_getCursorSpelling(definition));
    auto layout = class_layout(clang_getCursorType(clang_getCursorSemanticParent(definition)));
    if (!layout) {
        return std::unexpected(
            resource_refusal(definition, class_rule_, "the member function '" + name + "' of " + layout.error()));
    }
    if (clang_CXXMethod_isDefaulted(definition) != 0) {
        return std::unexpected(refuse(definition, "the defaulted member function '" + name +
                                                      "' is not lowered as a function of its own by the resource "
                                                      "program"));
    }
    const std::uint32_t leaves = classes_[*layout].leaves;
    Special special;
    special.constructor = false;
    special.member = true;
    special.read_only = clang_CXXMethod_isConst(definition) != 0;
    special.layout = *layout;
    resource::Summary& contract = program_.contract;
    contract.pointer_parameters = 1;
    contract.regions = 1;
    contract.pre.chunks = {object_chunk(leaves, special.read_only, resource::Version{0})};
    contract.pre.provenance = {resource::Provenance{resource::PointerVar{0}, resource::RegionVar{0},
                                                    resource::Generation{0}, resource::integer(0), resource::integer(0),
                                                    resource::integer(leaves), leaves}};
    program_.pointers = 1;
    program_.regions = 1;
    // Version 0 is what the summary takes; a function that is not `const`
    // gives back version 1.
    program_.versions = special.read_only ? 1 : 2;
    special_ = std::move(special);
    return {};
}

// Before a `Return` of a member function: the object `this` designates held
// as its normal outcome gives it back, a share unchanged, or the whole joined
// into one chunk at the summary's version 1.
void ResourceLowering::settle_member() {
    Live* object = self();
    if (object == nullptr || !special_.has_value()) {
        return;
    }
    LiveObject& held = object->object;
    const resource::Version version{special_->read_only ? 0U : 1U};
    held.runs = {LiveRun{0, held.leaves, resource::ObjectState::Initialized, version}};
    held.state = resource::ObjectState::Initialized;
    held.version = version;
}

// Once the body is lowered: the normal outcome. A member function that may
// exit by an exception is refused, as a function with resource clauses is
// (MEM-059).
ResourceLowering::Done ResourceLowering::finish_member(CXCursor definition) {
    if (!special_.has_value()) {
        return std::unexpected(resource_refusal(definition, std::string(kCorrespondence),
                                                "the object this member function works on was not found"));
    }
    if (program_.contract.exceptional.has_value()) {
        return std::unexpected(refuse(
            definition, "a member function that may exit by an exception is not modeled by the resource program"));
    }
    const std::uint32_t leaves = classes_[special_->layout].leaves;
    // What it gives back of its reference parameters follows (MEM-069).
    std::vector<resource::Chunk>& outcome = program_.contract.normal.state.chunks;
    outcome.insert(outcome.begin(),
                   object_chunk(leaves, special_->read_only, resource::Version{special_->read_only ? 0U : 1U}));
    return {};
}

// `s.f(a)`, `p->f(a)`, or `f(a)` and `this->f(a)` in a member of the same
// class: the arguments read, the object's leaves joined into one chunk, then
// one `Call` passing the pointer to the object, whose logical result, fresh,
// is the call's value (MEM-058, MEM-065).
ResourceLowering::Lowered<std::optional<ResourceLowering::Value>> ResourceLowering::lower_member_call(CXCursor call) {
    const CXCursor method = clang_getCursorReferenced(call);
    const std::string name = take(clang_getCursorSpelling(method));
    if (std::optional<ResourceRefusal> refused = resource_member_refusal(method)) {
        refused->location = resource_refusal(call, refused->rule, {}).location;
        return std::unexpected(std::move(*refused));
    }
    const std::vector<CXCursor> parts = operands_of(call);
    const CXCursor access = parts.empty() ? clang_getNullCursor() : without_parentheses(parts.front());
    if (clang_getCursorKind(access) != CXCursor_MemberRefExpr ||
        clang_equalCursors(clang_getCanonicalCursor(clang_getCursorReferenced(access)),
                           clang_getCanonicalCursor(method)) == 0) {
        return std::unexpected(refuse(call, "a call of a member function other than by a member access naming it, "
                                            "through a pointer to member function among them, is not modeled by "
                                            "the resource program"));
    }
    const CXCursor definition = clang_getCursorDefinition(method);
    if (clang_Cursor_isNull(definition) != 0) {
        return std::unexpected(refuse(call, "a call of member function '" + name +
                                                "', which this unit does not define, is not modeled by the resource "
                                                "program"));
    }
    if (clang_Location_isInSystemHeader(clang_getCursorLocation(definition)) != 0) {
        return std::unexpected(refuse(call, "a call of member function '" + name +
                                                "', which a system header defines, is not modeled by the resource "
                                                "program"));
    }
    // A member function reserved to the implementation, or one declared
    // `noreturn`, is not called, as no other function is (MEM-058).
    if (std::optional<std::string> refused =
            resource_callee_refusal("member function '" + name + "'", method, definition)) {
        return std::unexpected(resource_refusal(call, std::string(kCalls), std::move(*refused)));
    }
    const std::string usr = take(clang_getCursorUSR(definition));
    if (usr.empty()) {
        return std::unexpected(resource_refusal(call, std::string(kCorrespondence),
                                                "the member function this call calls could not be identified"));
    }
    if (usr == symbol_) {
        return std::unexpected(refuse(call, "a call of '" + name +
                                                "' from its own body is recursion, which the resource program does "
                                                "not model"));
    }
    auto layout = class_layout(clang_getCursorType(clang_getCursorSemanticParent(definition)));
    if (!layout) {
        return std::unexpected(
            resource_refusal(call, class_rule_, "a call of member function '" + name + "' of " + layout.error()));
    }
    const resource::Summary* summary = summary_of(usr);
    if (summary == nullptr) {
        return std::unexpected(refuse(call, "a call of member function '" + name +
                                                "', whose resource summary the lowering is not given, is not modeled "
                                                "by the resource program"));
    }
    // `this`, then each reference parameter (MEM-069).
    const auto pointers = static_cast<std::uint32_t>(1 + resource_implicit_references(definition).size());
    if (summary->pointer_parameters != pointers || summary->regions != pointers ||
        !summary->logical_parameters.empty() || summary->pre.chunks.size() != pointers ||
        summary->normal.state.chunks.size() != pointers) {
        return std::unexpected(
            resource_refusal(call, std::string(kCorrespondence),
                             "the summary given of member function '" + name + "' is not one MEM-065 derives"));
    }

    const int count = clang_Cursor_getNumArguments(call);
    if (count < 0 || count != clang_Cursor_getNumArguments(definition)) {
        return std::unexpected(
            resource_refusal(call, std::string(kCorrespondence), "the arguments of this call could not be resolved"));
    }
    const CXSourceRange extent = clang_getCursorExtent(call);
    std::vector<Bound> bound;
    for (int index = 0; index < count; ++index) {
        const CXCursor argument = clang_Cursor_getArgument(call, static_cast<unsigned>(index));
        const CXCursor parameter = clang_Cursor_getArgument(definition, static_cast<unsigned>(index));
        if (!within(clang_getCursorExtent(argument), extent)) {
            return std::unexpected(refuse(call, "a call of member function '" + name +
                                                    "' that uses a default argument is not modeled by the resource "
                                                    "program"));
        }
        if (resource_reference_parameter(parameter)) { // MEM-069
            auto reference = reference_argument(argument, parameter);
            if (!reference) {
                return std::unexpected(std::move(reference.error()));
            }
            bound.push_back(*reference);
            continue;
        }
        const auto scalar = resource_scalar(clang_getCursorType(parameter));
        if (!scalar) {
            return std::unexpected(resource_refusal(call, std::string(kCorrespondence),
                                                    "a parameter of member function '" + name +
                                                        "' is not of a type its definition was admitted with"));
        }
        auto value = value_of(argument, 0);
        if (!value) {
            return std::unexpected(std::move(value.error()));
        }
        if (!(value->type == *scalar)) {
            return std::unexpected(resource_refusal(argument, std::string(kCorrespondence),
                                                    "an argument of this call is not of its parameter's type"));
        }
    }
    std::optional<kernel::IntType> result;
    const CXType returned = clang_getCursorResultType(definition);
    if (clang_getCanonicalType(returned).kind != CXType_Void) {
        const auto scalar = resource_scalar(returned);
        if (!scalar) {
            return std::unexpected(refuse(call, "a call of member function '" + name + "', which returns " +
                                                    scalar.error() + ", is not modeled by the resource program"));
        }
        result = *scalar;
    }

    // The object expression is evaluated before the arguments (C++
    // [expr.call]); neither writes, so the order lowered is immaterial.
    auto place = member_base(access, 0);
    if (!place) {
        return std::unexpected(std::move(place.error()));
    }
    if (place->layout != *layout || !place->whole || place->offset != 0 || place->first != 0) {
        return std::unexpected(refuse(call, "a call of member function '" + name +
                                                "' on a member subobject or an array element is not modeled by the "
                                                "resource program"));
    }
    // The summary takes the object as one chunk of all its leaves.
    if (place->object != nullptr) {
        collapse_runs(place->object->object, false);
    }
    const resource::Callee callee{usr, {}};
    auto known = std::ranges::find(program_.callees, callee);
    if (known == program_.callees.end()) {
        program_.callees.push_back(callee);
        known = program_.callees.end() - 1;
    }
    resource::Call node;
    node.callee = static_cast<std::uint32_t>(known - program_.callees.begin());
    node.pointers.push_back(place->pointer);
    for (const Bound& reference : bound) {
        node.pointers.push_back(reference.passed.pointer);
    }
    std::optional<Value> value;
    if (result.has_value()) {
        const resource::LogicalVar target = fresh_logical(*result);
        const resource::LogicalVar saved = fresh_logical(*result);
        node.logical_results.push_back(target);
        node.saved.push_back(saved);
        value = Value{kernel::Term::variable(kernel::VarIndex{target.value}), *result};
    }
    emit(std::move(node), call);
    // The versions and regions the call's instantiation numbers its own
    // from, which no operation and no object of the function has (MEM-019).
    for (std::uint32_t version = 0; version < resource_summary_versions(*summary); ++version) {
        fresh_version();
    }
    program_.regions += summary->regions + summary->fresh_regions;
    // What the outcome gives back: the share taken, unchanged; or the whole
    // object at a version of its own.
    const resource::Chunk& taken = summary->pre.chunks.front();
    const resource::Chunk& back = summary->normal.state.chunks.front();
    if (place->object != nullptr && !(back.version == taken.version)) {
        LiveObject& object = place->object->object;
        const resource::Version version = fresh_version();
        object.state = back.state;
        object.version = version;
        object.runs = {LiveRun{0, object.leaves, back.state, version}};
    }
    after_references(bound);
    return value;
}

} // namespace cppl::clangbridge::detail
