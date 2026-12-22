#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// Reference parameters (SPEC.md 32.10, MEM-069).
//
// An lvalue reference parameter is, for the resource program, a pointer
// parameter that is never null: the call binds it to the object its argument
// designates, and every use of its name is that object ([dcl.ref],
// [dcl.init.ref]). No contract form states a capability of a reference, so its
// summary is derived from its type alone, in one form: a reference to const
// takes a share of the object initialized and gives it back as it was taken;
// any other takes the object initialized and whole and gives it back whole at
// a version of its own. A scalar is one element at a pointer whose offset and
// object bounds are ghosts the caller binds, as `readable(p)` of one object is
// (MEM-059); a class object is all its leaves at offset 0, as the object
// `this` designates is (MEM-065). Whether a caller holds what the summary
// takes, and whether the body keeps to it, is the checker's decision alone.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

constexpr std::string_view kCorrespondence = "MEM-047";
constexpr std::string_view kReferences = "MEM-069";
constexpr unsigned kMaxScanDepth = 256;
constexpr std::size_t kMaxScanCursors = 1U << 16U;

const kernel::Type kZ{kernel::kMathInteger};

ResourceRefusal refuse(CXCursor at, std::string message) {
    return resource_refusal(at, std::string(kReferences), std::move(message));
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

// Whether `added` is `type` with qualifiers added, and not `type` itself: a
// qualification adjustment, which no read and no temporary makes.
bool adds_qualifiers(CXType added, CXType type) {
    const CXType to = clang_getCanonicalType(added);
    const CXType from = clang_getCanonicalType(type);
    return clang_equalTypes(clang_getUnqualifiedType(to), clang_getUnqualifiedType(from)) != 0 &&
           clang_equalTypes(to, from) == 0 &&
           (clang_isConstQualifiedType(from) == 0 || clang_isConstQualifiedType(to) != 0);
}

// An argument without parentheses and without a conversion that only adds
// qualifiers to the lvalue it converts: what a reference binds to directly
// ([dcl.init.ref]).
CXCursor binding_of(CXCursor argument) {
    CXCursor bound = without_parentheses(argument);
    if (clang_getCursorKind(bound) == CXCursor_UnexposedExpr) {
        const std::vector<CXCursor> inner = operands_of(bound);
        if (inner.size() == 1 && adds_qualifiers(clang_getCursorType(bound), clang_getCursorType(inner.front()))) {
            bound = without_parentheses(inner.front());
        }
    }
    return bound;
}

// Whether a reference binds `argument` to an object an lvalue designates: a
// named variable or parameter, a member access, a subscript, or `*p`. Any
// other argument of a reference parameter is a temporary the call
// materializes ([class.temporary]), or a call, which MEM-058 refuses as an
// argument.
bool designates_object(CXCursor argument) {
    const CXCursor bound = binding_of(argument);
    switch (clang_getCursorKind(bound)) {
        case CXCursor_DeclRefExpr: {
            const CXCursorKind named = clang_getCursorKind(clang_getCursorReferenced(bound));
            return named == CXCursor_VarDecl || named == CXCursor_ParmDecl;
        }
        case CXCursor_MemberRefExpr:
        case CXCursor_ArraySubscriptExpr:
            return true;
        case CXCursor_UnaryOperator:
            return clang_getCursorUnaryOperatorKind(bound) == CXUnaryOperator_Deref;
        default:
            return false;
    }
}

// The refusal of a temporary materialized for the reference parameter
// `parameter`.
ResourceRefusal temporary(CXCursor argument, CXCursor parameter) {
    return refuse(argument, "an argument for reference parameter '" + take(clang_getCursorSpelling(parameter)) +
                                "' that is a temporary the call materializes ([class.temporary]) is not modeled by "
                                "the resource program: the object it binds to lives to the end of the "
                                "full-expression");
}

// The first argument within `cursor` that a call binds a reference parameter
// to and that is a temporary the call materializes; none where there is
// none. A call as an argument is refused as MEM-058 states.
std::optional<ResourceRefusal> temporary_in(CXCursor cursor, unsigned depth, std::size_t& remaining) {
    if (depth > kMaxScanDepth || remaining == 0) {
        return std::nullopt;
    }
    --remaining;
    if (clang_getCursorKind(cursor) == CXCursor_CallExpr) {
        const CXCursor callee = clang_getCursorReferenced(cursor);
        const int arguments = clang_Cursor_getNumArguments(cursor);
        const int parameters = clang_Cursor_isNull(callee) != 0 ? -1 : clang_Cursor_getNumArguments(callee);
        for (int index = 0; index < std::min(arguments, parameters); ++index) {
            const CXCursor parameter = clang_Cursor_getArgument(callee, static_cast<unsigned>(index));
            const CXCursor argument = clang_Cursor_getArgument(cursor, static_cast<unsigned>(index));
            if (resource_reference_parameter(parameter) && !designates_object(argument) &&
                clang_getCursorKind(binding_of(argument)) != CXCursor_CallExpr) {
                return temporary(argument, parameter);
            }
        }
    }
    for (const CXCursor child : children_of(cursor)) {
        if (auto found = temporary_in(child, depth + 1, remaining)) {
            return found;
        }
    }
    return std::nullopt;
}

kernel::Term variable(std::size_t index) {
    return kernel::Term::variable(kernel::VarIndex{static_cast<std::uint32_t>(index)});
}

void summarize(LiveObject& object) {
    object.state = resource::ObjectState::Initialized;
    for (const LiveRun& run : object.runs) {
        object.state = std::min(object.state, run.state);
    }
    object.version = object.runs.front().version;
}

// The runs of `object` cut so that leaf `leaf` is a run of its own, each
// piece at the state and version of the run it was cut from (MEM-018).
void isolate_leaf(LiveObject& object, std::uint32_t leaf) {
    std::vector<LiveRun> cut;
    for (const LiveRun& run : object.runs) {
        if (leaf < run.lo || leaf >= run.hi) {
            cut.push_back(run);
            continue;
        }
        if (run.lo < leaf) {
            cut.push_back(LiveRun{run.lo, leaf, run.state, run.version});
        }
        cut.push_back(LiveRun{leaf, leaf + 1, run.state, run.version});
        if (leaf + 1 < run.hi) {
            cut.push_back(LiveRun{leaf + 1, run.hi, run.state, run.version});
        }
    }
    object.runs = std::move(cut);
}

} // namespace

bool resource_reference_parameter(CXCursor parameter) {
    const CXTypeKind kind = clang_getCanonicalType(clang_getCursorType(parameter)).kind;
    return kind == CXType_LValueReference || kind == CXType_RValueReference;
}

std::optional<ResourceRefusal> resource_reference_refusal(CXCursor function, CXCursor parameter) {
    const CXType declared = clang_getCanonicalType(clang_getCursorType(parameter));
    const std::string name = take(clang_getCursorSpelling(parameter));
    const std::string spelled = take(clang_getTypeSpelling(clang_getCursorType(parameter)));
    const std::string of = "parameter '" + name + "' of '" + take(clang_getCursorSpelling(function)) + "'";
    if (declared.kind == CXType_RValueReference) {
        return refuse(parameter, of + ", an rvalue reference of type '" + spelled +
                                     "', is not modeled by the resource program: only an lvalue reference to a "
                                     "scalar or a class object");
    }
    if (declared.kind != CXType_LValueReference) {
        return std::nullopt;
    }
    const CXType referent = clang_getCanonicalType(clang_getPointeeType(declared));
    std::string what;
    switch (referent.kind) {
        case CXType_ConstantArray:
        case CXType_IncompleteArray:
        case CXType_VariableArray:
        case CXType_DependentSizedArray:
            what = "a reference to an array";
            break;
        case CXType_Pointer:
        case CXType_MemberPointer:
        case CXType_BlockPointer:
            what = "a reference to a pointer";
            break;
        case CXType_FunctionProto:
        case CXType_FunctionNoProto:
            what = "a reference to a function";
            break;
        default:
            break;
    }
    if (what.empty() && clang_isVolatileQualifiedType(referent) != 0) {
        what = "a reference to a volatile object";
    }
    if (what.empty()) {
        const auto scalar = resource_scalar(referent);
        if (scalar || resource_names_class(referent)) {
            return std::nullopt;
        }
        what = "a reference to " + scalar.error();
    }
    return refuse(parameter, of + ", " + what + " of type '" + spelled + "', is not modeled by the resource program");
}

std::optional<ResourceRefusal> resource_reference_result(CXCursor definition) {
    const CXType result = clang_getCursorResultType(definition);
    const CXTypeKind kind = clang_getCanonicalType(result).kind;
    if (kind != CXType_LValueReference && kind != CXType_RValueReference) {
        return std::nullopt;
    }
    return refuse(definition, "a function returning a reference of type '" + take(clang_getTypeSpelling(result)) +
                                  "' is not modeled by the resource program: the reference returned would be "
                                  "provenance leaving through the result, which a summary states only of a "
                                  "returned pointer");
}

std::vector<ImplicitReference> resource_implicit_references(CXCursor definition) {
    std::vector<ImplicitReference> references;
    const int count = clang_Cursor_getNumArguments(definition);
    for (int index = 0; index < count; ++index) {
        const CXCursor parameter = clang_Cursor_getArgument(definition, static_cast<unsigned>(index));
        const CXType declared = clang_getCanonicalType(clang_getCursorType(parameter));
        if (declared.kind != CXType_LValueReference) {
            continue;
        }
        const CXType referent = clang_getPointeeType(declared);
        references.push_back(
            ImplicitReference{clang_isConstQualifiedType(referent) != 0, !resource_scalar(referent).has_value()});
    }
    return references;
}

// Before every other parameter: a temporary bound to a reference parameter
// anywhere in the body is refused by name; then each reference parameter is
// the summary's pointer parameter after those it has, designating a region of
// its own, and the object it designates is held as the summary takes it, no
// scope of the function ending it. Its ghosts are the function's first
// logical variables, and its versions follow `this`'s (MEM-069).
ResourceLowering::Done ResourceLowering::lower_reference_parameters(CXCursor definition) {
    std::size_t remaining = kMaxScanCursors;
    if (std::optional<ResourceRefusal> found = temporary_in(definition, 0, remaining)) {
        return std::unexpected(std::move(*found));
    }
    std::vector<CXCursor> references;
    bool pointers = false;
    const int count = clang_Cursor_getNumArguments(definition);
    for (int index = 0; index < count; ++index) {
        const CXCursor parameter = clang_Cursor_getArgument(definition, static_cast<unsigned>(index));
        if (resource_reference_parameter(parameter)) {
            references.push_back(parameter);
        } else if (clang_getCanonicalType(clang_getCursorType(parameter)).kind == CXType_Pointer) {
            pointers = true;
        }
    }
    if (references.empty()) {
        return {};
    }
    const std::string function = take(clang_getCursorSpelling(definition));
    const CXCursorKind kind = clang_getCursorKind(definition);
    if (kind == CXCursor_Constructor || kind == CXCursor_Destructor) {
        return std::unexpected(refuse(definition, "constructor '" + function + "', whose parameter '" +
                                                      take(clang_getCursorSpelling(references.front())) +
                                                      "' is a reference, is not modeled by the resource program"));
    }
    if (pointers) {
        return std::unexpected(refuse(definition, "function '" + function +
                                                      "', with both a reference parameter and a pointer parameter, "
                                                      "is not modeled by the resource program"));
    }
    resource::Summary& contract = program_.contract;
    if (program_.pointers != contract.pointer_parameters || program_.regions != contract.regions ||
        !program_.logical.empty() || !contract.logical_parameters.empty() || !contract.ghost_parameters.empty()) {
        return std::unexpected(resource_refusal(definition, std::string(kCorrespondence),
                                                "the parameters of this function could not be numbered"));
    }

    struct Shape {
        CXCursor parameter = clang_getNullCursor();
        std::string name;
        bool shared = false;
        std::optional<kernel::IntType> scalar;
        std::optional<std::size_t> layout;
        std::uint32_t leaves = 1;
    };
    std::vector<Shape> shapes;
    for (const CXCursor parameter : references) {
        if (std::optional<ResourceRefusal> refused = resource_reference_refusal(definition, parameter)) {
            return std::unexpected(std::move(*refused));
        }
        Shape shape;
        shape.parameter = parameter;
        shape.name = take(clang_getCursorSpelling(parameter));
        const CXType referent = clang_getPointeeType(clang_getCanonicalType(clang_getCursorType(parameter)));
        shape.shared = clang_isConstQualifiedType(referent) != 0;
        if (const auto scalar = resource_scalar(referent)) {
            shape.scalar = *scalar;
        } else {
            auto layout = class_layout(clang_getUnqualifiedType(clang_getCanonicalType(referent)));
            if (!layout) {
                return std::unexpected(resource_refusal(
                    parameter, class_rule_, "parameter '" + shape.name + "' is a reference to " + layout.error()));
            }
            shape.layout = *layout;
            shape.leaves = classes_[*layout].leaves;
        }
        shapes.push_back(std::move(shape));
    }

    const std::uint32_t first_pointer = contract.pointer_parameters;
    const std::uint32_t first_region = contract.regions;
    std::vector<resource::Chunk> taken;
    for (std::size_t index = 0; index < shapes.size(); ++index) {
        const Shape& shape = shapes[index];
        const resource::PointerVar pointer{first_pointer + static_cast<std::uint32_t>(index)};
        const resource::RegionVar region{first_region + static_cast<std::uint32_t>(index)};
        resource::Provenance designated{pointer,
                                        region,
                                        resource::Generation{0},
                                        resource::integer(0),
                                        resource::integer(0),
                                        resource::integer(shape.leaves),
                                        shape.leaves};
        resource::Footprint footprint{region, resource::Generation{0}, resource::integer(0),
                                      resource::integer(shape.leaves)};
        if (!shape.layout.has_value()) {
            // The ghosts of its offset and of the bounds of the object its
            // pointer designates; it takes the one element at the offset, as
            // `readable(p)` does, which lies within the object (MEM-013,
            // MEM-059).
            const std::size_t ghost = contract.ghost_parameters.size();
            for (std::size_t each = 0; each < 3; ++each) {
                contract.ghost_parameters.push_back(kZ);
                program_.logical.push_back(kZ);
            }
            designated.offset = variable(ghost);
            designated.object_lo = variable(ghost + 1);
            designated.object_hi = variable(ghost + 2);
            footprint.lo = designated.offset;
            footprint.hi = resource::plus(designated.offset, resource::integer(1));
            contract.preconditions.push_back(resource::at_most(designated.object_lo, designated.offset));
            contract.preconditions.push_back(
                resource::at_most(resource::plus(designated.offset, resource::integer(1)), designated.object_hi));
        }
        contract.pre.provenance.push_back(designated);
        taken.push_back(resource::Chunk{footprint,
                                        shape.shared ? resource::Fraction{1, 1} : resource::Fraction::whole(),
                                        resource::ObjectState::Initialized, fresh_version()});
        contract.pre.chunks.push_back(taken.back());
    }
    for (std::size_t index = 0; index < shapes.size(); ++index) {
        resource::Chunk back = taken[index];
        if (!shapes[index].shared) {
            back.version = fresh_version();
        }
        contract.normal.state.chunks.push_back(back);
    }
    const auto added = static_cast<std::uint32_t>(shapes.size());
    contract.pointer_parameters += added;
    contract.regions += added;
    program_.pointers += added;
    program_.regions += added;

    for (std::size_t index = 0; index < shapes.size(); ++index) {
        const Shape& shape = shapes[index];
        const resource::PointerVar pointer{first_pointer + static_cast<std::uint32_t>(index)};
        Live alias;
        alias.declaration = shape.parameter;
        alias.type = shape.scalar.value_or(kernel::IntType{});
        alias.layout = shape.layout;
        alias.naming = Naming::Reference;
        alias.object.name = shape.name;
        alias.alias = pointer;
        alias.designates = taken[index].footprint.region;
        state_.live.push_back(alias);
        Live object;
        object.type = alias.type;
        object.layout = shape.layout;
        object.storage = resource::StorageKind::Caller;
        object.object.name = shape.name;
        object.object.storage = pointer;
        object.object.pointer = pointer;
        object.object.region = taken[index].footprint.region;
        object.object.state = resource::ObjectState::Initialized;
        object.object.version = taken[index].version;
        if (shape.layout.has_value()) {
            object.object.leaves = shape.leaves;
            object.object.runs = {LiveRun{0, shape.leaves, resource::ObjectState::Initialized, taken[index].version}};
        }
        state_.unscoped.push_back(std::move(object));
    }
    // Each exit holds what the normal outcome gives back (MEM-059).
    own_ = &program_.contract;
    return {};
}

// A reference argument: the object an lvalue designates, which the call
// passes by its pointer. A binding through a pointer or a reference owes that
// an object is there (MEM-055); a class object's leaves are joined into the
// one chunk the summary takes, and an element's or a member's leaf becomes a
// run of its own (MEM-057, MEM-066).
ResourceLowering::Lowered<ResourceLowering::Bound> ResourceLowering::reference_argument(CXCursor argument,
                                                                                        CXCursor parameter) {
    if (std::optional<ResourceRefusal> refused =
            resource_reference_refusal(clang_getCursorSemanticParent(parameter), parameter)) {
        refused->location = resource_refusal(argument, refused->rule, {}).location;
        return std::unexpected(std::move(*refused));
    }
    if (!designates_object(argument)) {
        if (clang_getCursorKind(binding_of(argument)) == CXCursor_CallExpr) {
            return std::unexpected(resource_call_inside(binding_of(argument)));
        }
        return std::unexpected(temporary(argument, parameter));
    }
    const std::string name = take(clang_getCursorSpelling(parameter));
    const CXType referent = clang_getPointeeType(clang_getCanonicalType(clang_getCursorType(parameter)));
    const bool exclusive = clang_isConstQualifiedType(referent) == 0;
    const CXCursor bound = binding_of(argument);
    const auto scalar = resource_scalar(referent);
    if (!scalar) {
        auto layout = class_layout(clang_getUnqualifiedType(clang_getCanonicalType(referent)));
        if (!layout) {
            return std::unexpected(resource_refusal(
                argument, class_rule_, "an argument for reference parameter '" + name + "' of " + layout.error()));
        }
        auto place = object_place(bound, 0);
        if (!place) {
            return std::unexpected(std::move(place.error()));
        }
        if (place->layout != *layout || !place->whole || place->offset != 0 || place->first != 0) {
            return std::unexpected(refuse(argument, "a member subobject or an array element of class type bound to "
                                                    "reference parameter '" +
                                                        name + "' is not modeled by the resource program"));
        }
        if (place->object != nullptr) {
            collapse_runs(place->object->object, false);
        }
        return Bound{Passed{place->pointer, place->region}, std::nullopt, exclusive};
    }
    auto place = place_of(bound, 0);
    if (!place) {
        return std::unexpected(std::move(place.error()));
    }
    if (!(place->type == *scalar)) {
        return std::unexpected(
            resource_refusal(argument, std::string(kCorrespondence),
                             "the object bound to reference parameter '" + name + "' is not of its type"));
    }
    // The summary takes the one element the pointer designates: a scalar
    // member's leaf or an array's element at a literal index, a run of its own.
    std::optional<std::uint32_t> leaf;
    if (place->object != nullptr && !place->object->object.runs.empty()) {
        LiveObject& object = place->object->object;
        const auto index = resource::integer_value(place->element.value_or(resource::integer(0)));
        if (place->object->layout.has_value() && !place->member) {
            return std::unexpected(refuse(argument, "an element of an array member, or a member reached through "
                                                    "a pointer, bound to reference parameter '" +
                                                        name + "' is not modeled by the resource program"));
        }
        if (!index.has_value() || *index < 0 || *index >= kernel::Wide{object.leaves}) {
            return std::unexpected(refuse(argument, "an element at an index that is not a literal within its array, "
                                                    "bound to reference parameter '" +
                                                        name + "', is not modeled by the resource program"));
        }
        leaf = static_cast<std::uint32_t>(*index);
        isolate_leaf(object, *leaf);
        summarize(object);
    }
    owe_designated(*place, bound, argument);
    return Bound{Passed{place->pointer, place->region}, leaf, exclusive};
}

// After a call: the object of each `T&` argument is initialized at a fresh
// version, its leaf alone where an element or member was bound; that of each
// `const T&` argument is as it was (MEM-069).
void ResourceLowering::after_references(const std::vector<Bound>& bound) {
    for (const Bound& each : bound) {
        if (!each.exclusive || !each.passed.region.has_value()) {
            continue;
        }
        Live* object = place_through(each.passed.pointer, each.passed.region, kernel::IntType{}).object;
        if (object == nullptr) {
            continue;
        }
        LiveObject& held = object->object;
        const resource::Version version = fresh_version();
        if (held.runs.empty()) {
            held.state = resource::ObjectState::Initialized;
            held.version = version;
            continue;
        }
        if (!each.leaf.has_value()) {
            held.runs = {LiveRun{0, held.leaves, resource::ObjectState::Initialized, version}};
        }
        for (LiveRun& run : held.runs) {
            if (each.leaf.has_value() && run.lo == *each.leaf && run.hi == *each.leaf + 1) {
                run.state = resource::ObjectState::Initialized;
                run.version = version;
            }
        }
        // The producer joins the element given back with the rest of its run
        // at the version planned for the object's first run, which no chunk
        // may hold then: that run, where it is another, gets a version of its
        // own too, its contents no longer named (MEM-018, MEM-062).
        if (each.leaf.has_value() && held.runs.front().lo != *each.leaf) {
            held.runs.front().version = fresh_version();
        }
        summarize(held);
    }
}

} // namespace cppl::clangbridge::detail
