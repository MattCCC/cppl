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

// Constructors and destructors (SPEC.md 32.10, MEM-067).
//
// A user-provided constructor or destructor of a class MEM-066 lays out is
// lowered as a function of its own whose first pointer parameter is `this`.
// Its summary is derived here from the class and from its body, never stated:
// a constructor takes the object's storage with no object alive in it and
// begins the object's leaves on entry, its mem-initializers and default member
// initializers writing the members in declaration order, and gives back each
// leaf at the state its body leaves it in on every return; a destructor takes
// the object alive and initialized, and ends it after its body. A local object
// of such a class is constructed by one `Call` of its constructor and
// destroyed by one of its destructor where its scope ends. Whether the object
// is alive where it is destroyed, and whether a member is initialized where it
// is read, is the checker's to decide.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

constexpr std::string_view kCorrespondence = "MEM-047";
constexpr std::string_view kCalls = "MEM-058";
constexpr std::string_view kSpecial = "MEM-067";

ResourceRefusal refuse(CXCursor at, std::string message) {
    return resource_refusal(at, std::string(kSpecial), std::move(message));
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

// Whether `inner` is written within `outer`: an argument a call spells, and
// not a default argument spelled at the callee's declaration.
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

// A chunk of region 0 of a summary, the object `this` designates: leaves
// `[lo, hi)` held whole.
resource::Chunk object_chunk(std::uint32_t lo, std::uint32_t hi, resource::Generation generation,
                             resource::ObjectState state, resource::Version version) {
    return resource::Chunk{
        resource::Footprint{resource::RegionVar{0}, generation, resource::integer(lo), resource::integer(hi)},
        resource::Fraction::whole(), state, version};
}

// The runs of leaves of one state, each at a version of the summary's own
// from 1 on, version 0 being what the constructor takes.
std::vector<LiveRun> runs_of(const std::vector<resource::ObjectState>& leaves) {
    std::vector<LiveRun> runs;
    for (std::uint32_t leaf = 0; leaf < leaves.size(); ++leaf) {
        if (!runs.empty() && runs.back().state == leaves[leaf]) {
            runs.back().hi = leaf + 1;
            continue;
        }
        runs.push_back(
            LiveRun{leaf, leaf + 1, leaves[leaf], resource::Version{static_cast<std::uint32_t>(runs.size()) + 1}});
    }
    return runs;
}

// Whether a member's declaration has a default member initializer: `=` or a
// brace after its name, since an array member's bound is an expression of the
// declaration too.
bool has_initializer(CXCursor field) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(field);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(field), &tokens, &count);
    bool found = false;
    for (unsigned index = 0; index < count; ++index) {
        const std::string spelled = take(clang_getTokenSpelling(unit, tokens[index]));
        found = found || spelled == "=" || spelled == "{";
    }
    if (tokens != nullptr) {
        clang_disposeTokens(unit, tokens, count);
    }
    return found;
}

// Whether a constructor is user-provided: not defaulted or deleted where it
// is first declared (C++ [dcl.fct.def.default]). A call names the
// declaration Clang found, which may be a later one defaulting it.
bool user_provided(CXCursor constructor) {
    const CXCursor first = clang_getCanonicalCursor(constructor);
    return clang_CXXMethod_isDefaulted(first) == 0 && clang_CXXMethod_isDeleted(first) == 0;
}

std::string member_name(bool constructor) {
    return constructor ? "constructor" : "destructor";
}

} // namespace

bool resource_special_member(CXCursor definition) {
    const CXCursorKind kind = clang_getCursorKind(definition);
    return kind == CXCursor_Constructor || kind == CXCursor_Destructor;
}

bool resource_defaulted_special(CXCursor definition) {
    return resource_special_member(definition) && clang_CXXMethod_isDefaulted(definition) != 0 &&
           clang_isCursorDefinition(definition) != 0;
}

// The object `this` designates, in a constructor or destructor once its
// parameters are lowered.
ResourceLowering::Live* ResourceLowering::self() {
    if (!special_.has_value() || state_.live.empty()) {
        return nullptr;
    }
    Live& first = state_.live.front();
    if (first.storage != resource::StorageKind::Caller || !first.layout.has_value()) {
        return nullptr;
    }
    return &first;
}

// Before its parameters: the summary of a constructor or destructor, its
// pointer parameter `this` and its region. A constructor is lowered once as a
// probe first, which gives the state each leaf is in at every return.
ResourceLowering::Done ResourceLowering::prepare_special(CXCursor definition) {
    if (clang_getCursorKind(definition) == CXCursor_CXXMethod) {
        return prepare_member(definition); // MEM-065
    }
    if (!resource_special_member(definition)) {
        return {};
    }
    const bool constructor = clang_getCursorKind(definition) == CXCursor_Constructor;
    const std::string what = member_name(constructor);
    auto layout = class_layout(clang_getCursorType(clang_getCursorSemanticParent(definition)));
    if (!layout) {
        return std::unexpected(resource_refusal(definition, class_rule_, "the " + what + " of " + layout.error()));
    }
    // A constructor or destructor defaulted where it is first declared is
    // not user-provided, and its class's objects are MEM-066's; one defaulted
    // where it is defined after is, and is lowered as the implicit definition
    // it has (C++ [dcl.fct.def.default], [class.default.ctor], [class.dtor]).
    if (!classes_[*layout].special) {
        return std::unexpected(refuse(definition, "a defaulted " + what +
                                                      " is not lowered as a function of its own by the resource "
                                                      "program"));
    }
    if (constructor && (clang_CXXConstructor_isCopyConstructor(definition) != 0 ||
                        clang_CXXConstructor_isMoveConstructor(definition) != 0)) {
        return std::unexpected(refuse(definition, "a copy or move constructor is not modeled by the resource program"));
    }
    const std::uint32_t leaves = classes_[*layout].leaves;
    Special special;
    special.constructor = constructor;
    special.layout = *layout;
    if (special_.has_value() && special_->probe) {
        special = *special_;
        special.layout = *layout;
    } else if (constructor) {
        ResourceLowering probe(symbol_, prefix_);
        probe.use_summaries(summaries_);
        Special probing = special;
        probing.probe = true;
        probe.special_ = probing;
        auto lowered = probe.lower(definition);
        if (!lowered) {
            return std::unexpected(std::move(lowered.error()));
        }
        const Special probed = probe.special_.value_or(probing);
        special.outcome =
            runs_of(probed.returned ? probed.leaves
                                    : std::vector<resource::ObjectState>(leaves, resource::ObjectState::Indeterminate));
    }
    resource::Summary& contract = program_.contract;
    contract.pointer_parameters = 1;
    contract.regions = 1;
    contract.pre.chunks = {object_chunk(
        0, leaves, resource::Generation{0},
        constructor ? resource::ObjectState::Absent : resource::ObjectState::Initialized, resource::Version{0})};
    contract.pre.provenance = {resource::Provenance{resource::PointerVar{0}, resource::RegionVar{0},
                                                    resource::Generation{0}, resource::integer(0), resource::integer(0),
                                                    resource::integer(leaves), leaves}};
    program_.pointers = 1;
    program_.regions = 1;
    // Version 0 is what the summary takes; a constructor's outcome runs, or
    // a destructor's ended storage, are the versions after it.
    if (!constructor) {
        program_.versions = 2;
    } else if (special.probe) {
        program_.versions = 1 + leaves;
    } else {
        program_.versions = 1 + static_cast<std::uint32_t>(special.outcome.size());
    }
    special_ = std::move(special);
    return {};
}

// After its parameters: the object `this` designates, outside every scope. A
// constructor begins its leaves indeterminate, then initializes its members
// in declaration order (C++ [class.base.init]).
ResourceLowering::Done ResourceLowering::open_special(CXCursor definition) {
    if (!special_.has_value()) {
        return {};
    }
    const std::size_t layout = special_->layout;
    const std::uint32_t leaves = classes_[layout].leaves;
    Live object;
    object.declaration = definition;
    object.layout = layout;
    object.storage = resource::StorageKind::Caller;
    object.object.name = "*this";
    object.object.storage = resource::PointerVar{0};
    object.object.region = resource::RegionVar{0};
    object.object.leaves = leaves;
    if (!special_->constructor) {
        object.object.pointer = resource::PointerVar{0};
        object.object.state = resource::ObjectState::Initialized;
        object.object.version = resource::Version{0};
        object.object.runs = {LiveRun{0, leaves, resource::ObjectState::Initialized, resource::Version{0}}};
        state_.live.insert(state_.live.begin(), std::move(object));
        for (std::size_t& scope : state_.scopes) {
            ++scope;
        }
        return {};
    }
    const resource::PointerVar begun{program_.pointers++};
    const resource::Version version = fresh_version();
    emit(resource::Begin{begun, resource::PointerVar{0}, leaves, leaves, resource::ObjectState::Indeterminate, version},
         definition);
    object.object.pointer = begun;
    object.object.state = resource::ObjectState::Indeterminate;
    object.object.version = version;
    object.object.runs = {LiveRun{0, leaves, resource::ObjectState::Indeterminate, version}};
    state_.live.insert(state_.live.begin(), std::move(object));
    for (std::size_t& scope : state_.scopes) {
        ++scope;
    }

    // The mem-initializers: a member named, then its initializer where one is
    // written; `()` writes none. An initializer no member names delegates to
    // another constructor (a base class is refused with the class).
    std::vector<std::pair<CXCursor, std::optional<CXCursor>>> written;
    const std::vector<CXCursor> parts = children_of(definition);
    for (std::size_t index = 0; index < parts.size(); ++index) {
        const CXCursor part = parts[index];
        const CXCursorKind kind = clang_getCursorKind(part);
        if (kind == CXCursor_MemberRef) {
            std::optional<CXCursor> initializer;
            if (index + 1 < parts.size() && clang_isExpression(clang_getCursorKind(parts[index + 1])) != 0) {
                initializer = parts[++index];
            }
            written.emplace_back(clang_getCursorReferenced(part), initializer);
        } else if (clang_isExpression(kind) != 0) {
            return std::unexpected(refuse(part, "a delegating constructor is not modeled by the resource program"));
        }
    }
    const std::vector<ClassField> fields = classes_[layout].fields;
    for (const ClassField& field : fields) {
        const auto named = std::ranges::find_if(
            written, [&](const auto& entry) { return clang_equalCursors(entry.first, field.declaration) != 0; });
        if (named != written.end()) {
            if (Done made = initialize_member(field, named->second, named->second.value_or(definition)); !made) {
                return made;
            }
            continue;
        }
        // A default member initializer, the last expression of the
        // member's declaration (C++ [class.base.init]/9).
        std::optional<CXCursor> initializer;
        for (const CXCursor part : children_of(field.declaration)) {
            if (clang_isExpression(clang_getCursorKind(part)) != 0) {
                initializer = part;
            }
        }
        if (has_initializer(field.declaration) && initializer.has_value()) {
            if (Done made = initialize_member(field, initializer, *initializer); !made) {
                return made;
            }
        }
        // A member neither names is default-initialized: indeterminate.
    }
    return {};
}

// One member of the object `this` designates initialized from `initializer`,
// or value-initialized where there is none (C++ [dcl.init]).
ResourceLowering::Done ResourceLowering::initialize_member(const ClassField& field, std::optional<CXCursor> initializer,
                                                           CXCursor at) {
    Live* object = self();
    if (object == nullptr || !special_.has_value()) {
        return std::unexpected(
            resource_refusal(at, std::string(kCorrespondence), "the object a constructor makes was not found"));
    }
    const ObjectPlace whole{object->object.pointer, object->object.region, object, special_->layout, 0, 0, true};
    std::vector<CXCursor> values;
    if (initializer.has_value()) {
        const CXCursor written = without_parentheses(*initializer);
        const CXCursor constructor = clang_getCursorReferenced(written);
        // `m()` of a member of trivial class type value-initializes it by
        // its trivial default constructor: every leaf zero.
        const bool valued = clang_getCursorKind(written) == CXCursor_CallExpr &&
                            clang_getCursorKind(constructor) == CXCursor_Constructor &&
                            clang_CXXConstructor_isDefaultConstructor(constructor) != 0 &&
                            clang_CXXMethod_isDefaulted(constructor) != 0 && operands_of(written).empty() &&
                            field.layout.has_value();
        if (valued) {
            values.clear();
        } else if (clang_getCursorKind(written) == CXCursor_InitListExpr) {
            values = operands_of(written);
        } else if (field.extent == 0 && !field.layout.has_value()) {
            values = {written};
        } else {
            return std::unexpected(refuse(written, "member '" + field.name +
                                                       "', an array or a class object, initialized other than by "
                                                       "'()', '{}' or a braced list of its elements is not modeled "
                                                       "by the resource program"));
        }
    }
    const std::uint32_t extent = field.extent != 0 ? field.extent : 1;
    if (values.size() > extent || (field.layout.has_value() && !values.empty())) {
        return std::unexpected(refuse(at, "the initializer of member '" + field.name +
                                              "' is not modeled by the resource program: a member of class type is "
                                              "initialized by '()' or '{}' only, and a scalar by one value"));
    }
    for (std::uint32_t leaf = 0; leaf < field.leaves; ++leaf) {
        const kernel::IntType type = classes_[whole.layout].leaf_types[field.offset + leaf];
        Value value{kernel::Term::literal(type, 0), type};
        if (leaf < values.size()) {
            auto computed =
                values.size() == 1 && field.extent == 0 ? top_value(values[leaf]) : value_of(values[leaf], 0);
            if (!computed) {
                return std::unexpected(std::move(computed.error()));
            }
            if (!(computed->type == type)) {
                return std::unexpected(
                    resource_refusal(values[leaf], std::string(kCorrespondence),
                                     "an initializer of member '" + field.name + "' is not of its type"));
            }
            value = std::move(*computed);
        }
        object = self();
        const ObjectPlace current{object->object.pointer, object->object.region, object, whole.layout, 0, 0, true};
        if (Done done = write_place(leaf_place(current, field.offset + leaf, at), at, value); !done) {
            return done;
        }
    }
    return {};
}

// Before a `Return` of a constructor or destructor. A probe meets the state of
// each leaf over the returns; a constructor holds its outcome's runs, at the
// summary's versions; a destructor ends the object (C++ [class.dtor]).
void ResourceLowering::settle_special(CXCursor at) {
    Live* object = self();
    if (object == nullptr || !special_.has_value()) {
        return;
    }
    Special& special = *special_;
    if (special.member) {
        settle_member(); // MEM-065
        return;
    }
    LiveObject& held = object->object;
    if (special.constructor) {
        if (special.probe) {
            if (!special.returned) {
                special.leaves.assign(held.leaves, resource::ObjectState::Initialized);
                special.returned = true;
            }
            for (const LiveRun& run : held.runs) {
                for (std::uint32_t leaf = run.lo; leaf < run.hi && leaf < held.leaves; ++leaf) {
                    special.leaves[leaf] = std::min(special.leaves[leaf], run.state);
                }
            }
            return;
        }
        held.runs = special.outcome;
        held.state = resource::ObjectState::Initialized;
        for (const LiveRun& run : held.runs) {
            held.state = std::min(held.state, run.state);
        }
        held.version = held.runs.front().version;
        return;
    }
    collapse_runs(held, false);
    emit(resource::End{held.pointer, held.leaves, resource::Version{1}}, at);
    Live* ended = self();
    ended->object.state = resource::ObjectState::Absent;
    ended->object.version = resource::Version{1};
    ended->object.runs = {LiveRun{0, ended->object.leaves, resource::ObjectState::Absent, resource::Version{1}}};
}

// Once the body is lowered: the normal outcome of the summary. A constructor
// or destructor that may exit by an exception is refused (C++ [except.ctor]).
ResourceLowering::Done ResourceLowering::finish_special(CXCursor definition) {
    if (!special_.has_value()) {
        return {};
    }
    if (special_->member) {
        return finish_member(definition); // MEM-065
    }
    if (program_.contract.exceptional.has_value()) {
        return std::unexpected(refuse(definition, "a " + member_name(special_->constructor) +
                                                      " that may exit by an exception is not modeled by the "
                                                      "resource program"));
    }
    const std::uint32_t leaves = classes_[special_->layout].leaves;
    resource::ResourceState& outcome = program_.contract.normal.state;
    outcome.chunks.clear();
    if (!special_->constructor) {
        outcome.chunks.push_back(
            object_chunk(0, leaves, resource::Generation{1}, resource::ObjectState::Absent, resource::Version{1}));
        return {};
    }
    for (const LiveRun& run : special_->outcome) {
        outcome.chunks.push_back(object_chunk(run.lo, run.hi, resource::Generation{0}, run.state, run.version));
    }
    return {};
}

// The summary a call of a constructor or destructor is checked against: the
// one its own certificate states, given by its USR.
ResourceLowering::Lowered<const resource::Summary*> ResourceLowering::special_summary(CXCursor member, CXCursor at) {
    const std::string usr = take(clang_getCursorUSR(member));
    if (usr.empty()) {
        return std::unexpected(resource_refusal(at, std::string(kCorrespondence),
                                                "the constructor or destructor called here could not be identified"));
    }
    if (usr == symbol_) {
        return std::unexpected(refuse(at, "a constructor or destructor calling itself is recursion, which the "
                                          "resource program does not model"));
    }
    // A constructor or destructor reserved to the implementation, or one
    // declared `noreturn`, is not called, as no other function is (MEM-058).
    const CXCursor defined = clang_getCursorDefinition(member);
    if (std::optional<std::string> refused = resource_callee_refusal(
            "the " + member_name(clang_getCursorKind(member) == CXCursor_Constructor) + " of class '" +
                take(clang_getCursorSpelling(clang_getCursorSemanticParent(member))) + "'",
            member, clang_Cursor_isNull(defined) != 0 ? member : defined)) {
        return std::unexpected(resource_refusal(at, std::string(kCalls), std::move(*refused)));
    }
    const resource::Summary* summary = summary_of(usr);
    if (summary == nullptr) {
        return std::unexpected(
            refuse(at, "a call of the " + member_name(clang_getCursorKind(member) == CXCursor_Constructor) +
                           " of class '" + take(clang_getCursorSpelling(clang_getCursorSemanticParent(member))) +
                           "', whose resource summary the lowering is not given, is not modeled "
                           "by the resource program"));
    }
    if (summary->pointer_parameters != 1 || summary->regions != 1 || !summary->logical_parameters.empty()) {
        return std::unexpected(resource_refusal(at, std::string(kCorrespondence),
                                                "the summary given of this constructor or destructor is not one "
                                                "MEM-067 derives"));
    }
    return summary;
}

// One `Call` of a constructor or destructor, passing the object's storage;
// the versions and regions its instantiation numbers its own from are kept
// from every operation and object of the function (MEM-019).
void ResourceLowering::call_special(CXCursor member, const resource::Summary& summary, resource::PointerVar object,
                                    CXCursor at) {
    const resource::Callee callee{take(clang_getCursorUSR(member)), {}};
    auto known = std::ranges::find(program_.callees, callee);
    if (known == program_.callees.end()) {
        program_.callees.push_back(callee);
        known = program_.callees.end() - 1;
    }
    resource::Call node;
    node.callee = static_cast<std::uint32_t>(known - program_.callees.begin());
    node.pointers.push_back(object);
    emit(std::move(node), at);
    for (std::uint32_t version = 0; version < resource_summary_versions(summary); ++version) {
        fresh_version();
    }
    program_.regions += summary.regions + summary.fresh_regions;
}

// A local object constructed by a user-provided constructor: its arguments
// read, then the constructor called with its storage, after which the object
// holds what the constructor gives back. False where its class has no
// user-provided constructor, or this initialization calls none, which MEM-066
// lowers.
ResourceLowering::Lowered<bool> ResourceLowering::construct_object(CXCursor variable, const std::string& name,
                                                                   std::size_t layout,
                                                                   const std::vector<CXCursor>& initializer) {
    if (!classes_[layout].special) {
        return false;
    }
    const std::string class_name = classes_[layout].name;
    std::optional<CXCursor> call;
    if (initializer.size() == 1) {
        const CXCursor value = without_parentheses(initializer.front());
        if (clang_getCursorKind(value) == CXCursor_CallExpr &&
            clang_getCursorKind(clang_getCursorReferenced(value)) == CXCursor_Constructor) {
            call = value;
        }
    }
    if (!call.has_value() || !user_provided(clang_getCursorReferenced(*call))) {
        if (classes_[layout].initializers) {
            return std::unexpected(refuse(variable, "the default member initializers of class '" + class_name +
                                                        "', used by an initialization of '" + name +
                                                        "' no user-provided constructor makes, are not modeled by "
                                                        "the resource program"));
        }
    }
    // No object is constructed that could not be destroyed.
    const CXCursor destructor = classes_[layout].destructor;
    if (clang_Cursor_isNull(destructor) == 0) {
        if (auto summary = special_summary(destructor, variable); !summary) {
            return std::unexpected(std::move(summary.error()));
        }
    }
    if (!call.has_value() || !user_provided(clang_getCursorReferenced(*call))) {
        return false;
    }
    const CXCursor constructor = clang_getCursorReferenced(*call);
    if (clang_CXXConstructor_isCopyConstructor(constructor) != 0 ||
        clang_CXXConstructor_isMoveConstructor(constructor) != 0) {
        return std::unexpected(refuse(*call, "a copy or a move of an object of class '" + class_name +
                                                 "', which declares a constructor or destructor, is not modeled by "
                                                 "the resource program"));
    }
    const CXCursor definition = clang_getCursorDefinition(constructor);
    if (clang_Cursor_isNull(definition) != 0) {
        return std::unexpected(refuse(*call, "a call of a constructor of class '" + class_name +
                                                 "', which this unit does not define, is not modeled by the resource "
                                                 "program"));
    }
    auto summary = special_summary(definition, *call);
    if (!summary) {
        return std::unexpected(std::move(summary.error()));
    }
    const std::vector<CXCursor> arguments = operands_of(*call);
    if (static_cast<int>(arguments.size()) != clang_Cursor_getNumArguments(definition)) {
        return std::unexpected(refuse(*call, "a call of a constructor of class '" + class_name +
                                                 "' using a default argument, or whose arguments could not be "
                                                 "resolved, is not modeled by the resource program"));
    }
    const CXSourceRange extent = clang_getCursorExtent(*call);
    for (std::size_t index = 0; index < arguments.size(); ++index) {
        const CXCursor parameter = clang_Cursor_getArgument(definition, static_cast<unsigned>(index));
        if (!within(clang_getCursorExtent(arguments[index]), extent)) {
            return std::unexpected(refuse(*call, "a call of a constructor of class '" + class_name +
                                                     "' using a default argument is not modeled by the resource "
                                                     "program"));
        }
        const auto scalar = resource_scalar(clang_getCursorType(parameter));
        if (!scalar) {
            return std::unexpected(refuse(*call, "a call of a constructor of class '" + class_name +
                                                     "', whose parameter '" + take(clang_getCursorSpelling(parameter)) +
                                                     "' is " + scalar.error() +
                                                     ", is not modeled by the resource program"));
        }
        auto value = value_of(arguments[index], 0);
        if (!value) {
            return std::unexpected(std::move(value.error()));
        }
        if (!(value->type == *scalar)) {
            return std::unexpected(resource_refusal(arguments[index], std::string(kCorrespondence),
                                                    "an argument of this constructor is not of its parameter's type"));
        }
    }
    call_special(definition, **summary, state_.live.back().object.storage, *call);
    std::vector<LiveRun> runs;
    for (const resource::Chunk& chunk : (*summary)->normal.state.chunks) {
        const auto lo = resource::integer_value(chunk.footprint.lo);
        const auto hi = resource::integer_value(chunk.footprint.hi);
        if (!lo.has_value() || !hi.has_value()) {
            return std::unexpected(resource_refusal(*call, std::string(kCorrespondence),
                                                    "the summary given of this constructor is not one MEM-067 "
                                                    "derives"));
        }
        runs.push_back(
            LiveRun{static_cast<std::uint32_t>(*lo), static_cast<std::uint32_t>(*hi), chunk.state, fresh_version()});
    }
    std::ranges::sort(runs, {}, &LiveRun::lo);
    if (runs.empty()) {
        return std::unexpected(resource_refusal(*call, std::string(kCorrespondence),
                                                "the summary given of this constructor is not one MEM-067 derives"));
    }
    LiveObject& made = state_.live.back().object;
    made.runs = std::move(runs);
    made.state = resource::ObjectState::Initialized;
    for (const LiveRun& run : made.runs) {
        made.state = std::min(made.state, run.state);
    }
    made.version = made.runs.front().version;
    return true;
}

// Where its scope ends: a class object whose destructor is user-provided is
// destroyed by a `Call` of it, which ends the object, and its storage then
// released. False for any other object, which `end_object` ends itself.
ResourceLowering::Lowered<bool> ResourceLowering::destroy_object(std::size_t index, CXCursor at) {
    const Live& live = state_.live[index];
    if (live.naming != Naming::Object || !live.layout.has_value() ||
        clang_Cursor_isNull(classes_[*live.layout].destructor) != 0) {
        return false;
    }
    const CXCursor destructor = classes_[*live.layout].destructor;
    auto summary = special_summary(destructor, at);
    if (!summary) {
        return std::unexpected(std::move(summary.error()));
    }
    collapse_runs(state_.live[index].object, false);
    call_special(destructor, **summary, state_.live[index].object.storage, at);
    LiveObject& object = state_.live[index].object;
    const resource::Version ended = fresh_version();
    object.state = resource::ObjectState::Absent;
    object.version = ended;
    object.runs = {LiveRun{0, object.leaves, resource::ObjectState::Absent, ended}};
    emit(resource::Release{object.storage, resource::ReleaseForm::ScopeEnd, {}}, at);
    return true;
}

// `s.~S()` or `p->~S()` of an object whose destructor is user-provided: a
// `Call` of the destructor, after which the object is no longer alive; its
// scope's end destroys it again, which the checker refuses (MEM-019).
ResourceLowering::Lowered<bool> ResourceLowering::destroy_explicitly(CXCursor call) {
    const std::vector<CXCursor> callee = operands_of(call);
    const CXCursor access = callee.size() == 1 ? without_parentheses(callee.front()) : clang_getNullCursor();
    if (clang_getCursorKind(access) != CXCursor_MemberRefExpr || operands_of(access).size() != 1) {
        return std::unexpected(refuse(call, "a destructor call other than 's.~S()' or 'p->~S()' is not modeled by "
                                            "the resource program"));
    }
    const CXCursor base = operands_of(access).front();
    auto place = clang_getCanonicalType(clang_getCursorType(base)).kind == CXType_Pointer ? pointed_object(base, 0)
                                                                                          : object_place(base, 0);
    if (!place) {
        return std::unexpected(std::move(place.error()));
    }
    const CXCursor destructor = classes_[place->layout].destructor;
    if (clang_Cursor_isNull(destructor) != 0) {
        return std::unexpected(refuse(call, "an explicit destructor call of an object of class '" +
                                                classes_[place->layout].name +
                                                "', whose destructor is not user-provided, is not modeled by the "
                                                "resource program"));
    }
    if (place->object == nullptr || !place->whole) {
        return std::unexpected(refuse(call, "an explicit destructor call of anything but a whole class object of "
                                            "this function is not modeled by the resource program"));
    }
    auto summary = special_summary(destructor, call);
    if (!summary) {
        return std::unexpected(std::move(summary.error()));
    }
    collapse_runs(place->object->object, false);
    call_special(destructor, **summary, place->pointer, call);
    LiveObject& object = place->object->object;
    const resource::Version ended = fresh_version();
    object.state = resource::ObjectState::Absent;
    object.version = ended;
    object.runs = {LiveRun{0, object.leaves, resource::ObjectState::Absent, ended}};
    return true;
}

} // namespace cppl::clangbridge::detail
