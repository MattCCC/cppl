#include "resource_lowering.hpp"

#include "cppl/clang/ast.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "places.hpp"
#include "statements.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// Statements, scopes and control of the resource program (SPEC.md 32.10).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::take;

namespace {

// Deeper nesting than this is refused rather than followed.
constexpr unsigned kMaxNesting = 256;

constexpr std::string_view kCorrespondence = "MEM-047";
constexpr std::string_view kAutomatic = "MEM-048";
constexpr std::string_view kControl = "MEM-050";
constexpr std::string_view kUnmodeled = "MEM-052";

// The leaves of one scalar object, of `@Z` (MEM-009).
kernel::Term one_leaf() {
    return kernel::Term::literal(kernel::kMathInteger, 1);
}

// The order a node's edges are listed in, whatever order the lowering met
// their targets in.
int edge_rank(resource::EdgeKind kind) {
    switch (kind) {
        case resource::EdgeKind::Normal:
            return 0;
        case resource::EdgeKind::Exceptional:
            return 1;
        case resource::EdgeKind::True:
            return 2;
        case resource::EdgeKind::False:
            return 3;
        case resource::EdgeKind::NotNull:
            return 4;
        case resource::EdgeKind::Null:
            return 5;
    }
    return 6;
}

std::vector<CXCursor> expressions_among(const std::vector<CXCursor>& children) {
    std::vector<CXCursor> found;
    for (const CXCursor child : children) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            found.push_back(child);
        }
    }
    return found;
}

} // namespace

ResourceRefusal resource_refusal(CXCursor at, std::string rule, std::string message) {
    std::string stated = std::move(message) + " (SPEC.md " + rule + ")";
    return ResourceRefusal{std::move(rule), std::move(stated), presumed_location(clang_getCursorLocation(at))};
}

std::string resource_kind_name(CXCursor cursor) {
    return take(clang_getCursorKindSpelling(clang_getCursorKind(cursor)));
}

ResourceRefusal resource_unmodeled(CXCursor at, std::string_view what) {
    return resource_refusal(at, std::string(kUnmodeled),
                            "a " + resource_kind_name(at) + " " + std::string(what) +
                                " is not modeled by the resource program");
}

std::expected<kernel::IntType, std::string> resource_scalar(CXType type) {
    const CXType canonical = clang_getCanonicalType(type);
    const std::string spelling = take(clang_getTypeSpelling(type));
    if (clang_isVolatileQualifiedType(canonical) != 0) {
        return std::unexpected("a volatile object of type '" + spelling + "'");
    }
    if (canonical.kind == CXType_LValueReference || canonical.kind == CXType_RValueReference) {
        return std::unexpected("a reference of type '" + spelling + "'");
    }
    const Type converted = bridge::convert_type(canonical);
    if (converted.kind == TypeKind::Bool) {
        return kernel::kBoolean;
    }
    if (converted.kind == TypeKind::Int && converted.bit_width == 0 && converted.width >= 1 && converted.width <= 64) {
        return kernel::IntType{converted.width,
                               converted.is_signed ? kernel::Signedness::Signed : kernel::Signedness::Unsigned};
    }
    return std::unexpected("a value of type '" + spelling + "'");
}

std::expected<ResourceProgram, ResourceRefusal> lower_resource_program(CXCursor definition, std::string_view symbol,
                                                                       std::string_view prefix) {
    ResourceLowering lowering(symbol, prefix);
    return lowering.lower(definition);
}

ResourceLowering::ResourceLowering(std::string_view symbol, std::string_view prefix)
    : symbol_(symbol),
      prefix_(prefix) {}

// ---------------------------------------------------------------------------
// The builder.

// Appends a node holding `operation`, the target of every open end, and
// leaves its normal edge open. An operation with no normal edge clears it.
std::uint32_t ResourceLowering::emit(resource::Operation operation, CXCursor at) {
    const auto index = static_cast<std::uint32_t>(program_.nodes.size());
    link(open_, index);
    program_.nodes.push_back(resource::Node{std::move(operation), {}});
    locations_.push_back(presumed_location(clang_getCursorLocation(at)));
    std::vector<LiveObject> live;
    live.reserve(state_.live.size());
    for (const Live& object : state_.live) {
        if (object.naming == Naming::Object) {
            live.push_back(object.object);
        }
    }
    plan_dynamic(live);
    plan_advancing(live); // MEM-061
    live_.push_back(std::move(live));
    open_ = {OpenEnd{index, resource::EdgeKind::Normal}};
    at_entry_ = false;
    return index;
}

void ResourceLowering::link(const std::vector<OpenEnd>& ends, std::uint32_t target) {
    for (const OpenEnd& end : ends) {
        program_.nodes[end.node].edges.push_back(resource::Edge{end.kind, target});
    }
}

bool ResourceLowering::reachable() const {
    return at_entry_ || !open_.empty();
}

resource::Version ResourceLowering::fresh_version() {
    return resource::Version{program_.versions++};
}

resource::LogicalVar ResourceLowering::fresh_logical(const kernel::IntType& type) {
    program_.logical.push_back(kernel::Type{type});
    return resource::LogicalVar{static_cast<std::uint32_t>(program_.logical.size() - 1)};
}

// Where routes meet. The objects live on each are the same ones, since a
// route leaves a scope only by ending its objects; an object whose contents
// have different versions on different routes is given a version of the
// join, and one initialized on some routes only is indeterminate there.
// Routes on which different objects are live are refused, never matched by
// position (MEM-047).
ResourceLowering::Done ResourceLowering::join(std::vector<Route> routes, CXCursor at) {
    std::erase_if(routes, [](const Route& route) { return route.ends.empty(); });
    open_.clear();
    if (routes.empty()) {
        return {};
    }
    const PathState& first = routes.front().state;
    for (const Route& route : routes) {
        const bool same = route.state.scopes == first.scopes &&
                          std::ranges::equal(route.state.live, first.live, [](const Live& left, const Live& right) {
                              return clang_equalCursors(left.declaration, right.declaration) != 0;
                          });
        if (!same) {
            return std::unexpected(resource_refusal(at, std::string(kCorrespondence),
                                                    "the objects live where routes meet here could not be matched"));
        }
    }
    if (Done met = meet_dynamic(routes, at); !met) {
        return met;
    }
    for (const Route& route : routes) {
        if (Done agreed = agree(route.state, first, at); !agreed) {
            return agreed;
        }
    }
    const PathState arrived = routes.front().state; // MEM-062
    state_ = std::move(routes.front().state);
    for (const Route& route : routes) {
        open_.insert(open_.end(), route.ends.begin(), route.ends.end());
    }
    for (std::size_t index = 0; index < state_.live.size(); ++index) {
        if (state_.live[index].naming != Naming::Object) {
            continue;
        }
        LiveObject& joined = state_.live[index].object;
        if (!joined.runs.empty()) {
            join_runs(index, routes);
            continue;
        }
        bool agree = true;
        for (std::size_t other = 1; other < routes.size(); ++other) {
            const LiveObject& arriving = routes[other].state.live[index].object;
            agree = agree && arriving.version == joined.version;
            joined.state = std::min(joined.state, arriving.state);
        }
        if (!agree) {
            joined.version = fresh_version();
        }
    }
    name_meet(routes, arrived, at);
    return {};
}

// A loop's head: every live object's contents get a version of the head, so
// one the body writes is read there by one version from the loop's entry and
// from every iteration's end alike.
void ResourceLowering::rejoin_versions() {
    for (Live& live : state_.live) {
        if (live.naming == Naming::Object && !live.object.runs.empty()) {
            collapse_runs(live.object, true);
        } else if (live.naming == Naming::Object) {
            live.object.version = fresh_version();
        }
    }
    rejoin_dynamic();
}

ResourceLowering::Live* ResourceLowering::find_live(CXCursor declaration) {
    for (Live& live : std::views::reverse(state_.live)) {
        if (clang_equalCursors(live.declaration, declaration) != 0) {
            return &live;
        }
    }
    return nullptr;
}

ResourceLowering::Done ResourceLowering::open_scope() {
    state_.scopes.push_back(state_.live.size());
    return {};
}

// The end of a scope reached by flowing off its end: its objects are ended
// and their storage released, the last declared first (MEM-048).
ResourceLowering::Done ResourceLowering::close_scope(CXCursor at) {
    const std::size_t keep = state_.scopes.size() - 1;
    if (reachable()) {
        if (Done left = leave_scopes(keep, at); !left) {
            return left;
        }
    } else {
        state_.live.resize(state_.scopes.back());
        state_.scopes.resize(keep);
    }
    return {};
}

// Ends every object of the scopes after the first `keep`, the last declared
// first, and closes those scopes on the path being lowered.
ResourceLowering::Done ResourceLowering::leave_scopes(std::size_t keep, CXCursor at) {
    const std::size_t first = keep < state_.scopes.size() ? state_.scopes[keep] : state_.live.size();
    for (std::size_t index = state_.live.size(); index > first; --index) {
        if (Done ended = end_object(index - 1, at); !ended) {
            return ended;
        }
        state_.live.pop_back();
    }
    state_.scopes.resize(std::min(keep, state_.scopes.size()));
    return {};
}

// An automatic object's lifetime ends, then its storage is released by the
// end of its scope (MEM-048; MSP-017). A reference or a pointer is no object
// of the program and has nothing to end (MEM-055).
ResourceLowering::Done ResourceLowering::end_object(std::size_t index, CXCursor at) {
    if (state_.live[index].naming != Naming::Object) {
        return {};
    }
    // A user-provided destructor ends the object itself (MEM-067).
    if (auto destroyed = destroy_object(index, at); !destroyed || *destroyed) {
        return destroyed ? Done{} : Done{std::unexpected(std::move(destroyed.error()))};
    }
    LiveObject& object = state_.live[index].object;
    collapse_runs(object, false);
    const resource::Version ended = fresh_version();
    emit(resource::End{object.pointer, object.leaves, ended}, at);
    object.state = resource::ObjectState::Absent;
    object.version = ended;
    if (!object.runs.empty()) {
        object.runs = {LiveRun{0, object.leaves, resource::ObjectState::Absent, ended}};
    }
    emit(resource::Release{object.storage, resource::ReleaseForm::ScopeEnd, {}}, at);
    return {};
}

// ---------------------------------------------------------------------------
// The function.

std::expected<ResourceProgram, ResourceRefusal> ResourceLowering::lower(CXCursor definition) {
    if (auto advanced = lower_advancing(definition)) { // MEM-061
        return std::move(*advanced);
    }
    definition_ = definition;
    const std::string kind = resource_kind_name(definition);
    if (clang_getCursorKind(definition) != CXCursor_FunctionDecl && !resource_special_member(definition) &&
        clang_getCursorKind(definition) != CXCursor_CXXMethod) {
        return std::unexpected(resource_refusal(definition, std::string(kUnmodeled),
                                                "a " + kind +
                                                    " is not modeled by the resource program yet: only a function "
                                                    "that is not a member"));
    }
    if (std::optional<ResourceRefusal> refused = resource_member_refusal(definition)) { // MEM-065
        return std::unexpected(std::move(*refused));
    }
    if (const std::optional<std::string> reserved = resource_reserved(definition)) {
        return std::unexpected(resource_refusal(definition, std::string(kUnmodeled),
                                                "a function reserved to the implementation is not modeled by the "
                                                "resource program: " +
                                                    *reserved));
    }
    if (const std::optional<std::string> unusable = resource_unusable(definition, false)) {
        return std::unexpected(resource_refusal(
            definition, std::string(kUnmodeled), "this function is not modeled by the resource program: " + *unusable));
    }
    // A verified variadic function is ill-formed once projected, so Clang
    // refuses one before this; the refusal stands for any other route here.
    if (clang_Cursor_isVariadic(definition) != 0) {
        return std::unexpected(resource_refusal(definition, std::string(kUnmodeled),
                                                "a variadic function is not modeled by the resource program"));
    }
    if (clang_Cursor_isNull(clang_getSpecializedCursorTemplate(definition)) == 0) {
        return std::unexpected(
            resource_refusal(definition, std::string(kUnmodeled),
                             "a specialization of a function template is not modeled by the resource program yet"));
    }
    const CXType result = clang_getCursorResultType(definition);
    if (clang_getCanonicalType(result).kind != CXType_Void) {
        const auto scalar = resource_scalar(result);
        if (std::optional<ResourceRefusal> referenced = resource_reference_result(definition)) { // MEM-069
            return std::unexpected(std::move(*referenced));
        }
        if (!scalar && resource_names_class(result)) {
            return std::unexpected(resource_class_unmodeled(
                definition, "a result of class type, whose result object is not modeled, is not modeled by the "
                            "resource program"));
        }
        if (!scalar) {
            return std::unexpected(resource_refusal(definition, std::string(kUnmodeled),
                                                    "a function returning " + scalar.error() +
                                                        " is not modeled by the resource program yet"));
        }
        result_type_ = *scalar;
        returns_value_ = true;
        program_.contract.logical_results = {kernel::Type{result_type_}};
    }
    program_.contract.symbol = symbol_;
    program_.contract.origin = resource::SummaryOrigin::Checked;
    if (Done prepared = prepare_special(definition); !prepared) { // MEM-067
        return std::unexpected(prepared.error());
    }

    std::optional<CXCursor> body;
    for (const CXCursor child : children_of(definition)) {
        const CXCursorKind child_kind = clang_getCursorKind(child);
        if (child_kind == CXCursor_CompoundStmt) {
            body = child;
        } else if (child_kind == CXCursor_CXXTryStmt) {
            // Only a constructor's or a destructor's reaches Clang as one
            // (function_try.hpp); any other is a statement of a body.
            return std::unexpected(resource_refusal(child, std::string(kUnmodeled),
                                                    "a function-try-block is not modeled by the resource program"));
        }
    }
    // A defaulted constructor or destructor runs what its implicit definition
    // runs, and has no body of its own (MEM-067).
    const bool defaulted = !body.has_value() && resource_defaulted_special(definition);
    if (!body.has_value() && !defaulted) {
        return std::unexpected(
            resource_refusal(definition, std::string(kCorrespondence), "the body of this function was not found"));
    }
    const CXCursor end = body.value_or(definition);

    if (Done opened = open_scope(); !opened) {
        return std::unexpected(opened.error());
    }
    if (Done parameters = lower_parameters(definition); !parameters) {
        return std::unexpected(parameters.error());
    }
    if (Done opened = open_special(definition); !opened) { // MEM-067
        return std::unexpected(opened.error());
    }
    if (Done lowered = defaulted ? Done{} : lower_statement(*body, 0); !lowered) {
        return std::unexpected(lowered.error());
    }
    const bool main = clang_getCursorKind(clang_getCursorSemanticParent(definition)) == CXCursor_TranslationUnit &&
                      take(clang_getCursorSpelling(definition)) == "main" &&
                      clang_getCanonicalType(result).kind == CXType_Int;
    if (reachable() && returns_value_ && !main) {
        return std::unexpected(
            resource_refusal(end, std::string(kControl), "control may reach the end of a function returning a value"));
    }
    if (reachable()) {
        if (Done left = leave_scopes(0, end); !left) {
            return std::unexpected(left.error());
        }
        leak_dynamic();
        settle_contract();
        settle_special(end); // MEM-067
        // C++ [basic.start.main]: reaching the end of main is return 0.
        std::vector<kernel::Term> returned;
        if (main) {
            returned.push_back(kernel::Term::literal(result_type_, 0));
        }
        emit(resource::Return{std::move(returned), {}}, end);
        open_.clear();
    }
    if (Done exits = check_contract_exits(definition); !exits) {
        return std::unexpected(exits.error());
    }
    if (Done finished = finish_special(definition); !finished) { // MEM-067
        return std::unexpected(finished.error());
    }
    settle_contents(); // MEM-062
    if (program_.nodes.size() > resource::kMaxNodes || program_.logical.size() > resource::kMaxVariables) {
        return std::unexpected(
            resource_refusal(definition, std::string(kCorrespondence),
                             "the body has more operations or values than a resource certificate may hold"));
    }
    for (resource::Node& node : program_.nodes) {
        std::ranges::stable_sort(node.edges, {}, [](const resource::Edge& edge) { return edge_rank(edge.kind); });
    }
    return ResourceProgram{std::move(program_), std::move(locations_), std::move(live_), std::move(requirements_)};
}

// The objects of a function's parameters, passed by value, are this
// function's: they are acquired and initialized before its body runs, and
// ended and released at each of its exits, after the body's own (MEM-048).
ResourceLowering::Done ResourceLowering::lower_parameters(CXCursor definition) {
    if (Done referenced = lower_reference_parameters(definition); !referenced) { // MEM-069
        return referenced;
    }
    if (Done contracted = lower_contract_parameters(definition); !contracted) {
        return contracted;
    }
    const int count = clang_Cursor_getNumArguments(definition);
    for (int index = 0; index < count; ++index) {
        const CXCursor parameter = clang_Cursor_getArgument(definition, static_cast<unsigned>(index));
        // A pointer parameter of a given contract (MEM-059).
        if (find_live(parameter) != nullptr) {
            continue;
        }
        const auto scalar = resource_scalar(clang_getCursorType(parameter));
        if (!scalar && resource_names_class(clang_getCursorType(parameter))) {
            return std::unexpected(resource_class_unmodeled(
                parameter, "parameter '" + take(clang_getCursorSpelling(parameter)) +
                               "' of class type, or a reference or pointer to one, is not modeled by the resource "
                               "program"));
        }
        if (!scalar) {
            return std::unexpected(resource_refusal(parameter, std::string(kUnmodeled),
                                                    "parameter '" + take(clang_getCursorSpelling(parameter)) + "' is " +
                                                        scalar.error() +
                                                        ", which the resource program does not model yet"));
        }
        Live live;
        live.declaration = parameter;
        live.type = *scalar;
        live.object.name = take(clang_getCursorSpelling(parameter));
        live.object.storage = resource::PointerVar{program_.pointers++};
        live.object.region = resource::RegionVar{program_.regions++};
        live.object.pointer = live.object.storage;
        emit(resource::Acquire{live.object.storage,
                               live.object.region,
                               resource::StorageKind::Automatic,
                               resource::ReleaseForm::ScopeEnd,
                               {},
                               one_leaf(),
                               1,
                               false},
             parameter);
        live.object.version = fresh_version();
        const resource::PointerVar object{program_.pointers++};
        const resource::Version contents = fresh_version();
        state_.live.push_back(live);
        // The argument's value names the contents (MEM-062).
        name_contents(contents, *scalar, std::nullopt, parameter);
        emit(resource::Begin{object, live.object.storage, 1, 1, resource::ObjectState::Initialized, contents},
             parameter);
        LiveObject& begun = state_.live.back().object;
        begun.pointer = object;
        begun.version = contents;
        begun.state = resource::ObjectState::Initialized;
    }
    return {};
}

// ---------------------------------------------------------------------------
// Statements.

// A statement no route reaches is not lowered: nothing runs it, since no
// label a jump could reach it by is admitted (MEM-050).
ResourceLowering::Done ResourceLowering::lower_statement(CXCursor statement, unsigned depth) {
    if (depth > kMaxNesting) {
        return std::unexpected(resource_refusal(statement, std::string(kUnmodeled),
                                                "statements nested more deeply than the lowering follows"));
    }
    if (!reachable()) {
        return {};
    }
    const CXCursorKind kind = clang_getCursorKind(statement);
    switch (kind) {
        case CXCursor_CompoundStmt:
            return lower_compound(statement, depth);
        case CXCursor_DeclStmt:
            return lower_declaration(statement);
        case CXCursor_IfStmt:
            return lower_if(statement, depth);
        case CXCursor_WhileStmt:
            return lower_loop(statement, depth, &ResourceLowering::lower_while);
        case CXCursor_DoStmt:
            return lower_loop(statement, depth, &ResourceLowering::lower_do);
        case CXCursor_ForStmt:
            return lower_loop(statement, depth, &ResourceLowering::lower_for);
        case CXCursor_BreakStmt:
            return lower_jump(statement, true);
        case CXCursor_ContinueStmt:
            return lower_jump(statement, false);
        case CXCursor_ReturnStmt:
            return lower_return(statement);
        case CXCursor_CXXDeleteExpr:
            return lower_delete(statement);
        case CXCursor_NullStmt:
            return {};
        default:
            break;
    }
    if (clang_isExpression(kind) != 0) {
        return lower_effect(statement);
    }
    return std::unexpected(resource_unmodeled(statement, "statement"));
}

ResourceLowering::Done ResourceLowering::lower_compound(CXCursor statement, unsigned depth) {
    if (Done opened = open_scope(); !opened) {
        return opened;
    }
    for (const CXCursor child : children_of(statement)) {
        if (Done lowered = lower_statement(child, depth + 1); !lowered) {
            return lowered;
        }
    }
    return close_scope(statement);
}

// A declaration in a body: each variable it declares, and nothing for a
// declaration that runs nothing (MEM-048).
ResourceLowering::Done ResourceLowering::lower_declaration(CXCursor statement) {
    for (const CXCursor declared : children_of(statement)) {
        switch (clang_getCursorKind(declared)) {
            case CXCursor_VarDecl:
                if (Done lowered = lower_variable(declared); !lowered) {
                    return lowered;
                }
                break;
            case CXCursor_StaticAssert:
            case CXCursor_TypedefDecl:
            case CXCursor_TypeAliasDecl:
                break;
            default:
                return std::unexpected(
                    resource_refusal(declared, std::string(kUnmodeled),
                                     "a " + resource_kind_name(declared) +
                                         " declared in a body is not modeled by the resource program"));
        }
    }
    return {};
}

// A local scalar: its storage is acquired where it is declared, its
// initializer is evaluated, and its object begins, initialized by the
// initializer or indeterminate without one (MEM-048; C++ [dcl.init]).
ResourceLowering::Done ResourceLowering::lower_variable(CXCursor variable) {
    const std::string name = take(clang_getCursorSpelling(variable));
    if (!prefix_.empty() && name.starts_with(prefix_)) {
        return std::unexpected(resource_refusal(
            variable, std::string(kUnmodeled),
            "a proof-only declaration in a body (ghost state, a loop clause or a claim) is not modeled by the "
            "resource program yet"));
    }
    const CX_StorageClass storage = clang_Cursor_getStorageClass(variable);
    if ((storage != CX_SC_None && storage != CX_SC_Auto) || clang_getCursorTLSKind(variable) != CXTLS_None) {
        return std::unexpected(resource_refusal(variable, std::string(kUnmodeled),
                                                "local '" + name +
                                                    "' is not an automatic object, which the resource program "
                                                    "does not model yet"));
    }
    std::vector<CXCursor> initializer = expressions_among(children_of(variable));
    const CXTypeKind declared = clang_getCanonicalType(clang_getCursorType(variable)).kind;
    if (resource_declares_array(variable)) {
        return lower_array(variable, name, std::move(initializer));
    }
    if (resource_names_class(clang_getCursorType(variable))) {
        return lower_class_variable(variable, name, std::move(initializer)); // MEM-066
    }
    if (declared == CXType_LValueReference || declared == CXType_Pointer) {
        return lower_alias(variable, name, std::move(initializer));
    }
    const auto scalar = resource_scalar(clang_getCursorType(variable));
    if (!scalar) {
        return std::unexpected(resource_refusal(variable, std::string(kUnmodeled),
                                                "local '" + name + "' is " + scalar.error() +
                                                    ", which the resource program does not model yet"));
    }
    if (initializer.size() > 1) {
        return std::unexpected(resource_refusal(variable, std::string(kAutomatic),
                                                "the initializer of local '" + name + "' could not be resolved"));
    }
    // A braced initializer of a scalar holds its one value, or none, which
    // value-initializes it (C++ [dcl.init.list]).
    bool initialized = !initializer.empty();
    if (initialized && clang_getCursorKind(initializer.front()) == CXCursor_InitListExpr) {
        initializer = expressions_among(children_of(initializer.front()));
        if (initializer.size() > 1) {
            return std::unexpected(resource_refusal(variable, std::string(kAutomatic),
                                                    "the initializer of local '" + name + "' could not be resolved"));
        }
    }

    Live live;
    live.declaration = variable;
    live.type = *scalar;
    live.object.name = name;
    live.object.storage = resource::PointerVar{program_.pointers++};
    live.object.pointer = live.object.storage;
    live.object.region = resource::RegionVar{program_.regions++};
    emit(resource::Acquire{live.object.storage,
                           live.object.region,
                           resource::StorageKind::Automatic,
                           resource::ReleaseForm::ScopeEnd,
                           {},
                           one_leaf(),
                           1,
                           false},
         variable);
    // Storage with no object holds no contents a write or a begin made: its
    // version is one no operation establishes.
    live.object.version = fresh_version();
    // The name is in scope in its own initializer (C++ [basic.scope.pdecl]):
    // a read of it there reads storage whose object has not begun.
    state_.live.push_back(live);
    // An empty braced initializer value-initializes the scalar to zero.
    std::optional<Value> stored;
    if (!initializer.empty()) {
        auto value = top_value(initializer.front());
        if (!value) {
            return std::unexpected(value.error());
        }
        stored = std::move(*value);
    } else if (initialized) {
        stored = Value{kernel::Term::literal(*scalar, 0), *scalar};
    }
    const resource::PointerVar object{program_.pointers++};
    const resource::Version contents = fresh_version();
    if (stored.has_value()) {
        name_contents(contents, *scalar, stored, variable); // MEM-062
    }
    const resource::ObjectState established =
        initialized ? resource::ObjectState::Initialized : resource::ObjectState::Indeterminate;
    emit(resource::Begin{object, state_.live.back().object.storage, 1, 1, established, contents}, variable);
    LiveObject& begun = state_.live.back().object;
    begun.pointer = object;
    begun.version = contents;
    begun.state = established;
    return {};
}

ResourceLowering::Done ResourceLowering::lower_if(CXCursor statement, unsigned depth) {
    const std::optional<SelectionHead> head = selection_head(statement);
    if (!head.has_value()) {
        return std::unexpected(resource_refusal(statement, std::string(kCorrespondence),
                                                "the head of this 'if' statement could not be read"));
    }
    if (head->immediate) {
        return std::unexpected(resource_refusal(statement, std::string(kUnmodeled),
                                                "an 'if consteval' statement is not modeled by the resource program"));
    }
    const std::vector<CXCursor> parts = children_of(statement);
    std::size_t inside = 0;
    while (inside < parts.size() && before(start_of(parts[inside]), head->file, head->close)) {
        ++inside;
    }
    const std::size_t branches = parts.size() - inside;
    const bool at_head = !parts.empty() && (stands_at(start_of(parts[0]), head->file, head->first) ||
                                            (inside == 1 && within_fold(start_of(parts[0]), *head)));
    if (inside == 0 || (branches != 1 && branches != 2) || !at_head) {
        return std::unexpected(resource_refusal(statement, std::string(kCorrespondence),
                                                "the parts of this 'if' statement could not be resolved"));
    }
    if (inside != 1 || head->separator.has_value() || clang_isExpression(clang_getCursorKind(parts[0])) == 0) {
        return std::unexpected(resource_refusal(
            statement, std::string(kUnmodeled),
            "an 'if' statement with an init-statement or a condition variable is not modeled by the resource "
            "program yet"));
    }
    auto routes = condition(parts[0], depth + 1);
    if (!routes) {
        return std::unexpected(routes.error());
    }
    const PathState before_arms = state_;
    std::vector<Route> arrived;
    for (std::size_t arm = 0; arm < 2; ++arm) {
        state_ = route_state(*routes, arm == 0, before_arms);
        open_ = arm == 0 ? routes->when_true : routes->when_false;
        if (arm < branches) {
            // A substatement is a scope of its own (C++ [stmt.pre]).
            if (Done opened = open_scope(); !opened) {
                return opened;
            }
            if (Done lowered = lower_statement(parts[inside + arm], depth + 1); !lowered) {
                return lowered;
            }
            if (Done closed = close_scope(parts[inside + arm]); !closed) {
                return closed;
            }
        }
        arrived.push_back(Route{open_, state_});
    }
    if (Done joined = join(std::move(arrived), statement); !joined) {
        return joined;
    }
    return {};
}

ResourceLowering::Done ResourceLowering::lower_loop_body(CXCursor body, unsigned depth) {
    if (Done opened = open_scope(); !opened) {
        return opened;
    }
    if (Done lowered = lower_statement(body, depth + 1); !lowered) {
        return lowered;
    }
    return close_scope(body);
}

// `while (c) s`: the head evaluates `c` and branches, the body runs on its
// true edge and returns to the head, `break` and the false edge leave
// (MEM-050; C++ [stmt.while]).
ResourceLowering::Done ResourceLowering::lower_while(CXCursor statement, unsigned depth) {
    const std::vector<CXCursor> parts = children_of(statement);
    if (parts.size() != 2 || clang_isExpression(clang_getCursorKind(parts[0])) == 0) {
        return std::unexpected(
            resource_refusal(statement, std::string(kUnmodeled),
                             "a 'while' loop with a condition variable is not modeled by the resource program yet"));
    }
    rejoin_head();
    const PathState head_state = state_;
    const auto head = static_cast<std::uint32_t>(program_.nodes.size());
    auto routes = condition(parts[0], depth + 1);
    if (!routes) {
        return std::unexpected(routes.error());
    }
    loops_.push_back(Loop{state_.scopes.size(), {}, {}});
    open_ = routes->when_true;
    state_ = route_state(*routes, true, head_state);
    if (Done lowered = lower_loop_body(parts[1], depth); !lowered) {
        return lowered;
    }
    Loop loop = std::move(loops_.back());
    loops_.pop_back();
    if (Done agreed = reach_head(state_, head_state, statement); reachable() && !agreed) {
        return agreed;
    }
    arrive_named(state_, open_, head_state, statement); // MEM-061
    link(open_, head);
    for (Route& route : loop.continues) {
        if (Done agreed = reach_head(route.state, head_state, statement); !agreed) {
            return agreed;
        }
        arrive_named(route.state, route.ends, head_state, statement); // MEM-061
        link(route.ends, head);
    }
    loop.breaks.push_back(Route{routes->when_false, route_state(*routes, false, head_state)});
    if (Done joined = join(std::move(loop.breaks), statement); !joined) {
        return joined;
    }
    return {};
}

// `do s while (c);`: the body runs first; `continue` goes to the condition,
// whose true edge returns to the body (C++ [stmt.do]).
ResourceLowering::Done ResourceLowering::lower_do(CXCursor statement, unsigned depth) {
    const std::vector<CXCursor> parts = children_of(statement);
    if (parts.size() != 2 || clang_isExpression(clang_getCursorKind(parts[1])) == 0) {
        return std::unexpected(resource_refusal(statement, std::string(kCorrespondence),
                                                "the parts of this 'do' loop could not be resolved"));
    }
    rejoin_head();
    const PathState head_state = state_;
    const auto head = static_cast<std::uint32_t>(program_.nodes.size());
    loops_.push_back(Loop{state_.scopes.size(), {}, {}});
    if (Done lowered = lower_loop_body(parts[0], depth); !lowered) {
        return lowered;
    }
    Loop loop = std::move(loops_.back());
    loops_.pop_back();
    loop.continues.push_back(Route{open_, state_});
    if (Done joined = join(std::move(loop.continues), statement); !joined) {
        return joined;
    }
    if (reachable()) {
        auto routes = condition(parts[1], depth + 1);
        if (!routes) {
            return std::unexpected(routes.error());
        }
        if (Done agreed = reach_head(route_state(*routes, true, state_), head_state, statement); !agreed) {
            return agreed;
        }
        arrive_named(route_state(*routes, true, state_), routes->when_true, head_state, statement); // MEM-061
        link(routes->when_true, head);
        loop.breaks.push_back(Route{routes->when_false, route_state(*routes, false, state_)});
    }
    if (Done joined = join(std::move(loop.breaks), statement); !joined) {
        return joined;
    }
    return {};
}

// `for (init; c; step) s`: the init's objects live in the loop's own scope;
// a missing condition is `true` (C++ [stmt.for]); `continue` goes to the
// step, which returns to the head.
ResourceLowering::Done ResourceLowering::lower_for(CXCursor statement, unsigned depth) {
    const std::optional<ForParts> parts = for_parts(statement);
    if (!parts.has_value()) {
        return std::unexpected(resource_refusal(statement, std::string(kCorrespondence),
                                                "the parts of this 'for' loop could not be resolved"));
    }
    if (parts->variable.has_value()) {
        return std::unexpected(
            resource_refusal(statement, std::string(kUnmodeled),
                             "a 'for' loop with a condition variable is not modeled by the resource program yet"));
    }
    if (Done opened = open_scope(); !opened) {
        return opened;
    }
    if (parts->initialization.has_value()) {
        if (Done lowered = lower_statement(*parts->initialization, depth + 1); !lowered) {
            return lowered;
        }
    }
    if (reachable()) {
        rejoin_head();
        const PathState head_state = state_;
        const auto head = static_cast<std::uint32_t>(program_.nodes.size());
        Routes routes;
        if (parts->condition.has_value()) {
            auto tested = condition(*parts->condition, depth + 1);
            if (!tested) {
                return std::unexpected(tested.error());
            }
            routes = std::move(*tested);
        } else {
            const kernel::Term holds = kernel::Term::literal(kernel::kBoolean, 1);
            const std::uint32_t branch =
                emit(resource::Branch{kernel::Proposition::equality(kernel::Type{kernel::kBoolean}, holds, holds)},
                     statement);
            open_.clear();
            routes.when_true = {OpenEnd{branch, resource::EdgeKind::True}};
            routes.when_false = {OpenEnd{branch, resource::EdgeKind::False}};
        }
        loops_.push_back(Loop{state_.scopes.size(), {}, {}});
        open_ = routes.when_true;
        state_ = route_state(routes, true, head_state);
        if (Done lowered = lower_loop_body(parts->body, depth); !lowered) {
            return lowered;
        }
        Loop loop = std::move(loops_.back());
        loops_.pop_back();
        loop.continues.push_back(Route{open_, state_});
        if (Done joined = join(std::move(loop.continues), statement); !joined) {
            return joined;
        }
        if (reachable() && parts->increment.has_value()) {
            if (Done stepped = lower_effect(*parts->increment); !stepped) {
                return stepped;
            }
        }
        if (Done agreed = reach_head(state_, head_state, statement); reachable() && !agreed) {
            return agreed;
        }
        arrive_named(state_, open_, head_state, statement); // MEM-061
        link(open_, head);
        loop.breaks.push_back(Route{routes.when_false, route_state(routes, false, head_state)});
        if (Done joined = join(std::move(loop.breaks), statement); !joined) {
            return joined;
        }
    }
    return close_scope(statement);
}

// `break` and `continue` leave the loop's inner scopes, ending their objects,
// and go to where the loop sends them (MEM-050).
ResourceLowering::Done ResourceLowering::lower_jump(CXCursor statement, bool is_break) {
    if (loops_.empty()) {
        return std::unexpected(resource_refusal(statement, std::string(kUnmodeled),
                                                std::string(is_break ? "'break'" : "'continue'") +
                                                    " outside a loop is not modeled by the resource program"));
    }
    const PathState kept = state_;
    const std::size_t scopes = loops_.back().scopes;
    if (Done left = leave_scopes(scopes, statement); !left) {
        return left;
    }
    Loop& loop = loops_.back();
    (is_break ? loop.breaks : loop.continues).push_back(Route{open_, state_});
    state_ = kept;
    open_.clear();
    return {};
}

// `return e;`: the value is computed, every object of the function is ended
// and released, its parameters' last, and the function returns it
// (MEM-048; C++ [stmt.return]).
ResourceLowering::Done ResourceLowering::lower_return(CXCursor statement) {
    const std::vector<CXCursor> operands = expressions_among(children_of(statement));
    std::vector<kernel::Term> returned;
    if (returns_value_) {
        if (operands.size() != 1) {
            return std::unexpected(resource_refusal(statement, std::string(kCorrespondence),
                                                    "the value this 'return' returns could not be resolved"));
        }
        auto value = top_value(operands.front());
        if (!value) {
            return std::unexpected(value.error());
        }
        if (!(value->type == result_type_)) {
            return std::unexpected(resource_refusal(statement, std::string(kCorrespondence),
                                                    "the value this 'return' returns is not of the function's "
                                                    "result type"));
        }
        returned.push_back(std::move(value->term));
    } else if (!operands.empty()) {
        return std::unexpected(resource_refusal(statement, std::string(kUnmodeled),
                                                "a 'return' of an expression from a function returning 'void' is "
                                                "not modeled by the resource program"));
    }
    const PathState kept = state_;
    if (Done left = leave_scopes(0, statement); !left) {
        return left;
    }
    leak_dynamic();
    settle_contract();
    settle_special(statement); // MEM-067
    emit(resource::Return{std::move(returned), {}}, statement);
    open_.clear();
    state_ = kept;
    return {};
}

} // namespace cppl::clangbridge::detail
