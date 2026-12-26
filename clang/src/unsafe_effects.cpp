#include "access.hpp"
#include "call_objects.hpp"
#include "collect.hpp"
#include "constructors.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "default_arguments.hpp"
#include "dispatch.hpp"
#include "object_parts.hpp"
#include "overflow_builtins.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "sequences.hpp"
#include "signature.hpp"
#include "symbols.hpp"
#include "types.hpp"
#include "unsafe.hpp"
#include "write_scan.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

// Which functions may run an unsafe block, what runs where a statement does,
// and which storage a call hands unsafe code that may keep its address
// (TRUST.md TCB-UNSAFE-002, TCB-UNSAFE-004).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::strip_parens;
using bridge::take;

namespace {

// What a subtree runs beside the statements it holds: a function, null where
// what is called is not one Clang names, and the cursor that runs it.
struct Site {
    CXCursor at = clang_getNullCursor();
    CXCursor function = clang_getNullCursor();
    bool written = true; // not in a default argument a call relies on
};

// What is read of a subtree: all a body may run, the destruction of the objects
// it declares and the closures it makes included, or what evaluating one
// full-expression runs, where a closure is only made.
enum class Extent : unsigned char { Body, Evaluation };

// The first of the unsafe blocks `blocks`, as a diagnostic names it.
UnsafeRun first_block(const std::vector<CXCursor>& blocks, const std::string& prefix) {
    return unsafe_block(unsafe_marker_of(blocks.front(), prefix).value_or(blocks.front()));
}

bool library_function(CXCursor function) {
    return clang_Location_isInSystemHeader(clang_getCursorLocation(function)) != 0;
}

bool is_function(CXCursor cursor) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    return kind == CXCursor_FunctionDecl || kind == CXCursor_CXXMethod || kind == CXCursor_ConversionFunction ||
           kind == CXCursor_Constructor || kind == CXCursor_Destructor || kind == CXCursor_FunctionTemplate;
}

// Whether C++ supplies the body of special member `function`: one never
// declared, or defaulted. It runs those of the members and bases.
bool supplied(CXCursor function) {
    const CXCursorKind kind = clang_getCursorKind(function);
    return (kind == CXCursor_Constructor || kind == CXCursor_Destructor || kind == CXCursor_CXXMethod) &&
           clang_CXXMethod_isDefaulted(function) != 0;
}

// The destructors of the program that destroying an object of `type` runs.
void destructors_of(CXType type, CXCursor at, std::vector<Site>& sites, unsigned depth) {
    const std::optional<CXType> record = record_type(type);
    if (!record.has_value()) {
        return;
    }
    if (depth > kMaxExpressionDepth) {
        sites.push_back(Site{at});
        return;
    }
    for (const CXCursor member : special_members(*record)) {
        if (clang_getCursorKind(member) == CXCursor_Destructor && !library_function(member) && !supplied(member)) {
            sites.push_back(Site{at, member});
        }
    }
    for (const CXCursor part : parts_of(*record)) {
        destructors_of(clang_getCursorType(part), at, sites, depth + 1);
    }
}

void sites_of(CXCursor root, Extent extent, std::vector<Site>& sites, unsigned depth);

// The default member initializers an object of `type` may be initialized by.
void initializers_of(CXType type, Extent extent, std::vector<Site>& sites, unsigned depth) {
    std::vector<CXCursor> initializers;
    member_initializers(type, initializers, depth);
    for (const CXCursor initializer : initializers) {
        std::vector<Site> found;
        sites_of(initializer, extent, found, depth + 1);
        for (Site& site : found) {
            site.written = false;
            sites.push_back(site);
        }
    }
}

// The functions `call` runs: the one Clang resolved, or every candidate of a
// call it left overloaded, and what the default arguments it relies on call. A
// builtin of Clang's runs no code of the program.
void sites_of_call(CXCursor call, Extent extent, std::vector<Site>& sites, unsigned depth) {
    if (overflow_builtin(call).has_value()) {
        return;
    }
    const CXCursor callee = resolved_callee(call);
    if (clang_getCursorKind(callee) == CXCursor_OverloadedDeclRef) {
        for (unsigned index = 0; index < clang_getNumOverloadedDecls(callee); ++index) {
            sites.push_back(Site{call, clang_getOverloadedDecl(callee, index)});
        }
        return;
    }
    sites.push_back(Site{call, callee});
    if (!is_function(callee)) {
        return;
    }
    for (int index = 0; index < call_argument_count(call, callee); ++index) {
        const CXCursor argument = call_argument(call, callee, static_cast<unsigned>(index));
        if (!is_default_argument(argument)) {
            continue;
        }
        const auto initializer = default_argument_of(callee, static_cast<unsigned>(index));
        std::vector<Site> found;
        if (initializer.has_value()) {
            sites_of(*initializer, extent, found, depth + 1);
        }
        for (Site& site : found) {
            site.written = false;
            sites.push_back(site);
        }
    }
}

// What `root` itself runs, the parts it holds left out.
void sites_at(CXCursor root, Extent extent, std::vector<Site>& sites, unsigned depth) {
    const CXCursorKind kind = clang_getCursorKind(root);
    if (kind == CXCursor_CallExpr) {
        sites_of_call(root, extent, sites, depth);
    }
    // The default member initializers a constructor runs are its own.
    const CXType type = clang_getCursorType(root);
    if ((kind == CXCursor_VarDecl && extent == Extent::Body) || kind == CXCursor_InitListExpr) {
        initializers_of(type, extent, sites, depth);
    }
    if (extent == Extent::Body && (kind == CXCursor_VarDecl || kind == CXCursor_ParmDecl || kind == CXCursor_CallExpr ||
                                   kind == CXCursor_InitListExpr)) {
        destructors_of(type, root, sites, depth);
    }
}

void sites_of(CXCursor root, Extent extent, std::vector<Site>& sites, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        sites.push_back(Site{root});
        return;
    }
    const CXCursorKind kind = clang_getCursorKind(root);
    // An operand C++ does not evaluate.
    if (kind == CXCursor_UnaryExpr) {
        return;
    }
    sites_at(root, extent, sites, depth);
    // A parameter's default argument is evaluated by the caller.
    if (kind == CXCursor_ParmDecl) {
        return;
    }
    for (const CXCursor child : children_of(root)) {
        const bool closure_body = kind == CXCursor_LambdaExpr && clang_getCursorKind(child) == CXCursor_CompoundStmt;
        if (extent == Extent::Body || !closure_body) {
            sites_of(child, extent, sites, depth + 1);
        }
    }
}

bool owns_elements(source::RepresentationKind kind) {
    return kind == source::RepresentationKind::Vector || kind == source::RepresentationKind::String;
}

// Whether a value of `type` gives access to storage of another object: a
// pointer, a reference or a view, or an object that may hold one.
bool gives_access(CXType type, unsigned depth) {
    const CXType canonical = clang_getCanonicalType(type);
    if (canonical.kind == CXType_ConstantArray) {
        return gives_access(clang_getArrayElementType(canonical), depth + 1);
    }
    if (canonical.kind != CXType_Record) {
        return canonical.kind == CXType_Pointer || canonical.kind == CXType_LValueReference ||
               canonical.kind == CXType_RValueReference;
    }
    if (depth > kMaxExpressionDepth) {
        return true;
    }
    const CXCursor declaration = clang_getTypeDeclaration(canonical);
    if (declared_in_std(declaration)) {
        using Kind = source::RepresentationKind;
        const Kind kind = library_kind(declaration);
        const bool holds = owns_elements(kind) || kind == Kind::Optional || kind == Kind::Expected ||
                           kind == Kind::Variant || kind == Kind::Pair || kind == Kind::Tuple || kind == Kind::StdArray;
        if (!holds) {
            return true;
        }
        for (int index = 0; index < clang_Type_getNumTemplateArguments(canonical); ++index) {
            const CXType argument = clang_Type_getTemplateArgumentAsType(canonical, static_cast<unsigned>(index));
            const bool allocator = index > 0 && owns_elements(kind);
            if (argument.kind != CXType_Invalid && !allocator && gives_access(argument, depth + 1)) {
                return true;
            }
        }
        return false;
    }
    return clang_Cursor_isNull(clang_getCursorDefinition(declaration)) != 0 ||
           std::ranges::any_of(parts_of(canonical),
                               [&](CXCursor part) { return gives_access(clang_getCursorType(part), depth + 1); });
}

// Whether the elements of a container are all that `argument` gives access to: it
// designates one or a part of one, or is a pointer, an iterator or a view the
// container yields. C++ gives no way from an element back to the object that owns
// it. `lent` gains the container and the views it is reached through; a view that
// was assigned to is followed further where its state is known (`keep_referents`).
bool lends_elements(CXCursor argument, bool by_reference, std::unordered_set<unsigned>& lent) {
    bool elements = false;
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        argument = strip_parens(argument);
        const CXCursorKind kind = clang_getCursorKind(argument);
        const CXType type = clang_getCanonicalType(clang_getCursorType(argument));
        if (const std::optional<SequenceCall> call = sequence_call(argument)) {
            const bool view = call->family == source::RepresentationKind::Span;
            if ((!view && !owns_elements(call->family)) || (call->constructor && (!view || call->arguments.empty()))) {
                break;
            }
            // An assignment, for one, yields the container it assigned to.
            elements = elements || view || library_kind(clang_getTypeDeclaration(type)) != call->family;
            argument = call->constructor ? call->arguments.front() : call->object;
            continue;
        }
        const std::vector<CXCursor> children = children_of(argument);
        const bool member = kind == CXCursor_MemberRefExpr &&
                            clang_getCursorKind(clang_getCursorReferenced(argument)) == CXCursor_FieldDecl;
        if ((member || kind == CXCursor_ArraySubscriptExpr) && !children.empty()) {
            argument = children.front();
            continue;
        }
        if (kind != CXCursor_DeclRefExpr) {
            break;
        }
        const CXCursor declaration = clang_getCursorReferenced(argument);
        const source::RepresentationKind named = library_kind(clang_getTypeDeclaration(type));
        const CXTypeKind declared = clang_getCanonicalType(clang_getCursorType(declaration)).kind;
        const bool reference = declared == CXType_LValueReference || declared == CXType_RValueReference;
        const bool view = named == source::RepresentationKind::Span && (elements || !by_reference);
        if (view || (elements && !reference && owns_elements(named))) {
            lent.insert(clang_hashCursor(declaration));
        }
        if (!reference && owns_elements(named)) {
            return elements;
        }
        // A reference is another name for what it is bound to, and a view gives
        // access to what it was made of.
        const CXCursor made = clang_getCursorKind(declaration) == CXCursor_VarDecl
                                  ? clang_Cursor_getVarDeclInitializer(declaration)
                                  : clang_getNullCursor();
        if (clang_Cursor_isNull(made) != 0 || (!view && (!reference || is_prvalue(made)))) {
            break;
        }
        elements = elements || view;
        argument = made;
    }
    return false;
}

// Whether an expression in `root` moves on the storage of a container `held`
// lists by its declaration.
bool moves_from(CXCursor root, const std::unordered_set<unsigned>& held) {
    if (const std::optional<CXCursor> moved = moved_operand_of(root)) {
        std::unordered_set<unsigned> named;
        record_storage(*moved, named);
        return std::ranges::any_of(named, [&](unsigned declaration) { return held.contains(declaration); });
    }
    return std::ranges::any_of(children_of(root), [&](CXCursor child) { return moves_from(child, held); });
}

// The variable a `return` of `operand` names alone, whose object C++ may make
// the result in place of, or moves into it, past the constructor either calls.
CXCursor handed_on(CXCursor operand) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        operand = strip_parens(operand);
        if (clang_getCursorKind(operand) != CXCursor_CallExpr || clang_Cursor_getNumArguments(operand) != 1 ||
            clang_getCursorKind(clang_getCursorReferenced(operand)) != CXCursor_Constructor) {
            break;
        }
        operand = clang_Cursor_getArgument(operand, 0);
    }
    return clang_getCursorKind(operand) == CXCursor_DeclRefExpr ? clang_getCursorReferenced(operand)
                                                                : clang_getNullCursor();
}

} // namespace

UnsafeEffects::UnsafeEffects(CXIndex index, std::string prefix,
                             const std::vector<Selection::RecordedFunction>& recorded)
    : index_(index),
      prefix_(std::move(prefix)) {
    for (const Selection::RecordedFunction& function : recorded) {
        recorded_.insert_or_assign(function.usr, function.unsafe);
    }
}

// Look for a reference, not just a call: the program can also take the
// setter's address. The handler is process-wide and may already be installed
// on entry. Scan once per unit, including declarations after the caller.
bool UnsafeEffects::may_install_new_handler(CXCursor at) {
    if (!new_handler_) {
        bool found = false;
        const auto reference = [](CXCursor item, CXCursor, CXClientData data) {
            if (clang_getCursorKind(item) == CXCursor_DeclRefExpr) {
                const CXCursor target = clang_getCursorReferenced(item);
                if (clang_getCursorKind(target) == CXCursor_FunctionDecl &&
                    take(clang_getCursorSpelling(target)) == "set_new_handler" && declared_in_std(target)) {
                    *static_cast<bool*>(data) = true;
                    return CXChildVisit_Break;
                }
            }
            return CXChildVisit_Recurse;
        };
        const bool complete = visit_declarations(index_, clang_Cursor_getTranslationUnit(at), reference, &found);
        new_handler_ = !complete || found;
    }
    return *new_handler_;
}

bool UnsafeEffects::of(CXCursor function) {
    return known(function).effects;
}

const UnsafeEffects::Known& UnsafeEffects::known(CXCursor function) {
    const std::string key = key_of(function);
    if (const auto found = known_.find(key); found != known_.end()) {
        return found->second;
    }
    struct Node {
        Known known;
        std::vector<std::string> runs;
    };
    std::map<std::string, Node> nodes;
    std::vector<CXCursor> pending{function};
    while (!pending.empty()) {
        const CXCursor current = pending.back();
        pending.pop_back();
        const std::string current_key = key_of(current);
        if (nodes.contains(current_key) || known_.contains(current_key)) {
            continue;
        }
        Node& node = nodes[current_key];
        const auto holds = [&](std::string clause) {
            node.known = Known{true, clang_Cursor_isNull(current) != 0 ? std::string() : qualified_name_of(current),
                               std::move(clause)};
        };
        if (prefix_.empty()) {
            continue;
        }
        // What is called by no name Clang resolves, and a function it gives no
        // identity, cannot be told apart from one that holds an unsafe block.
        if (current_key.empty() || !is_function(current)) {
            holds("is not known to run no unsafe block");
            continue;
        }
        if (const auto record = recorded_.find(current_key); record != recorded_.end()) {
            if (record->second.has_value()) {
                holds("rests on the unsafe block at " + record->second->file + ":" +
                      std::to_string(record->second->line) + ", as the interface of its unit records");
            }
            continue;
        }
        // No C++L construct, an unsafe block included, stands in a system
        // header, and the projector's own declarations never run.
        const CXCursor definition = clang_getCursorDefinition(current);
        if (library_function(clang_Cursor_isNull(definition) != 0 ? current : definition) ||
            take(clang_getCursorSpelling(current)).starts_with(prefix_) || abstract_member(current)) {
            continue;
        }
        std::vector<Site> sites;
        const CXCursor record = clang_getCursorSemanticParent(current);
        const CXCursorKind kind = clang_getCursorKind(current);
        if (supplied(current)) {
            for (const CXCursor part : parts_of(clang_getCanonicalType(clang_getCursorType(record)))) {
                const std::optional<CXType> type = record_type(clang_getCursorType(part));
                for (const CXCursor member : type ? special_members(*type) : std::vector<CXCursor>{}) {
                    if ((clang_getCursorKind(member) == CXCursor_Destructor) == (kind == CXCursor_Destructor)) {
                        sites.push_back(Site{current, member});
                    }
                }
            }
        } else if (clang_Cursor_isNull(definition) != 0) {
            // A function of another unit is known by the interface recording it.
            holds("has no body in this unit, and no interface records what its contract rests on");
            continue;
        } else if (const std::vector<CXCursor> blocks = unsafe_blocks_in(definition, prefix_); !blocks.empty()) {
            holds("holds " + first_block(blocks, prefix_).what);
            continue;
        } else {
            sites_of(definition, Extent::Body, sites, 0);
        }
        if (kind == CXCursor_Constructor) {
            for (const CXCursor constructor : implicit_constructors(definition)) {
                sites.push_back(Site{current, constructor});
            }
            initializers_of(clang_getCursorType(record), Extent::Body, sites, 0);
        }
        if (kind == CXCursor_Destructor) {
            for (const CXCursor part : parts_of(clang_getCanonicalType(clang_getCursorType(record)))) {
                destructors_of(clang_getCursorType(part), current, sites, 0);
            }
        }
        for (const Site& site : sites) {
            node.runs.push_back(key_of(site.function));
            pending.push_back(site.function);
        }
    }
    for (bool grew = true; grew;) {
        grew = false;
        for (auto& entry : nodes) {
            Node& node = entry.second;
            for (const std::string& run : node.runs) {
                if (node.known.effects) {
                    break;
                }
                const auto here = nodes.find(run);
                const auto before = known_.find(run);
                const Known* other = here != nodes.end()      ? &here->second.known
                                     : before != known_.end() ? &before->second
                                                              : nullptr;
                if (other != nullptr && other->effects) {
                    node.known = *other;
                    grew = true;
                }
            }
        }
    }
    for (auto& entry : nodes) {
        known_.emplace(entry.first, std::move(entry.second.known));
    }
    return known_.at(key);
}

UnsafeRun UnsafeEffects::run_of(CXCursor at, CXCursor function) {
    const std::string name = is_function(function) ? "'" + qualified_name_of(function) + "'" : "what the call names";
    const Known& why = known(function);
    const std::string holder = why.holder.empty() ? "what it calls" : "'" + why.holder + "'";
    return UnsafeRun{"the call of " + name + " at " + describe_location(at),
                     holder == name || !is_function(function) ? name + " " + why.clause
                                                              : name + " runs " + holder + ", which " + why.clause};
}

std::optional<UnsafeRun> UnsafeEffects::run_in(CXCursor root) {
    if (const std::vector<CXCursor> blocks = unsafe_blocks_in(root, prefix_); !blocks.empty()) {
        return first_block(blocks, prefix_);
    }
    std::vector<Site> sites;
    sites_of(root, Extent::Body, sites, 0);
    const auto found = std::ranges::find_if(sites, [&](const Site& site) { return of(site.function); });
    return found == sites.end() ? std::nullopt : std::optional<UnsafeRun>(run_of(found->at, found->function));
}

std::vector<UnsafeEffects::Call> UnsafeEffects::calls_at(CXCursor expression) {
    std::vector<Site> sites;
    sites_at(expression, Extent::Evaluation, sites, 0);
    std::vector<Call> calls;
    for (const Site& site : sites) {
        if (of(site.function)) {
            calls.push_back(Call{site.at, site.function, site.written});
        }
    }
    return calls;
}

// A `return` hands on the variable it names alone, or what a call makes for it.
// A lambda's `return` is its own.
bool UnsafeEffects::returns_held(CXCursor root, std::unordered_set<unsigned>& held, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return true;
    }
    const CXCursorKind kind = clang_getCursorKind(root);
    if (kind == CXCursor_LambdaExpr) {
        return false;
    }
    const std::vector<CXCursor> children = children_of(root);
    if (kind == CXCursor_ReturnStmt) {
        const CXCursor named = children.empty() ? clang_getNullCursor() : handed_on(children.front());
        return holds_made(root) || moves_from(root, held) || held.contains(clang_hashCursor(named));
    }
    if (kind == CXCursor_VarDecl && holds_declared(root, clang_Cursor_getVarDeclInitializer(root), held)) {
        held.insert(clang_hashCursor(root));
    }
    // An assignment moves the storage of a container on.
    if (kind == CXCursor_CallExpr && moves_from(root, held)) {
        held.merge(named_declarations(root));
    }
    return std::ranges::any_of(children, [&](CXCursor child) { return returns_held(child, held, depth + 1); });
}

bool UnsafeEffects::holds_result(CXCursor function) {
    if (!of(function)) {
        return false;
    }
    const std::string key = key_of(function);
    if (const auto found = holds_result_.find(key); found != holds_result_.end()) {
        return found->second;
    }
    // What a recursive call returns is taken to be such an object.
    holds_result_.emplace(key, true);
    const CXCursor definition = clang_getCursorDefinition(function);
    bool holds = !is_function(function) || clang_getCursorKind(function) == CXCursor_Constructor ||
                 clang_Cursor_isNull(definition) != 0;
    if (!holds) {
        std::unordered_set<unsigned> held = escaped_locals(definition);
        HeldStorage kept;
        kept_by(definition, kept);
        held.merge(kept.declarations());
        for (const CXCursor block : unsafe_blocks_in(definition, prefix_)) {
            held.merge(named_declarations(block));
        }
        for (bool grew = true; grew && !holds;) {
            const std::size_t before = held.size();
            holds = returns_held(definition, held);
            grew = held.size() != before;
        }
    }
    holds_result_[key] = holds;
    return holds;
}

bool UnsafeEffects::holds_declared(CXCursor declaration, CXCursor initializer,
                                   const std::unordered_set<unsigned>& held) {
    const CXTypeKind kind = clang_getCanonicalType(clang_getCursorType(declaration)).kind;
    const bool reference = kind == CXType_LValueReference || kind == CXType_RValueReference;
    if (clang_Cursor_isNull(initializer) != 0 ||
        (kind != CXType_Record && kind != CXType_ConstantArray && !reference)) {
        return false;
    }
    if (holds_made(initializer) || moves_from(initializer, held)) {
        return true;
    }
    std::unordered_set<unsigned> named;
    if (reference) {
        record_storage(initializer, named);
    }
    return std::ranges::any_of(named, [&](unsigned bound) { return held.contains(bound); });
}

bool UnsafeEffects::holds_made(CXCursor initializer) {
    std::vector<Site> sites;
    sites_of(initializer, Extent::Evaluation, sites, 0);
    return std::ranges::any_of(sites, [&](const Site& site) {
        // An expression nested too deeply to follow names no call.
        return clang_getCursorKind(site.at) != CXCursor_CallExpr ||
               (clang_getCanonicalType(clang_getCursorType(site.at)).kind == CXType_Record &&
                holds_result(site.function));
    });
}

// `argument` initializes a parameter: `by_reference` where the parameter names
// the storage `argument` does, and otherwise a value giving access to storage
// (`gives_access`). A pointer, a view or a reference held in a variable gives
// access to what initialized it; a pointer to a local is formed by `&`, which
// `escaped_locals` follows for the whole body.
void UnsafeEffects::hand_over(CXCursor argument, bool by_reference, HeldStorage& kept, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        kept.objects.merge(named_declarations(argument));
        return;
    }
    argument = strip_parens(argument);
    if (lends_elements(argument, by_reference, kept.elements)) {
        return;
    }
    const bool named = !is_prvalue(argument);
    // An array handed as a pointer to its first element is handed whole.
    const bool array = clang_getCanonicalType(clang_getCursorType(argument)).kind == CXType_ConstantArray;
    if (named && (by_reference || array)) {
        record_storage(argument, kept.objects);
    }
    if (clang_getCursorKind(argument) == CXCursor_DeclRefExpr) {
        const CXCursor declaration = clang_getCursorReferenced(argument);
        if (clang_getCursorKind(declaration) != CXCursor_VarDecl ||
            !gives_access(clang_getCursorType(declaration), 0)) {
            return;
        }
        if (const CXCursor initializer = clang_Cursor_getVarDeclInitializer(declaration);
            clang_Cursor_isNull(initializer) == 0) {
            hand_over(initializer, true, kept, depth + 1);
        }
        return;
    }
    if (named && !gives_access(clang_getCursorType(argument), 0)) {
        return;
    }
    for (const CXCursor child : children_of(argument)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            hand_over(child, true, kept, depth + 1);
        }
    }
}

void UnsafeEffects::kept_by(CXCursor root, HeldStorage& kept, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        kept.objects.merge(named_declarations(root));
        return;
    }
    std::vector<Site> sites;
    sites_of(root, Extent::Body, sites, 0);
    for (const Site& site : sites) {
        if (clang_getCursorKind(site.at) != CXCursor_CallExpr || !of(site.function)) {
            continue;
        }
        if (!is_function(site.function)) {
            kept.objects.merge(named_declarations(site.at));
            continue;
        }
        const std::vector<CXCursor> parameters = parameters_of(site.function);
        for (std::size_t index = 0; index < parameters.size(); ++index) {
            const CXType declared = clang_getCursorType(parameters[index]);
            const bool by_reference = source::aliases_storage(passing_of(declared));
            const CXCursor argument = call_argument(site.at, site.function, static_cast<unsigned>(index));
            const CXType given = by_reference ? clang_getCursorType(argument) : declared;
            if (is_default_argument(argument) || ((!by_reference || is_prvalue(argument)) && !gives_access(given, 0))) {
                continue;
            }
            hand_over(argument, by_reference, kept, depth);
        }
        // The object a member function runs on, and what a closure's body the
        // call runs hands on in turn.
        const std::vector<CXCursor> children = children_of(site.at);
        if (operator_form(site.at, site.function)) {
            hand_over(clang_Cursor_getArgument(site.at, 0), true, kept, depth);
        } else if (has_implicit_object(site.function) && !children.empty() &&
                   clang_getCursorKind(children.front()) == CXCursor_MemberRefExpr) {
            const std::optional<CXCursor> object = accessed_object(children.front());
            if (!object.has_value()) {
                kept.objects.merge(named_declarations(children.front()));
            } else if (clang_Cursor_isNull(*object) == 0) {
                hand_over(*object, true, kept, depth);
            }
        }
        if (closure_record(clang_getCursorSemanticParent(site.function))) {
            if (const CXCursor body = clang_getCursorDefinition(site.function); clang_Cursor_isNull(body) == 0) {
                kept_by(body, kept, depth + 1);
            }
        }
    }
}

void UnsafeEffects::states_capability(std::size_t offset, std::uint32_t position) {
    capabilities_[offset].insert(position);
}

bool UnsafeEffects::owes_capability(CXCursor function, std::uint32_t position,
                                    const std::vector<std::size_t>* verified) const {
    // An instantiation states what its template does, where that is written.
    const CXCursor written = specialized_template(function).value_or(function);
    bool known = false;
    for (const CXCursor declaration :
         {function, clang_getCanonicalCursor(function), clang_getCursorDefinition(function), written,
          clang_getCanonicalCursor(written), clang_getCursorDefinition(written)}) {
        if (clang_Cursor_isNull(declaration) != 0) {
            continue;
        }
        const std::size_t offset = physical_offset(declaration);
        known = known || (verified != nullptr && std::ranges::contains(*verified, offset));
        if (const auto stated = capabilities_.find(offset);
            stated != capabilities_.end() && stated->second.contains(position)) {
            return true;
        }
    }
    return !known;
}

std::string UnsafeEffects::key_of(CXCursor function) {
    return clang_Cursor_isNull(function) != 0 ? std::string() : symbol_of(clang_getCanonicalCursor(function));
}

} // namespace cppl::clangbridge::detail
