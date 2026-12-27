#include "access.hpp"
#include "aggregate_values.hpp"
#include "call_objects.hpp"
#include "closures.hpp"
#include "constructors.hpp"
#include "continuation.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "decompositions.hpp"
#include "defaulted_members.hpp"
#include "effect_events.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "refinement_scope.hpp"
#include "refinements.hpp"
#include "refused_constructs.hpp"
#include "sequences.hpp"
#include "smart_pointers.hpp"
#include "statements.hpp"
#include "static_storage.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// Local declarations in a verified body (SPEC.md 12.8, 12.9, 12.10): a local's
// first version, a reference bound to the place its initializer names, and an
// aggregate local tracked as one place per scalar member, each owing its
// declared refinement where it is initialized.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::strip_parens;
using bridge::take;

// The scalar places an aggregate initializer establishes, in declaration
// order, following members that are themselves aggregates into their own
// members (SPEC.md 12.10).
//
// A nested member is not one value: it is the places its own members are,
// reached by a longer path. `s.i.v` and `s.items[0]` are places exactly as
// `s.a` is, which is why this collects leaves rather than stopping at the
// first structural member. Returns the reason on refusal.
std::optional<std::string> BodyLowering::collect_leaves(const Type& type, CXCursor initializer,
                                                        const std::string& written,
                                                        const std::vector<PlaceStep>& prefix,
                                                        std::vector<AggregateLeaf>& leaves, CXType object) {
    if (source::is_product(type.representation.kind)) {
        return product_leaves(type, object, initializer, written, prefix, leaves);
    }
    // A std::optional, a std::variant or a std::expected is one place, given
    // its value as a local of its type is (sum_members.cpp).
    if (aggregates::held_whole(type)) {
        leaves.push_back(AggregateLeaf{prefix, type, initializer, written, false, false, std::nullopt});
        leaves.back().written = object;
        return std::nullopt;
    }
    const bool array = type.representation.kind == source::RepresentationKind::Array ||
                       type.representation.kind == source::RepresentationKind::StdArray;
    if (const std::optional<CXCursor> whole = prefix.empty() ? std::nullopt : given_whole(type, initializer)) {
        return whole_leaves(type, *whole, written, prefix, leaves);
    }
    if (auto refusal = untracked_aggregate(type, written, prefix)) {
        return refusal;
    }
    // Only a form whose effect on every member is visible here can be
    // tracked. Default initialization, a constructor call and any other
    // form leave at least one member holding a value this body cannot
    // state, and a tracked member at an unconstrained value would read as
    // though it held one. A nested member whose braces are left out takes
    // the elements that follow, as C++ matches them (`positional_leaves`).
    const CXCursor list = aggregates::braced_list(initializer);
    if (clang_getCursorKind(list) != CXCursor_InitListExpr) {
        return "'" + written + "' of type '" + type.spelling +
               "' is not initialized by an aggregate initializer, so this body cannot state what each member holds";
    }
    const auto record_type = clang_getCanonicalType(clang_getCursorType(list));
    if (!array && record_type.kind == CXType_Record && effectful_base_construction(record_type))
        return "'" + written + "' needs explicit verified base construction, not memberwise aggregate initialization";
    const std::vector<CXCursor> elements = children_of(list);
    if (std::ranges::any_of(elements, designated_element)) {
        return designated_leaves(list, type, written, prefix, leaves);
    }
    // Each base the record holds the members of is initialized first, in the
    // order the bases are declared, from an element of its own (C++
    // [dcl.init.aggr]): that element is followed into the base, whose members
    // stand among the record's where `base_positions` lists them, and the
    // record's own members, after every base's, are initialized from the
    // elements after the bases.
    std::size_t first = 0;
    std::size_t offset = 0;
    if (!array && !elements.empty()) {
        const CXType record = clang_getCanonicalType(clang_getCursorType(list));
        for (const CXType base : bridge::decomposed_bases(record)) {
            // A base no element is left for is value-initialized, as a member
            // left out is ([dcl.init.aggr]).
            const bool given = first < elements.size();
            const Type base_type = convert_type(base, 0, ReferenceModel::Opaque, refinements, DestructorModel::Scoped);
            // Which of its members a pair or a tuple lays out first is the
            // library's own choice.
            if (source::is_product(base_type.representation.kind)) {
                return "'" + written + "' of type '" + type.spelling + "' derives from '" + base_type.spelling +
                       "', a class of the library's whose initialization as a base is not modeled";
            }
            const std::optional<CXCursor> whole = given ? given_whole(base_type, elements[first]) : std::nullopt;
            if (given && !whole && clang_getCursorKind(strip_parens(elements[first])) != CXCursor_InitListExpr) {
                return "'" + written + "' of type '" + type.spelling + "' initializes its base '" +
                       take(clang_getTypeSpelling(base)) +
                       "' without braces of its own, and an initializer that leaves out a base's braces is not "
                       "modeled";
            }
            const std::size_t members = base_type.representation.components.size();
            // A member of the base the model leaves out would shift every one
            // after it to another's place (SPEC.md CLASS-015).
            if (!base_type.representation.rejection.empty() || members != bridge::record_fields(base).size()) {
                return "'" + written + "' of type '" + type.spelling + "' initializes its base '" +
                       take(clang_getTypeSpelling(base)) + "', whose members are not all modeled" +
                       (base_type.representation.rejection.empty() ? "" : ": " + base_type.representation.rejection);
            }
            offset += members;
            if (members != 0) {
                const std::optional<std::vector<std::size_t>> positions = bridge::base_positions(base, record);
                if (!positions.has_value() || positions->size() != members) {
                    return "'" + written + "' of type '" + type.spelling + "' holds the members of its base '" +
                           take(clang_getTypeSpelling(base)) + "' where this implementation does not place them";
                }
                std::vector<AggregateLeaf> inherited;
                if (auto refusal =
                        whole   ? whole_leaves(base_type, *whole, written, prefix, inherited)
                        : given ? collect_leaves(base_type, elements[first], written, prefix, inherited)
                                : left_out(base, base_type, written, prefix, 0, false,
                                           "'" + written + "' of type '" + type.spelling + "' leaves out its base '" +
                                               take(clang_getTypeSpelling(base)) + "', and leaves ",
                                           inherited)) {
                    return refusal;
                }
                // The base's member `i` is the record's member `positions[i]`.
                for (AggregateLeaf& leaf : inherited) {
                    if (leaf.path.size() <= prefix.size() || leaf.path[prefix.size()].index >= members) {
                        return "'" + written + "' of type '" + type.spelling + "' initializes a member of its base '" +
                               take(clang_getTypeSpelling(base)) + "' this implementation does not place";
                    }
                    PlaceStep& step = leaf.path[prefix.size()];
                    step.index = static_cast<std::uint32_t>((*positions)[step.index]);
                    leaves.push_back(std::move(leaf));
                }
            }
            first += given ? 1 : 0;
        }
    }
    std::size_t next = first;
    if (auto refusal =
            positional_leaves(type, clang_getCursorType(list), elements, next, offset, written, prefix, leaves)) {
        return refusal;
    }
    if (next != elements.size()) {
        return "'" + written + "' of type '" + type.spelling + "' is initialized with more values than it has members";
    }
    return std::nullopt;
}

// The scalar places a value of `type` occupies, in declaration order, with
// no initializer to supply them.
//
// A by-value parameter arrives already holding a value the caller
// established, so what is enumerated here is where that value lives rather
// than how it was built -- which is the whole difference from
// `collect_leaves`. The structural rules are otherwise the same: a member
// that is itself an aggregate is followed into its own members, and a type
// this implementation does not model is refused rather than tracked, since
// an untracked member would read as an unconstrained value while still
// carrying its declared refinement.
//
// A member the body may not name is a place as any other: an object is copied,
// passed and handed on whole, and the functions of its class write what its
// private members hold. Where the body names a member, Clang has checked that
// it may.
std::optional<std::string> BodyLowering::collect_type_leaves(const Type& type, const std::string& written,
                                                             const std::vector<PlaceStep>& prefix,
                                                             std::vector<AggregateLeaf>& leaves) {
    const auto& components = type.representation.components;
    const bool array = type.representation.kind == source::RepresentationKind::Array ||
                       type.representation.kind == source::RepresentationKind::StdArray;
    if ((!source::has_fields(type.representation.kind) && !array) || components.empty() ||
        type.projections.size() != components.size()) {
        return "'" + written + "' has type '" + type.spelling + "', which is not modeled";
    }
    // A member the representation could not model is left out of its
    // components, so the components no longer stand at the positions
    // `field_index_of` numbers members by: the place of `s.x` would be
    // tracked under the number an access to the member before it resolves
    // to. Such a type is not tracked at all, rather than tracked with every
    // member after the gap under another member's name.
    if (const std::string& unmodeled = type.representation.rejection; !unmodeled.empty()) {
        return "'" + written + "' has type '" + type.spelling + "', which is not modeled: " + unmodeled;
    }
    if (prefix.size() >= kMaxPlaceDepth) {
        return "'" + written + "' nests deeper than this implementation tracks";
    }
    for (std::size_t member = 0; member < components.size(); ++member) {
        if (leaves.size() >= kMaxTrackedLeaves) {
            return "'" + written + "' has more tracked members than the proof resource limit allows";
        }
        const Type& member_type = type.projections[member];
        const std::string member_written = aggregates::component_spelling(written, type, member);
        std::vector<PlaceStep> path = prefix;
        path.push_back(aggregates::component_step(type, member));
        if (aggregates::nests(member_type)) {
            if (auto refusal = collect_type_leaves(member_type, member_written, path, leaves)) {
                return refusal;
            }
            continue;
        }
        if (member_type.kind == TypeKind::Unsupported) {
            return "member '" + member_written + "' has type '" + member_type.spelling + "', which is not modeled";
        }
        leaves.push_back(AggregateLeaf{std::move(path), member_type, clang_getNullCursor(), member_written, false,
                                       false, std::nullopt});
    }
    return std::nullopt;
}

namespace {

// Whether `declaration` default-initializes what it declares (C++ [dcl.init]):
// it is written with no initializer at all, `T x;`, and what runs is no
// initializer or the default constructor C++ calls for it. `T x{}` and
// `T x = T()` value-initialize instead, and are not this.
bool default_initializes(CXCursor declaration, CXCursor initializer) {
    if (clang_Cursor_isNull(initializer) == 0) {
        const CXCursor constructor = clang_getCursorReferenced(strip_parens(initializer));
        if (clang_getCursorKind(strip_parens(initializer)) != CXCursor_CallExpr ||
            clang_getCursorKind(constructor) != CXCursor_Constructor ||
            clang_CXXConstructor_isDefaultConstructor(constructor) == 0 ||
            clang_Cursor_getNumArguments(strip_parens(initializer)) != 0) {
            return false;
        }
    }
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(declaration);
    unsigned name_offset = 0;
    clang_getFileLocation(clang_getCursorLocation(declaration), nullptr, nullptr, nullptr, &name_offset);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(declaration), &tokens, &count);
    // An array bound after the name, `T x[N]`, is part of the declarator, so
    // only what stands outside its brackets can be an initializer.
    bool written = false;
    unsigned bracketed = 0;
    for (unsigned index = 0; index < count && !written; ++index) {
        unsigned offset = 0;
        clang_getFileLocation(clang_getTokenLocation(unit, tokens[index]), nullptr, nullptr, nullptr, &offset);
        const std::string spelled = take(clang_getTokenSpelling(unit, tokens[index]));
        if (offset <= name_offset) {
            continue;
        }
        if (spelled == "[") {
            ++bracketed;
        } else if (spelled == "]" && bracketed > 0) {
            --bracketed;
        } else if (bracketed == 0) {
            written = spelled == "=" || spelled == "{" || spelled == "(";
        }
    }
    clang_disposeTokens(unit, tokens, count);
    return !written;
}

} // namespace

// An aggregate local, tracked as one place per data member (SPEC.md 12.10).
//
// Each member is bound to the value its initializer supplies, at the member's
// own declared type, so a refined member owes its predicate here exactly as a
// refined local does. That is what makes `S{-5}` a proof obligation rather
// than a fact: the crossing happens at construction, where the value is
// known, instead of being supplied on a later read.
//
// Only a form whose construction is fully visible is admitted. Anything else
// is refused rather than tracked, because an untracked member would read as
// an unconstrained value while still carrying its declared refinement.
std::optional<Expr> BodyLowering::lower_aggregate(CXCursor declaration, const std::string& name, const Type& type,
                                                  const std::vector<CXCursor>& declared, std::size_t index,
                                                  const Continuation& next, const Locals& locals, unsigned depth) {
    return lower_object(
        declaration, name, type, locals,
        [&](const Locals& declaring) { return lower_declaration(declared, index + 1, next, declaring, depth); }, depth);
}

namespace {

// The refinements the object `named` names is declared with, where its name or
// its member's states them.
std::expected<std::vector<Refinement>, std::string> declared_refinements(CXCursor named, const RefinementScope& known) {
    const CXCursorKind kind = clang_getCursorKind(named);
    if (kind != CXCursor_DeclRefExpr && kind != CXCursor_MemberRefExpr) {
        return std::vector<Refinement>{};
    }
    auto resolved = value_refinements(clang_getCursorReferenced(named), known);
    if (!resolved) {
        return std::unexpected(std::move(resolved.error().message));
    }
    return std::move(*resolved);
}

// Whether `initializer` makes a new object: a prvalue, a braced list, or a
// construction written `T(a)`. A functional cast that runs no constructor may
// be one to a reference type, which names the object it converts.
bool makes_object(CXCursor initializer) {
    if (is_prvalue(initializer) || clang_Cursor_isNull(aggregates::braced_list(initializer)) == 0) {
        return true;
    }
    const CXCursor cast = strip_parens(initializer);
    if (clang_getCursorKind(cast) != CXCursor_CXXFunctionalCastExpr) {
        return false;
    }
    return std::ranges::any_of(children_of(cast), [](CXCursor child) {
        const CXCursor made = strip_parens(child);
        return clang_getCursorKind(made) == CXCursor_CallExpr &&
               clang_getCursorKind(clang_getCursorReferenced(made)) == CXCursor_Constructor;
    });
}

// Whether `named` selects an element outside its array's extent: there is no
// such object, and naming it is undefined whatever is read through the name (C++ [expr.sub], [expr.add]).
bool outside_extent(CXCursor named) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        named = strip_parens(named);
        const std::vector<CXCursor> children = children_of(named);
        CXCursor array = clang_getNullCursor();
        CXCursor position = clang_getNullCursor();
        long long extent = -1;
        if (const std::optional<SequenceCall> call = sequence_call(named)) {
            if (call->constructor || call->arguments.size() != 1) {
                return true;
            }
            array = call->object;
            position = call->arguments.front();
            const CXCursor record = clang_getTypeDeclaration(clang_getCanonicalType(clang_getCursorType(array)));
            if (clang_Cursor_getTemplateArgumentKind(record, 1) == CXTemplateArgumentKind_Integral) {
                extent = clang_Cursor_getTemplateArgumentValue(record, 1);
            }
        } else if (clang_getCursorKind(named) == CXCursor_ArraySubscriptExpr && children.size() == 2) {
            array = strip_parens(children[0]);
            position = children[1];
            extent = clang_getArraySize(clang_getCanonicalType(clang_getCursorType(array)));
        } else if (clang_getCursorKind(named) == CXCursor_MemberRefExpr && !children.empty()) {
            named = original_base_object(children.front());
            continue;
        } else {
            return false;
        }
        const std::optional<std::uint32_t> index = constant_index_of(position);
        if (!index || extent < 0 || static_cast<long long>(*index) >= extent) {
            return true;
        }
        named = array;
    }
    return true;
}

} // namespace

// A reference to an object holds no storage of its own: every access through
// it resolves to the object it is bound to (`bound_object`), which this body
// tracks or reads as the parameter it is. A reference bound to a temporary
// extends the temporary's lifetime to its own, so it names an object of its
// own, initialized as a local is (C++ [dcl.init.ref], [class.temporary],
// SPEC.md 12.9).
std::optional<Expr> BodyLowering::lower_object_reference(CXCursor declaration, const std::string& name,
                                                         const Type& type, const Locals& locals, const Branch& rest,
                                                         unsigned depth) {
    const CXCursor initializer = clang_Cursor_getVarDeclInitializer(declaration);
    const std::optional<BoundObject> bound = bound_object(declaration);
    if (!bound) {
        const auto unqualified = [](CXType written) {
            return clang_getUnqualifiedType(clang_getCanonicalType(written));
        };
        const bool temporary =
            clang_Cursor_isNull(initializer) == 0 && !bridge::handed_upcast(initializer).has_value() &&
            makes_object(initializer) &&
            clang_equalTypes(
                unqualified(clang_getCursorType(strip_parens(initializer))),
                unqualified(clang_getPointeeType(clang_getCanonicalType(clang_getCursorType(declaration))))) != 0;
        if (!temporary) {
            return reject("reference '" + name +
                          "' must bind a local, a parameter, the implicit object or what a pointer parameter "
                          "designates, or a member or an element of one, of its own type; this reference binding is "
                          "not modeled");
        }
        return lower_object(declaration, name, type, locals, rest, depth);
    }
    const ResolvedAccess& object = bound->access;
    const bool tracked = bound->selected() || object.receiver ||
                         signature.position_of(object.declaration).has_value() ||
                         find_local(locals, object.declaration).has_value() ||
                         aggregates::tracked_inside(locals, object.declaration, object.path);
    if (!tracked) {
        if (std::optional<std::string> shared = shared_storage_refusal(object.declaration)) {
            return reject(std::move(*shared));
        }
        return reject("reference '" + name + "' names '" + aggregates::spelled_access(object.declaration, object.path) +
                      "', which is not an object this body tracks member by member");
    }
    if (!bound->selected() && outside_extent(bound->named)) {
        return reject("reference '" + name + "' names an element of '" +
                      aggregates::spelled_access(object.declaration, object.path) +
                      "' outside its extent, which is undefined (SPEC.md DEFINEDBEHAVIOR-006)");
    }
    if (refinements != nullptr) {
        auto stated = value_refinements(declaration, *refinements);
        if (!stated) {
            return reject(stated.error().message);
        }
        auto held = declared_refinements(bound->named, *refinements);
        if (held && held->empty()) {
            held = selected_refinements(object);
        }
        if (!held) {
            return reject(held.error());
        }
        // The object owes what its own declaration states, at every write
        // through either name. What only the reference states is nothing a
        // write through the object's name would owe.
        if (!stated->empty() && *stated != *held) {
            return reject("reference '" + name +
                          "' states a refinement the object it names is not declared with, which is not modeled; "
                          "declare the object itself at that type (SPEC.md Annex I.6)");
        }
    }
    return bound->selected() ? lower_selected_reference(declaration, name, *bound, locals, rest) : rest(locals);
}

// The aggregate object `declaration` declares, its leaves tracked from its
// initializer, then `rest` with them in scope.
std::optional<Expr> BodyLowering::lower_object(CXCursor declaration, const std::string& name, const Type& type,
                                               const Locals& locals, const Branch& rest, unsigned depth,
                                               std::optional<CXCursor> given) {
    // An object whose type, or a member's, states a refinement of the whole
    // owes it of the value its initialization leaves, by whichever route, as a
    // refined scalar local does, and again at every write (SPEC.md Annex I.6,
    // refined_objects.cpp).
    Type object = type;
    if (refinements != nullptr) {
        auto resolved = value_refinements(declaration, *refinements);
        if (!resolved) {
            return reject(resolved.error().message);
        }
        object.refinements = std::move(*resolved);
    }
    register_refined_object(declaration, object);
    const Branch initialized = [&](const Locals& declaring) -> std::optional<Expr> {
        const bool scheduled = std::ranges::any_of(destructions, [&](const Destruction& item) {
            return clang_equalCursors(item.declaration, declaration) != 0;
        });
        // A data-free derived object can still be the source of a base
        // binding. Keep its lexical lifetime even without a cleanup.
        const bool base_source = object.representation.kind == source::RepresentationKind::Record &&
                                 object.projections.empty() &&
                                 bridge::record_has_base(clang_getCursorType(declaration));
        if (!scheduled && !base_source)
            return owing_objects(declaring, declaration, rest);
        Locals live = declaring;
        const auto version = next_version++;
        Local anchor{.declaration = declaration,
                     .version = version,
                     .type = boolean_type(),
                     .spelling = "lifetime of '" + name + "'"};
        anchor.lifetime_anchor = true;
        anchor.tracks_initialization = true;
        live.push_back(std::move(anchor));
        auto body = owing_objects(live, declaration, rest);
        if (!body)
            return std::nullopt;
        return bind(version, anonymous_place("lifetime of '" + name + "'"), boolean_literal(true, declaration),
                    std::move(*body), declaration, boolean_type());
    };
    // A local initialized from a whole value of its type -- a copy or a
    // move of another object, or a call's result -- takes each member from
    // that value rather than from an initializer per member (TRUST.md
    // TCB-AGGREGATE-001). One a condition selects is the arm this route takes
    // (selected_objects.cpp).
    const CXCursor initializer =
        given_object(given.value_or(clang_Cursor_getVarDeclInitializer(declaration)), chosen_arms);
    // A constructor the program provides initializes the local by its call
    // (SPEC.md CONTRACT-011).
    if (const std::optional<CXCursor> construction = local_construction(initializer, signature)) {
        return lower_constructed(declaration, name, *construction, locals, initialized, depth);
    }
    // An empty class does not require an invented scalar field. Only a
    // directly resolved effect-free initialization may enter this route;
    // a provided constructor above still runs its actual verified contract.
    const auto canonical = clang_getCanonicalType(clang_getCursorType(declaration));
    if (object.kind == TypeKind::Value && object.representation.kind == source::RepresentationKind::Record &&
        object.representation.rejection.empty() && object.representation.components.empty() &&
        object.projections.empty() && canonical.kind == CXType_Record && bridge::record_fields(canonical).empty() &&
        (!bridge::record_has_base(canonical) ||
         (bridge::base_decomposition(canonical).has_value() && !effectful_base_construction(canonical)))) {
        if (!object.refinements.empty())
            return reject("an empty refined record has no modeled whole-value introduction");
        if (!memberwise_default(canonical))
            return reject("empty record initialization has an unresolved constructor");
        const auto list = aggregates::braced_list(initializer);
        const bool empty_list = !clang_Cursor_isNull(list) && children_of(list).empty();
        if (!default_initializes(declaration, initializer) && !implicitly_value_initializes(initializer) && !empty_list)
            return reject("empty record initialization may run an unmodeled conversion or copy");
        return initialized(locals);
    }
    if (aggregates::initializes_whole(initializer)) {
        StructHooks hooks(*this);
        return aggregates::lower_initialization(hooks, declaration, name, type, initializer, locals,
                                                [&](const Locals& declaring) { return initialized(declaring); });
    }
    // An array is a record whose members are its elements, so a constant
    // index names a place exactly as a field name does. A variable index
    // does not: which place it names is not decided here, and deciding it
    // needs the extent obligation the capability model supplies.
    std::vector<AggregateLeaf> leaves;
    if (default_initializes(declaration, initializer)) {
        if (auto refusal = default_initialized(clang_getCursorType(declaration), type, name, leaves)) {
            return reject("local " + *refusal);
        }
        if (refines_an_object(object) && std::ranges::any_of(leaves, &AggregateLeaf::indeterminate)) {
            return reject("local '" + name + "' of type '" +
                          take(clang_getTypeSpelling(clang_getCursorType(declaration))) +
                          "', which states a refinement of the whole object, is default-initialized, leaving members "
                          "with no value its refinement could be owed of, which is not modeled");
        }
    } else if (implicitly_value_initializes(initializer)) {
        if (auto refusal = value_initialized(clang_getCursorType(declaration), type, name, leaves)) {
            return reject("local " + *refusal);
        }
    } else if (auto refusal = collect_leaves(type, initializer, name, {}, leaves, canonical)) {
        return reject("local " + *refusal);
    }

    Locals declaring = locals;
    std::vector<std::uint32_t> versions;
    std::vector<Expr> values;
    std::vector<std::size_t> entries;
    for (const AggregateLeaf& leaf : leaves) {
        // A member default initialization leaves indeterminate has a version
        // nothing states and a flag, false here, that each read owes
        // (SPEC.md DEFINEDBEHAVIOR-010, STORAGE-004).
        if (leaf.indeterminate) {
            entries.push_back(declaring.size());
            versions.push_back(next_version++);
            values.push_back(boolean_literal(false, declaration));
            declaring.push_back(Local{.declaration = declaration,
                                      .version = versions.back(),
                                      .type = leaf.type,
                                      .path = leaf.path,
                                      .spelling = leaf.spelling});
            declaring.back().assigned = false;
            declaring.back().initialization = declaring.size();
            declaring.push_back(Local{.declaration = declaration,
                                      .version = next_version++,
                                      .type = boolean_type(),
                                      .path = leaf.path,
                                      .spelling = "whether '" + leaf.spelling + "' has been assigned"});
            declaring.back().tracks_initialization = true;
            continue;
        }
        std::vector<std::size_t> invalidated;
        auto evaluated = initial_value(leaf, declaring, invalidated, declaration);
        if (!evaluated)
            return std::nullopt;
        if (!invalidated.empty())
            return reject("initializing '" + leaf.spelling +
                          "' has uncertain aliases; use a separate call "
                          "statement");
        if (!std::holds_alternative<Unsupported>(evaluated->node) && !same_modeled_value(leaf.type, evaluated->type)) {
            return reject("initializing '" + leaf.spelling + "' of type '" + leaf.type.spelling + "' from '" +
                          evaluated->type.spelling + "' is a conversion that is not modeled");
        }
        versions.push_back(next_version++);
        values.push_back(std::move(*evaluated));
        entries.push_back(declaring.size());
        declaring.push_back(Local{.declaration = declaration,
                                  .version = versions.back(),
                                  .type = leaf.type,
                                  .path = leaf.path,
                                  .spelling = leaf.spelling});
    }

    // The arguments of a pair or a tuple have been read (`initial_value`).
    if (!locals.unordered.has_value() && !end_unordered(declaring))
        return std::nullopt;
    std::optional<Expr> body = initialized(declaring);
    if (!body)
        return std::nullopt;
    // Innermost member last, so each member's version is established before
    // the body that reads it and the version order matches the binding order.
    for (std::size_t leaf = leaves.size(); leaf > 0; --leaf) {
        const std::size_t entry = entries[leaf - 1];
        if (leaves[leaf - 1].indeterminate) {
            const std::size_t flag = entry + 1;
            body = bind(declaring[flag].version, place_of(declaring, flag), std::move(values[leaf - 1]),
                        std::move(*body), declaration, boolean_type());
            body = unknown(declaring, entry, std::move(*body), declaration);
            continue;
        }
        body = bind(versions[leaf - 1], place_of(declaring, entry), std::move(values[leaf - 1]), std::move(*body),
                    declaration, leaves[leaf - 1].type);
    }
    return body;
}

std::optional<Expr> BodyLowering::lower_declaration(const std::vector<CXCursor>& declared, std::size_t index,
                                                    const Continuation& next, const Locals& locals, unsigned depth) {
    // Unsafe code may hold the address of what the declarator before declares,
    // from where its initializer made it (unsafe_calls.cpp).
    if (index > 0 &&
        held_where_made(declared[index - 1], clang_Cursor_getVarDeclInitializer(declared[index - 1]), locals)) {
        Locals held = locals;
        keep_object(declared[index - 1], held);
        return lower_declaration(declared, index, next, held, depth);
    }
    if (index == declared.size()) {
        return lower_statements(next, locals, depth + 1);
    }
    const CXCursor declaration = declared[index];
    // Each time a loop's body runs it declares an object of its own, in storage
    // no address kept before designates ([basic.stc.auto]).
    if (const unsigned made = clang_hashCursor(declaration); locals.kept.contains(made)) {
        Locals anew = locals;
        anew.kept.erase(made);
        return lower_declaration(declared, index, next, anew, depth);
    }
    const std::string name = take(clang_getCursorSpelling(declaration));
    // A declarator after the first is initialized while the locals those
    // before it declared are alive, so one that may end by an exception then
    // runs their destructors as it leaves (unwinding.cpp), and in a `try`
    // block enters a handler with what the declarators before it wrote.
    if (index > 0 && clang_equalCursors(excepting_declarator, declaration) == 0 && excepting(next, locals)) {
        if (const std::vector<Function::ExposedCall> sites = declarator_throwing_sites(declaration); !sites.empty()) {
            return lower_excepting(declaration, next, locals, sites, depth, [&] {
                const CXCursor enclosing = excepting_declarator;
                excepting_declarator = declaration;
                std::optional<Expr> lowered = lower_declaration(declared, index, next, locals, depth);
                excepting_declarator = enclosing;
                return lowered;
            });
        }
    }
    // Clang checks static assertions and resolves uses of names brought
    // into the block. Neither declaration executes at runtime.
    if (clang_getCursorKind(declaration) == CXCursor_StaticAssert) {
        return lower_declaration(declared, index + 1, next, locals, depth);
    }
    if (clang_getCursorKind(declaration) == CXCursor_UsingDeclaration) {
        return lower_declaration(declared, index + 1, next, locals, depth);
    }
    // A structured binding declaration names the members of an object
    // (decompositions.cpp).
    if (is_decomposition(declaration)) {
        return lower_decomposition(declared, index, next, locals, depth);
    }
    if (clang_getCursorKind(declaration) != CXCursor_VarDecl) {
        return reject("only variable declarations are modeled inside a verified body; found '" +
                      take(clang_getCursorKindSpelling(clang_getCursorKind(declaration))) + "'");
    }
    // Each init-declarator is a separate full-expression ([dcl.decl]).
    // The statement walk handles a single declaration. For several, start
    // each walk with the versions left by the preceding initializer.
    if (declared.size() > 1) {
        const auto replay = [&](const Locals& state) {
            return lower_declaration(declared, index, next, state, depth + 1);
        };
        const CXCursor initializer = clang_Cursor_getVarDeclInitializer(declaration);
        if (!signature.clause && clang_Cursor_isNull(initializer) == 0) {
            if (const auto selected = selected_operand(initializer, chosen_arms)) {
                return lower_selection(*selected, declaration, replay, locals, depth);
            }
        }
        const auto effects = nested_effects(declaration, locals);
        if (!effects) {
            return std::nullopt;
        }
        if (!effects->events.empty()) {
            return lower_effects(*effects, locals, depth, replay);
        }
    }
    // An invariant the loop lowering did not take is never read as a
    // statement of the body: that would drop it without a word. Nor is a
    // contradiction's block read anywhere but where it opens.
    if (!invariant_prefix.empty() && name.starts_with(invariant_prefix + "contradiction_")) {
        return reject("a claim that a path cannot occur was not read where it was written");
    }
    if (!invariant_prefix.empty() && name.starts_with(invariant_prefix)) {
        return reject("a loop invariant is attached only to a while or for loop whose body is a block");
    }
    // A thread-local local, `static` or not (thread_locals.cpp).
    if (clang_getCursorTLSKind(declaration) != CXTLS_None) {
        return lower_thread_local(declaration, name, declared, index, next, locals, depth);
    }
    const enum CX_StorageClass storage = clang_Cursor_getStorageClass(declaration);
    if (storage != CX_SC_None && storage != CX_SC_Auto) {
        if (const std::optional<std::string> refused = static_local_refusal(declaration, name)) {
            return reject(*refused);
        }
        // A constant of static storage: nothing runs where it is declared,
        // and each read is its value (expressions.cpp).
        return lower_declaration(declared, index + 1, next, locals, depth);
    }
    // A closure local, `auto f = [...](...) {...};` (closure_lowering.cpp).
    if (closure_lambda(declaration).has_value()) {
        return lower_closure(declared, index, next, locals, depth);
    }
    const CXType written = clang_getCursorType(declaration);
    const auto canonical = clang_getCanonicalType(written);
    if (scalar_lifetimes && canonical.kind == CXType_Pointer) {
        return allocate_scalar(declaration, locals, [&](const Locals& declaring) {
            return lower_declaration(declared, index + 1, next, declaring, depth);
        });
    }
    if (fixed_function_target(declaration)) {
        // The initializer only forms a function address. Each call resolves
        // the immutable binding by declaration identity (CLASS-007).
        return lower_declaration(declared, index + 1, next, locals, depth);
    }
    const bool reference = canonical.kind == CXType_LValueReference || canonical.kind == CXType_RValueReference;
    const CXType value_type = reference ? reference_value_type(written) : written;
    if (!reference && smart_pointer_kind(canonical) != source::RepresentationKind::None) {
        return lower_owner(declaration, locals, [&](const Locals& declaring) {
            return lower_declaration(declared, index + 1, next, declaring, depth);
        });
    }
    // Resolve all destruction that C++ runs, including an implicit derived
    // destructor which has no cursor/body of its own. An unresolved plan is
    // not the empty plan: it cannot authorize a scoped value representation.
    std::expected<std::vector<DestructionStep>, std::string> destruction = std::vector<DestructionStep>{};
    if (!reference)
        destruction = destruction_plan(written);
    if (!destruction)
        return reject("local '" + name + "': " + destruction.error());
    // A reference to an object destroys nothing, whatever its class does where
    // the object's own lifetime ends.
    const bool names_object = reference && bound_object(declaration).has_value();
    Type type =
        convert_type(value_type, 0, ReferenceModel::Opaque, refinements,
                     destruction->empty() && !names_object ? DestructorModel::Refused : DestructorModel::Scoped);
    if (!destruction->empty()) {
        if (auto untracked = untracked_receiver(value_type, type, *destruction))
            return reject("local '" + name + "' " + *untracked);
        if (auto refused = schedule_destruction(declaration, std::move(*destruction), name, next))
            return reject(std::move(*refused));
    }
    // A vector, a string or a span local is the root of a modeled sequence,
    // whose versions carry its length (RFC 0020 §3).
    if (!reference && source::is_sequence(type.representation.kind)) {
        return lower_sequence_declaration(declaration, name, type, declared, index, next, locals, depth);
    }
    // A verified body states a local as one modeled value under logical
    // versioning. A structural value has components rather than such a
    // value, so an aggregate local is tracked as one place per member
    // instead (SPEC.md 12.10): each member is storage of its own, with its
    // own version, and writing one leaves the others alone.
    // A std::optional, std::variant or std::expected is one modeled value:
    // its state and payloads are projections of it, established and replaced
    // whole by the summaries of its constructions and writes (SPEC.md
    // STDMODEL-003 to STDMODEL-005).
    const bool sum = source::is_sum(type.representation.kind);
    // CLASS-016. A direct upcast of a live, named local to a data-free
    // base needs no leaf mapping. The subsequent call still has the
    // static contract of the base and the ordinary dispatch checks.
    if (canonical.kind == CXType_LValueReference && clang_isConstQualifiedType(clang_getPointeeType(canonical)) &&
        type.kind == TypeKind::Value && type.representation.kind == source::RepresentationKind::Record &&
        type.representation.rejection.empty() && type.representation.components.empty() && type.projections.empty() &&
        bridge::record_fields(value_type).empty()) {
        const auto derived = bridge::upcast_operand(clang_Cursor_getVarDeclInitializer(declaration));
        if (derived && clang_getCursorKind(strip_parens(*derived)) == CXCursor_DeclRefExpr) {
            const auto named = clang_getCursorReferenced(strip_parens(*derived));
            const bool live = std::ranges::any_of(locals, [&](const Local& local) {
                return local.lifetime_anchor && !local.destroyed && clang_equalCursors(local.declaration, named) != 0;
            });
            if (live && bridge::record_fields(clang_getCursorType(named)).empty()) {
                if (refinements != nullptr) {
                    const auto stated = value_refinements(declaration, *refinements);
                    if (!stated || !stated->empty())
                        return reject("an empty base reference cannot introduce a refinement");
                }
                return lower_declaration(declared, index + 1, next, locals, depth);
            }
        }
    }
    if (type.kind == TypeKind::Value && reference && aggregates::structural(type)) {
        return lower_object_reference(
            declaration, name, type, locals,
            [&](const Locals& declaring) { return lower_declaration(declared, index + 1, next, declaring, depth); },
            depth);
    }
    if ((sum || type.kind == TypeKind::Unsupported) && !type.representation.rejection.empty()) {
        return reject("local '" + name + "' has type '" + type.spelling +
                      "', which is not modeled: " + type.representation.rejection);
    }
    // SPEC: STDMODEL-011. An array of extent zero has one empty product
    // value and no element places. Bind the value normally so a call that
    // initializes it still executes, with its preconditions and effects.
    const bool empty_array = !reference && type.representation.kind == source::RepresentationKind::StdArray &&
                             aggregates::structural(type) && type.projections.empty();
    if (empty_array)
        library_models.insert(type.representation.kind);
    if (type.kind == TypeKind::Value && !reference && !sum && !empty_array &&
        type.representation.kind != source::RepresentationKind::Pointer) {
        return lower_aggregate(declaration, name, type, declared, index, next, locals, depth);
    }
    if (type.kind == TypeKind::Unsupported || (type.kind == TypeKind::Value && !sum && !empty_array)) {
        return reject(unmodeled_local(declaration, name, type.spelling));
    }
    if (refinements != nullptr) {
        auto resolved = value_refinements(declaration, *refinements);
        if (!resolved)
            return reject(resolved.error().message);
        type.refinements = std::move(*resolved);
    }
    CXCursor initializer = clang_Cursor_getVarDeclInitializer(declaration);
    if (!empty_array && clang_Cursor_isNull(initializer) != 0) {
        return lower_unassigned(declaration, name, type, locals, [&](const Locals& declaring) {
            return lower_declaration(declared, index + 1, next, declaring, depth);
        });
    }
    std::optional<std::size_t> referent;
    std::optional<Local::Generation> borrows;
    std::optional<std::string> unreadable;
    Locals declaring = locals;
    const auto fresh = [&]() -> std::optional<Expr> {
        const auto version = next_version++;
        declaring.push_back(Local{
            .declaration = declaration, .version = version, .type = type, .referent = referent, .spelling = name});
        declaring.back().unreadable = unreadable;
        auto body = lower_declaration(declared, index + 1, next, declaring, depth);
        if (!body)
            return std::nullopt;
        return unknown(declaring, declaring.size() - 1, std::move(*body), declaration);
    };
    // A reference bound to a temporary extends the temporary's lifetime to
    // its own: it names a new object holding the initializer's value, which
    // nothing else names, so it is that object as a local is (C++
    // [class.temporary]).
    // [dcl.init.ref], EDGECASE-004. Converting a named integer to a
    // different integer type materializes a distinct object, even if
    // both types have the same width. An alias or added const does not.
    bool binds_temporary = reference && is_prvalue(initializer);
    if (reference && !binds_temporary && type.kind == TypeKind::Int) {
        const auto operand = strip_parens(initializer);
        const auto original = clang_getCanonicalType(clang_getCursorType(operand));
        binds_temporary = clang_getCursorKind(operand) == CXCursor_DeclRefExpr &&
                          convert_type(original).kind == TypeKind::Int &&
                          original.kind != clang_getCanonicalType(value_type).kind;
    }
    if (reference && !binds_temporary && is_sequence_subscript(initializer)) {
        // A reference to a container element is bound to the element place
        // at the current generation, and is usable only while that
        // generation stands (RFC 0020 §4, STDMODEL-015). An element of a
        // span parameter is reached only under a capability an unsafe
        // block can revoke, which a reference could outlive, so it is not
        // bound.
        const bool constant = clang_isConstQualifiedType(clang_getPointeeType(canonical)) != 0;
        const std::size_t before = declaring.size();
        referent = resolve_sequence_element(initializer, declaring,
                                            constant ? Capability::Kind::Readable : Capability::Kind::Writable);
        if (!referent) {
            return std::nullopt;
        }
        await_binding(declaring, before);
        if (!declaring[*referent].formed_at.has_value()) {
            return reject("reference '" + name +
                          "' binds an element of a span parameter; a reference is bound only to an element of a "
                          "container this body tracks");
        }
        borrows = declaring[*referent].formed_at;
        if (!same_modeled_value(type, declaring[*referent].type))
            return reject("reference binding changes the modeled value type");
    } else if (reference && !binds_temporary) {
        // A reference denotes existing storage (SPEC.md 12.9), so it binds
        // whatever place its initializer names, through the one access
        // resolver: a local, a member, an element, or a member of one, or a
        // scalar of what a pointer designates.
        if (!form_referent(initializer, clang_isConstQualifiedType(clang_getPointeeType(canonical)) != 0, declaring)) {
            return std::nullopt;
        }
        referent = tracked_place(initializer, declaring, signature);
        if (!referent)
            referent = returned_parameter_place(initializer, canonical, declaring, signature);
        if (!referent) {
            return reject("reference '" + name +
                          "' must bind a tracked local object; this reference binding is not modeled");
        }
        if (!same_modeled_value(type, declaring[*referent].type))
            return reject("reference binding changes the modeled value type");
        // Binding a reference names storage and reads nothing, so a local not
        // yet assigned, or storage no capability lets the body read, may be
        // bound; a read through the reference is a read of it, and owes what
        // one owes (C++ [dcl.init.ref]).
        unreadable = unreadable_referent(declaring, declaring[*referent]);
        if (!declaring[*referent].assigned || unreadable.has_value())
            return fresh();
    }
    const bool listed = clang_getCursorKind(initializer) == CXCursor_InitListExpr;
    const bool empty_product =
        empty_array && (default_initializes(declaration, initializer) || implicitly_value_initializes(initializer) ||
                        (listed && children_of(initializer).empty()));
    if (listed) {
        // `T x{}` is the zero of its type, which the list itself evaluates to.
        const std::vector<CXCursor> elements = children_of(initializer);
        if (elements.size() > 1)
            return reject("the initializer of '" + name + "' is not a single modeled value");
        if (elements.size() == 1)
            initializer = elements[0];
    }
    std::vector<std::size_t> invalidated;
    std::optional<Expr> evaluated;
    if (empty_product) {
        evaluated.emplace();
        evaluated->type = type;
        evaluated->location = bridge::presumed_location(clang_getCursorLocation(declaration));
        evaluated->node = Aggregate{};
    } else if (!reference && executable_state && !runs_unsafe && type.refinements.empty() &&
               volatile_sample(initializer, written, parameters)) {
        return fresh();
    } else {
        evaluated = evaluate(initializer, declaring, invalidated);
    }
    if (!evaluated)
        return std::nullopt;
    Expr value = std::move(*evaluated);
    // The element of a braced list is shown as written, without the conversion
    // its initialization performs, as an aggregate's elements are.
    if (listed && scalar_type(type)) {
        Expr given = value;
        if (std::optional<Expr> converted = scalar_conversion(std::move(given), type, initializer)) {
            value = std::move(*converted);
        }
    }
    if (!std::holds_alternative<Unsupported>(value.node) && !same_modeled_value(type, value.type)) {
        return reject("initializing '" + name + "' of type '" + type.spelling + "' from '" + value.type.spelling +
                      "' is a conversion that is not modeled");
    }
    const std::uint32_t version = next_version++;
    declaring.push_back(
        Local{.declaration = declaration, .version = version, .type = type, .referent = referent, .spelling = name});
    declaring.back().borrows = borrows;
    std::optional<Expr> body = lower_declaration(declared, index + 1, next, declaring, depth);
    if (!body) {
        return std::nullopt;
    }
    for (auto changed : invalidated)
        *body = unknown(declaring, changed, std::move(*body), declaration);
    return bind(version, place_of(declaring, declaring.size() - 1), std::move(value), std::move(*body), declaration,
                type);
}

// A local declared without an initializer holds an indeterminate value until
// a write on the path assigns it, and reading it before then is undefined
// (SPEC.md DEFINEDBEHAVIOR-010, STORAGE-004). Its first version is one nothing
// states, which is never read: beside it the path tracks a flag, false here
// and true from the first write, and every read where the path does not know
// it is true owes it (`read_place`). No value enters the local's type here, so
// a refined local owes its predicate at each write and at none before
// (SPEC.md REFINEOBL-002, REFINE-010). A write through a pointer or an unsafe
// block that may reach the local leaves the flag unknown (`may_alias`).
std::optional<Expr> BodyLowering::lower_unassigned(CXCursor declaration, const std::string& name, const Type& type,
                                                   const Locals& locals, const Branch& rest) {
    if (!scalar_type(type) || (type.representation.kind != source::RepresentationKind::None &&
                               type.representation.kind != source::RepresentationKind::ScopedEnum)) {
        return reject("local '" + name + "' is declared without an initializer and has type '" + type.spelling +
                      "', which is not modeled before its first assignment");
    }
    Locals declaring = locals;
    const std::size_t entry = declaring.size();
    declaring.push_back(Local{.declaration = declaration, .version = next_version++, .type = type, .spelling = name});
    declaring.back().assigned = false;
    declaring.back().initialization = entry + 1;
    const std::uint32_t unassigned = next_version++;
    declaring.push_back(Local{.declaration = declaration,
                              .version = unassigned,
                              .type = boolean_type(),
                              .spelling = "whether '" + name + "' has been assigned"});
    declaring.back().tracks_initialization = true;
    std::optional<Expr> body = rest(declaring);
    if (!body) {
        return std::nullopt;
    }
    Expr flagged = bind(unassigned, place_of(declaring, entry + 1), boolean_literal(false, declaration),
                        std::move(*body), declaration, boolean_type());
    return unknown(declaring, entry, std::move(flagged), declaration);
}

} // namespace cppl::clangbridge::detail
