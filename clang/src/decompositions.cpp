#include "decompositions.hpp"

#include "access.hpp"
#include "aggregate_values.hpp"
#include "bit_fields.hpp"
#include "call_objects.hpp"
#include "collect.hpp"
#include "continuation.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "implementation_entities.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "product_types.hpp"
#include "sequences.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <ranges>
#include <string>
#include <utility>
#include <vector>

// A structured binding declaration (C++ [dcl.struct.bind], SPEC.md
// CONSTRUCT-112, COVERAGE-009). `auto [a, b] = e;` declares a variable no
// name denotes, initialized from `e`, and binds each name to one of its
// members, in declaration order, or one of its elements; `auto& [a, b] = e;`
// declares that variable as a reference to `e`, so each name designates the
// member or element of `e` itself. A name is never an object of its own:
// reading it reads that member, and writing it writes that member.
//
// So the variable is lowered as the aggregate local its initializer
// declares -- or, for a reference, not at all -- and each name as a reference
// to the member or element place: the same entry a reference local is, so
// every read, write, loop and call follows it to its referent. Only a class
// of the program's own whose members the names bind directly, a built-in
// array, and a `std::pair`, a `std::tuple` or a `std::array`, whose names bind
// the component or element `std::get` designates, are decomposed. Any other
// class the standard library declares, or any class in a unit where the program
// or a header specializes `std::tuple_size`, may be decomposed through a `get` this does
// not model, and is refused, as is a class with a base. A record member
// of a reference decomposition keeps the path to its tracked leaves.
// A name bound to a bit-field designates the bit-field: a
// read of it is the bit-field's storage widened to its declared type, as any
// read of the bit-field is, and a write through it is a store into the
// bit-field, owing that its width holds the value (bit_fields.cpp). A
// bit-field the model does not cover is refused by the reason it is not.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::record_fields;
using bridge::record_has_base;
using bridge::strip_parens;
using bridge::take;

namespace {

// The bindings a decomposition declares, in order.
std::vector<CXCursor> bindings_of(CXCursor decomposition) {
    std::vector<CXCursor> bindings = children_of(decomposition);
    std::erase_if(bindings, [](CXCursor child) { return clang_getCursorKind(child) != CXCursor_UnexposedDecl; });
    return bindings;
}

struct TupleSizeScan {
    bool found = false;
    unsigned depth = 0;
};

CXChildVisitResult scan_tuple_size(CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
    auto& scan = *static_cast<TupleSizeScan*>(data);
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_Namespace || kind == CXCursor_LinkageSpec) {
        if (scan.depth >= kMaxExpressionDepth) {
            scan.found = true;
            return CXChildVisit_Break;
        }
        ++scan.depth;
        clang_visitChildren(cursor, scan_tuple_size, data);
        --scan.depth;
        return scan.found ? CXChildVisit_Break : CXChildVisit_Continue;
    }
    const bool record = kind == CXCursor_StructDecl || kind == CXCursor_ClassDecl || kind == CXCursor_ClassTemplate ||
                        kind == CXCursor_ClassTemplatePartialSpecialization;
    const std::string name = record ? take(clang_getCursorSpelling(cursor)) : std::string();
    if ((name == "tuple_size" || name.starts_with("tuple_size<")) && declared_in_std(cursor) &&
        !implementation_entity(cursor)) {
        scan.found = true;
        return CXChildVisit_Break;
    }
    return CXChildVisit_Continue;
}

// Whether the program or a third party's header declares a specialization of
// `std::tuple_size` beside the library's own, which would make a class of the
// program's decomposed through `get` rather than by its members.
bool specializes_tuple_size(CXCursor anywhere) {
    TupleSizeScan scan;
    return !visit_visible_declarations(clang_Cursor_getTranslationUnit(anywhere), scan_tuple_size, &scan) || scan.found;
}

// The step from the decomposed object to the member or element each of
// `count` names binds, in order, or why the object is not decomposed here.
std::expected<std::vector<PlaceStep>, std::string> binding_steps(CXType decomposed, std::size_t count) {
    const CXType canonical = clang_getCanonicalType(decomposed);
    std::vector<PlaceStep> steps;
    if (canonical.kind == CXType_ConstantArray) {
        if (clang_getArraySize(canonical) != static_cast<long long>(count)) {
            return std::unexpected("the names do not match the array's elements");
        }
        for (std::size_t index = 0; index < count; ++index) {
            steps.push_back(PlaceStep{PlaceStep::Kind::Element, static_cast<std::uint32_t>(index), 0});
        }
        return steps;
    }
    const CXCursor record = clang_getTypeDeclaration(canonical);
    if (canonical.kind != CXType_Record || clang_getCursorKind(record) == CXCursor_UnionDecl) {
        return std::unexpected("only a class of the program's own and a built-in array are decomposed");
    }
    // The tuple-like protocol binds each name to the component or element at its
    // position (C++ [dcl.struct.bind]).
    const source::RepresentationKind family = library_kind(record);
    if (source::is_product(family) || family == source::RepresentationKind::StdArray) {
        const bool product = source::is_product(family);
        const long long held = product ? static_cast<long long>(component_types(canonical).size())
                                       : clang_Cursor_getTemplateArgumentValue(record, 1);
        if (held != static_cast<long long>(count)) {
            return std::unexpected("the names do not match the components the class holds");
        }
        for (std::size_t index = 0; index < count; ++index) {
            steps.push_back(PlaceStep{product ? PlaceStep::Kind::Field : PlaceStep::Kind::Element,
                                      static_cast<std::uint32_t>(index), 0});
        }
        return steps;
    }
    if (declared_in_std(record) || clang_Location_isInSystemHeader(clang_getCursorLocation(record)) != 0) {
        return std::unexpected("a class a library declares may be decomposed through its tuple-like interface, "
                               "whose 'get' is not modeled");
    }
    if (record_has_base(canonical)) {
        return std::unexpected("a class with a base is not decomposed");
    }
    const std::vector<CXCursor> fields = record_fields(canonical);
    if (fields.size() != count) {
        return std::unexpected("the names do not match the class's data members");
    }
    for (std::size_t index = 0; index < count; ++index) {
        steps.push_back(PlaceStep{PlaceStep::Kind::Field, static_cast<std::uint32_t>(index)});
    }
    return steps;
}

// What a decomposition decomposes: an object of its own, or, for a reference
// bound to an object rather than a temporary, the object the initializer
// names; and the step from it to each name's member or element.
struct Decomposed {
    bool reference = false;
    CXType type{};
    std::vector<PlaceStep> steps;
};

std::expected<Decomposed, std::string> decomposed(CXCursor decomposition) {
    const CXType written = clang_getCursorType(decomposition);
    const CXTypeKind kind = clang_getCanonicalType(written).kind;
    const bool reference = kind == CXType_LValueReference || kind == CXType_RValueReference;
    const CXType type = reference ? reference_value_type(written) : written;
    auto steps = binding_steps(type, bindings_of(decomposition).size());
    if (!steps) {
        return std::unexpected(steps.error());
    }
    return Decomposed{reference && !is_prvalue(clang_Cursor_getVarDeclInitializer(decomposition)), type,
                      std::move(*steps)};
}

// The object a reference decomposition designates, where the initializer names
// a local, a parameter, or a member or element of one at a fixed place.
std::optional<ResolvedAccess> designated(CXCursor decomposition) {
    std::optional<ResolvedAccess> access = resolve_access(clang_Cursor_getVarDeclInitializer(decomposition));
    if (!access || access->dereferenced || access->receiver || !access->symbolic_indices.empty()) {
        return std::nullopt;
    }
    return access;
}

// Whether evaluating `call` may write storage the caller names: through a
// parameter that may write, through the object of a member function that may
// write it, or through a callee this does not resolve. A constructor the
// standard library declares, handed nothing the program names, writes nothing
// of the program's: the literal 0 an ordering is compared with is one.
bool call_may_write(CXCursor call) {
    // `std::get` designates a component, and the construction of a pair or a
    // tuple reads the values it is given.
    if (std::vector<CXCursor> given; component_access(call).has_value() || product_elements(call, given)) {
        return false;
    }
    // Even the non-const std::array subscript only designates an
    // element. The walk still checks both operands and any enclosing write.
    if (const auto access = sequence_call(call); access && !access->constructor &&
                                                 access->family == source::RepresentationKind::StdArray &&
                                                 access->name == "operator[]" && access->arguments.size() == 1) {
        return false;
    }
    const CXCursor callee = clang_getCursorReferenced(call);
    const CXCursorKind kind = clang_getCursorKind(callee);
    if (kind == CXCursor_Constructor && library_entity(callee)) {
        bool names = false;
        clang_visitChildren(
            call,
            [](CXCursor child, CXCursor, CXClientData data) {
                if (clang_getCursorKind(child) == CXCursor_DeclRefExpr) {
                    *static_cast<bool*>(data) = true;
                    return CXChildVisit_Break;
                }
                return CXChildVisit_Recurse;
            },
            &names);
        return names;
    }
    if (kind != CXCursor_FunctionDecl && kind != CXCursor_CXXMethod && kind != CXCursor_Constructor &&
        kind != CXCursor_ConversionFunction) {
        return true;
    }
    if ((kind == CXCursor_CXXMethod || kind == CXCursor_ConversionFunction) && clang_CXXMethod_isStatic(callee) == 0 &&
        may_write_object(callee)) {
        return true;
    }
    return std::ranges::any_of(parameters_of(callee), [&](CXCursor parameter) {
        return source::may_write(passing_at(callee, parameter)) ||
               (!source::aliases_storage(passing_of(clang_getCursorType(parameter))) &&
                may_write_through(clang_getCursorType(parameter)));
    });
}

// Whether `cursor` itself, not counting what it holds, writes storage.
bool writes_itself(CXCursor cursor) {
    switch (clang_getCursorKind(cursor)) {
        case CXCursor_BinaryOperator:
            return clang_getCursorBinaryOperatorKind(cursor) == CXBinaryOperator_Assign;
        case CXCursor_CompoundAssignOperator:
            return true;
        case CXCursor_UnaryOperator: {
            const CXUnaryOperatorKind op = clang_getCursorUnaryOperatorKind(cursor);
            return op == CXUnaryOperator_PreInc || op == CXUnaryOperator_PostInc || op == CXUnaryOperator_PreDec ||
                   op == CXUnaryOperator_PostDec;
        }
        case CXCursor_CallExpr:
            return call_may_write(cursor);
        case CXCursor_LambdaExpr:
        case CXCursor_CXXNewExpr:
        case CXCursor_CXXDeleteExpr:
        case CXCursor_CXXThrowExpr:
        case CXCursor_StmtExpr:
            return true;
        default:
            return false;
    }
}

// Whether `cursor` or anything it holds writes storage; anything nested too
// deeply to tell does, so it is refused rather than missed.
bool writes_anything(CXCursor cursor, unsigned depth) {
    if (depth > kMaxExpressionDepth || writes_itself(cursor)) {
        return true;
    }
    return std::ranges::any_of(children_of(cursor), [&](CXCursor child) { return writes_anything(child, depth + 1); });
}

// The first of `bindings` that `cursor` or anything it holds names.
std::optional<CXCursor> named_binding(CXCursor cursor, const std::vector<CXCursor>& bindings, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return bindings.front();
    }
    if (clang_getCursorKind(cursor) == CXCursor_DeclRefExpr) {
        const CXCursor named = clang_getCursorReferenced(cursor);
        for (const CXCursor binding : bindings) {
            if (clang_equalCursors(binding, named) != 0) {
                return binding;
            }
        }
    }
    for (const CXCursor child : children_of(cursor)) {
        if (const std::optional<CXCursor> found = named_binding(child, bindings, depth + 1)) {
            return found;
        }
    }
    return std::nullopt;
}

// Why a full-expression that names one of `bindings` is not lowered, if it is
// not. The walk that orders the side effects inside an expression keys each
// read and write by the variable it names, and a name a decomposition binds is
// not a variable: a read of it would go unseen beside a write of the member it
// designates, which C++ leaves unsequenced (C++ [intro.execution]). So the
// only side effect such an expression may have is its own outermost one -- an
// assignment, an increment or decrement, or a call -- whose operands write
// nothing, and which C++ orders after them.
std::optional<std::string> unsequenced_use(CXCursor full, const std::vector<CXCursor>& bindings) {
    const std::optional<CXCursor> named = named_binding(full, bindings, 0);
    if (!named) {
        return std::nullopt;
    }
    const CXCursor top = strip_parens(full);
    const bool outermost = writes_itself(top) && clang_getCursorKind(top) != CXCursor_LambdaExpr &&
                           clang_getCursorKind(top) != CXCursor_StmtExpr;
    const std::vector<CXCursor> operands = outermost ? children_of(top) : std::vector<CXCursor>{top};
    if (std::ranges::none_of(operands, [](CXCursor operand) { return writes_anything(operand, 0); })) {
        return std::nullopt;
    }
    return "structured binding '" + take(clang_getCursorSpelling(*named)) +
           "' is named in an expression with a side effect inside it, which this implementation does not order "
           "against a read or write of the name; write the side effect as a statement of its own (SPEC.md "
           "EXPR-002)";
}

// The first full-expression under `cursor` that `unsequenced_use` refuses.
std::optional<std::string> unsequenced_uses(CXCursor cursor, const std::vector<CXCursor>& bindings, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return "a statement nested too deeply to scan for the uses of '" +
               take(clang_getCursorSpelling(bindings.front())) + "'";
    }
    if (clang_isExpression(clang_getCursorKind(cursor)) != 0) {
        return unsequenced_use(cursor, bindings);
    }
    for (const CXCursor child : children_of(cursor)) {
        if (std::optional<std::string> refused = unsequenced_uses(child, bindings, depth + 1)) {
            return refused;
        }
    }
    return std::nullopt;
}

struct OwnerScan {
    CXCursor binding = clang_getNullCursor();
    std::optional<CXCursor> found;
};

// The source array an array is copied from: Clang copies an array element by
// element, from the array its first operand designates.
std::optional<CXCursor> copied_array(CXCursor initializer) {
    const CXCursor stripped = strip_parens(initializer);
    if (clang_getCanonicalType(clang_getCursorType(stripped)).kind != CXType_ConstantArray) {
        return std::nullopt;
    }
    const std::vector<CXCursor> parts = children_of(stripped);
    if (clang_getCursorKind(stripped) != CXCursor_UnexposedExpr || parts.size() != 2 ||
        clang_getCanonicalType(clang_getCursorType(parts.front())).kind != CXType_ConstantArray) {
        return std::nullopt;
    }
    return strip_parens(parts.front());
}

} // namespace

// A decomposition is the one declaration libclang reports with no kind of its
// own whose children are the names it binds and whose initializer it holds.
bool is_decomposition(CXCursor declaration) {
    return clang_getCursorKind(declaration) == CXCursor_UnexposedDecl &&
           clang_Cursor_isNull(clang_Cursor_getVarDeclInitializer(declaration)) == 0 &&
           !bindings_of(declaration).empty();
}

// The decomposition that declares `binding`, where `binding` is a name one
// binds in a function: Clang makes the function the name's parent, so the
// decomposition is found among the function's declarations.
std::optional<CXCursor> decomposition_of(CXCursor binding) {
    if (clang_getCursorKind(binding) != CXCursor_UnexposedDecl) {
        return std::nullopt;
    }
    const CXCursor scope = clang_getCursorSemanticParent(binding);
    const CXCursorKind kind = clang_getCursorKind(scope);
    if (kind != CXCursor_FunctionDecl && kind != CXCursor_CXXMethod && kind != CXCursor_Constructor &&
        kind != CXCursor_Destructor && kind != CXCursor_ConversionFunction && kind != CXCursor_FunctionTemplate) {
        return std::nullopt;
    }
    OwnerScan scan{binding, std::nullopt};
    clang_visitChildren(
        scope,
        [](CXCursor cursor, CXCursor, CXClientData data) {
            auto& owner = *static_cast<OwnerScan*>(data);
            if (!is_decomposition(cursor)) {
                return CXChildVisit_Recurse;
            }
            for (const CXCursor bound : bindings_of(cursor)) {
                if (clang_equalCursors(bound, owner.binding) != 0) {
                    owner.found = cursor;
                    return CXChildVisit_Break;
                }
            }
            return CXChildVisit_Recurse;
        },
        &scan);
    return scan.found;
}

// The storage `binding` designates, as the access naming it would resolve: the
// member or element of the object a reference decomposition designates, or of
// the variable a decomposition declares otherwise. None where the decomposition
// is not one `lower_decomposition` lowers.
std::optional<ResolvedAccess> binding_access(CXCursor binding) {
    const std::optional<CXCursor> decomposition = decomposition_of(binding);
    if (!decomposition) {
        return std::nullopt;
    }
    const auto shape = decomposed(*decomposition);
    const std::vector<CXCursor> bindings = bindings_of(*decomposition);
    const auto position =
        std::ranges::find_if(bindings, [&](CXCursor bound) { return clang_equalCursors(bound, binding) != 0; });
    if (!shape || position == bindings.end()) {
        return std::nullopt;
    }
    const PlaceStep step = shape->steps[static_cast<std::size_t>(position - bindings.begin())];
    if (shape->reference) {
        std::optional<ResolvedAccess> access = designated(*decomposition);
        if (access) {
            access->path.push_back(step);
        }
        return access;
    }
    return ResolvedAccess{binding, {step}, false, {}, false, *decomposition};
}

// The data member `binding` designates, where a decomposition of a class binds
// it; none for an element of an array, or where the decomposition is not one
// `lower_decomposition` lowers.
std::optional<CXCursor> bound_member(CXCursor binding) {
    const std::optional<CXCursor> decomposition = decomposition_of(binding);
    if (!decomposition) {
        return std::nullopt;
    }
    // Both a copy and a reference bind the same field declaration.
    // Looking up a bit-field from is_prvalue must not itself ask for
    // the value category of the preceding decomposition's initializer.
    const CXType written = clang_getCanonicalType(clang_getCursorType(*decomposition));
    const bool reference = written.kind == CXType_LValueReference || written.kind == CXType_RValueReference;
    const CXType canonical = reference ? clang_getCanonicalType(reference_value_type(written)) : written;
    const std::vector<CXCursor> bindings = bindings_of(*decomposition);
    const auto position =
        std::ranges::find_if(bindings, [&](CXCursor bound) { return clang_equalCursors(bound, binding) != 0; });
    if (position == bindings.end() || canonical.kind != CXType_Record ||
        library_kind(clang_getTypeDeclaration(canonical)) != source::RepresentationKind::Record ||
        !binding_steps(canonical, bindings.size())) {
        return std::nullopt;
    }
    const std::vector<CXCursor> fields = record_fields(canonical);
    const auto index = static_cast<std::size_t>(position - bindings.begin());
    if (index >= fields.size()) {
        return std::nullopt;
    }
    return fields[index];
}

// Only direct record members of reference decompositions. A copy
// has a new root, and a tuple-like binding may involve a call to get.
std::optional<RecordBinding> record_binding(CXCursor binding) {
    const auto owner = decomposition_of(binding);
    if (!owner)
        return std::nullopt;
    const auto shape = decomposed(*owner);
    if (!shape || !shape->reference)
        return std::nullopt;
    const auto field = bound_member(binding);
    if (!field || clang_getCanonicalType(clang_getCursorType(*field)).kind != CXType_Record)
        return std::nullopt;
    return RecordBinding{clang_Cursor_getVarDeclInitializer(*owner), *field};
}

std::optional<Expr> BodyLowering::lower_decomposition(const std::vector<CXCursor>& declared, std::size_t index,
                                                      const Continuation& next, const Locals& locals, unsigned depth) {
    const CXCursor decomposition = declared[index];
    const std::string name = take(clang_getCursorSpelling(decomposition));
    const std::string refused = "structured binding '" + name + "' is not modeled: ";
    const enum CX_StorageClass storage = clang_Cursor_getStorageClass(decomposition);
    if ((storage != CX_SC_None && storage != CX_SC_Auto) || clang_getCursorTLSKind(decomposition) != CXTLS_None) {
        return reject(refused + "it does not have automatic storage");
    }
    const std::vector<CXCursor> bindings = bindings_of(decomposition);
    const CXCursor initializer = clang_Cursor_getVarDeclInitializer(decomposition);
    if (specializes_tuple_size(decomposition)) {
        return reject(refused + "this program specializes 'std::tuple_size', so a class may be decomposed through "
                                "its tuple-like interface, whose 'get' is not modeled");
    }
    const auto shape = decomposed(decomposition);
    if (!shape) {
        return reject(refused + shape.error());
    }
    // A name bound to a bit-field designates it, read and written as any
    // access of it is; one the model does not cover is refused by its reason.
    for (const CXCursor binding : bindings) {
        const std::optional<CXCursor> member = bound_member(binding);
        if (std::optional<std::string> unmodeled =
                member ? unmodeled_bit_field_member(*member, signature.refinements) : std::nullopt) {
            return reject(refused + *unmodeled);
        }
    }
    if (std::optional<std::string> unordered =
            unsequenced_uses(clang_getCursorSemanticParent(decomposition), bindings, 0)) {
        return reject(*unordered);
    }
    const Branch rest = [&](const Locals& declaring) {
        return lower_declaration(declared, index + 1, next, declaring, depth);
    };
    // A reference to an object designates it: each name is the member or
    // element of the object the initializer names.
    if (shape->reference) {
        const std::optional<ResolvedAccess> access = designated(decomposition);
        if (!access) {
            return reject(refused + "a reference is decomposed only where it names a local or a member or element "
                                    "of one this body tracks");
        }
        return lower_bindings(bindings, 0, access->declaration, access->path, shape->steps, locals, rest);
    }
    // Otherwise the variable is an object of its own, initialized from the
    // initializer, as an aggregate local is; a reference bound to a temporary
    // names a new object the same way (C++ [class.temporary]).
    const Type type = convert_type(shape->type);
    if (type.kind != TypeKind::Value) {
        return reject(refused + "its type '" + type.spelling + "' is not modeled as an object");
    }
    const auto bound = [&](const Locals& declaring) {
        return lower_bindings(bindings, 0, decomposition, {}, shape->steps, declaring, rest);
    };
    if (const std::optional<CXCursor> source = copied_array(initializer)) {
        return lower_array_copy(decomposition, name, *source, locals, bound);
    }
    return lower_object(decomposition, name, type, locals, bound, depth);
}

// The names from `position` on, each a reference to the member or element of
// the object rooted in `root` at `prefix` its step selects, then `rest`.
std::optional<Expr> BodyLowering::lower_bindings(const std::vector<CXCursor>& bindings, std::size_t position,
                                                 CXCursor root, const std::vector<PlaceStep>& prefix,
                                                 const std::vector<PlaceStep>& steps, const Locals& locals,
                                                 const Branch& rest) {
    if (position == bindings.size()) {
        return rest(locals);
    }
    const CXCursor binding = bindings[position];
    const std::string name = take(clang_getCursorSpelling(binding));
    std::vector<PlaceStep> path = prefix;
    path.push_back(steps[position]);
    const std::optional<std::size_t> referent = find_local(locals, root, path);
    // A reference to a nested record denotes its member places. There
    // is no scalar version to bind or value to read at this point.
    // resolve_access follows the same field on each subsequent access.
    if (!referent && steps[position].kind == PlaceStep::Kind::Field && aggregates::tracked_inside(locals, root, path) &&
        record_binding(binding))
        return lower_bindings(bindings, position + 1, root, prefix, steps, locals, rest);
    if (!referent || locals[*referent].type.kind == TypeKind::Value) {
        return reject("structured binding '" + name +
                      "' names a member or element this implementation does not "
                      "track as one modeled value, such as an object of its own or one in storage it does not "
                      "track, so the binding is not modeled");
    }
    Locals declaring = locals;
    const std::uint32_t version = next_version++;
    const Type type = locals[*referent].type;
    declaring.push_back(
        Local{.declaration = binding, .version = version, .type = type, .referent = referent, .spelling = name});
    std::optional<Expr> body = lower_bindings(bindings, position + 1, root, prefix, steps, declaring, rest);
    if (!body) {
        return std::nullopt;
    }
    // Naming storage reads nothing, so a member not yet assigned may be named;
    // a read through the name owes what a read of the member owes.
    if (!locals[*referent].assigned) {
        return unknown(declaring, declaring.size() - 1, std::move(*body), binding);
    }
    return bind(version, place_of(declaring, declaring.size() - 1), carried_value(locals, *referent, binding),
                std::move(*body), binding, type);
}

// An array variable initialized by copying another array element by element,
// as a structured binding's is: each element of the new array holds the value
// the source's element holds here.
std::optional<Expr> BodyLowering::lower_array_copy(CXCursor declaration, const std::string& name, CXCursor source,
                                                   const Locals& locals, const Branch& rest) {
    const std::optional<ResolvedAccess> access = resolve_access(source);
    const CXType array = clang_getCanonicalType(clang_getCursorType(declaration));
    if (!access || access->dereferenced || access->receiver || !access->symbolic_indices.empty() ||
        array.kind != CXType_ConstantArray) {
        return reject("structured binding '" + name + "' copies an array this body does not track");
    }
    Locals declaring = locals;
    std::vector<std::pair<std::size_t, Expr>> copied;
    const long long extent = clang_getArraySize(array);
    for (long long element = 0; element < extent; ++element) {
        std::vector<PlaceStep> path = access->path;
        path.push_back(PlaceStep{PlaceStep::Kind::Element, static_cast<std::uint32_t>(element), 0});
        const std::optional<std::size_t> from = find_local(locals, access->declaration, path);
        if (!from || locals[*from].type.kind == TypeKind::Value) {
            return reject("structured binding '" + name +
                          "' copies an element this body does not track as one "
                          "modeled value");
        }
        Expr value = read_place(locals, *from, declaration);
        const std::string spelling = name + "[" + std::to_string(element) + "]";
        copied.emplace_back(declaring.size(), std::move(value));
        declaring.push_back(Local{.declaration = declaration,
                                  .version = next_version++,
                                  .type = locals[*from].type,
                                  .path = {PlaceStep{PlaceStep::Kind::Element, static_cast<std::uint32_t>(element), 0}},
                                  .spelling = spelling});
    }
    std::optional<Expr> body = rest(declaring);
    if (!body) {
        return std::nullopt;
    }
    for (auto& [entry, value] : std::views::reverse(copied)) {
        body = bind(declaring[entry].version, place_of(declaring, entry), std::move(value), std::move(*body),
                    declaration, declaring[entry].type);
    }
    return body;
}

} // namespace cppl::clangbridge::detail
