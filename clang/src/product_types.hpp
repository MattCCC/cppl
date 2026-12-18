#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/representation.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <set>
#include <string>
#include <vector>

// `std::pair` and `std::tuple` in a verified body (SPEC.md Annex J.6):
// each is the product of its components, followed component by component as a
// struct of those members is. What is trusted of the library is that a
// construction gives each component the value of the argument at its position,
// converted to it, that `std::get` designates the component it names, and that
// a copy or a move copies each (TRUST.md TCB-AGGREGATE-001). Which class and
// which function these are is the declaration Clang resolved, never a spelling.
namespace cppl::clangbridge::detail {

class UnsafeEffects;

// A call of `std::get` on a pair, a tuple or an array: the object, the
// component of it the call designates, and the step reaching that component.
struct ComponentAccess {
    CXCursor object = clang_getNullCursor();
    source::RepresentationKind family = source::RepresentationKind::None;
    PlaceStep step;
};

[[nodiscard]] std::optional<ComponentAccess> component_access(CXCursor cursor);

// The value of such a call: the component where the object's storage is
// followed, its projection where the object is a value.
Expr component_value(const ComponentAccess& component, CXCursor cursor, const Signature& signature,
                     const Locals& locals, unsigned depth);

// Adds to `models` the model of each pair and tuple whose component the access
// `cursor` selects, by `std::get` or by `first` and `second`, and of each
// `std::array` whose element it selects by `std::get`: a claim whose body
// reaches a component rests on that model (TRUST.md TCB-LIB-007).
void note_product_models(CXCursor cursor, std::set<source::RepresentationKind>& models);

// A construction of a pair or a tuple from its components: by a constructor
// other than the copy and move constructors, or by `std::make_pair` or
// `std::make_tuple`.
struct ProductConstruction {
    CXCursor formed = clang_getNullCursor(); // the call that makes it
    // One value per component, in order; none for a value-initialized object.
    // The components are initialized after every one of them is evaluated, from
    // the references the constructor is handed.
    std::vector<CXCursor> elements;
    // The one element is another pair or tuple, whose components each convert.
    bool converting = false;
    std::optional<std::string> refusal;
};

[[nodiscard]] std::optional<ProductConstruction> product_construction(CXCursor cursor);

// The construction of `count` components a nested braced list writes, whose
// constructor Clang does not show beneath an aggregate's list.
[[nodiscard]] ProductConstruction listed_product(CXCursor list, std::size_t count);

// Whether `cursor` constructs a pair or a tuple from the values `elements` takes,
// evaluated in no order its components' values depend on.
[[nodiscard]] bool product_elements(CXCursor cursor, std::vector<CXCursor>& elements);

// Whether one of `elements`, each the initializer of a component, may write
// storage while another names any: a component's initializer is bound by
// reference and read after every other is evaluated, so its value is then not
// the one it has where it is written (C++ [pairs.pair], [tuple.cnstr]).
[[nodiscard]] bool writes_beside_reads(const std::vector<CXCursor>& elements, UnsafeEffects* unsafe);

// Whether `type`, canonical or written, is a pair or a tuple, and the type of
// each component of one, canonical, in component order.
[[nodiscard]] bool is_product_type(CXType type);
[[nodiscard]] std::vector<CXType> component_types(CXType type);

// Why a component of the pair or the tuple `written` is not followed under
// `known`: its type, or that of one nested in it, is written as a refinement,
// which neither class states of what it holds, or how it is written could not be
// read (SPEC.md STDMODEL-020).
[[nodiscard]] std::optional<std::string> refined_component(CXType written,
                                                           const std::vector<Selection::Refinement>& known,
                                                           unsigned depth = 0);

} // namespace cppl::clangbridge::detail
