#pragma once

#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/source/location.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

// The modeled program of a verified body under the memory safety profile
// (SPEC.md 32.10, MEM-047 to MEM-052). Statements, scopes and control are
// lowered in resource_lowering.cpp, expressions in resource_values.cpp.
//
// The lowering is an allow-list. Every cursor it meets, implicit ones among
// them, is either lowered by a rule of 32.10 or refused by name; there is no
// branch that steps over a cursor it does not know (MEM-047). What it admits
// is deliberately small, and each later slice of the profile widens it by a
// rule of its own.
namespace cppl::clangbridge::detail {

// The modeled program of `definition`, a verified function this unit
// defines, or why it has none. `symbol` is the function's USR; `prefix` is
// the generated specification prefix, which no runtime declaration uses.
[[nodiscard]] std::expected<ResourceProgram, ResourceRefusal> lower_resource_program(CXCursor definition,
                                                                                     std::string_view symbol,
                                                                                     std::string_view prefix);

// For an exact erased runtime unit, independently refuse constructs whose
// definedness/implicit effects are not covered by the standalone resource
// slice, then use the same resource lowering. No contract is assumed here.
[[nodiscard]] std::expected<ResourceProgram, ResourceRefusal> lower_certifiable_resource_program(
    CXCursor definition, std::string_view symbol);

class ResourceLowering {
  public:
    ResourceLowering(std::string_view symbol, std::string_view prefix);

    [[nodiscard]] std::expected<ResourceProgram, ResourceRefusal> lower(CXCursor definition);

    template <typename T> using Lowered = std::expected<T, ResourceRefusal>;
    using Done = std::expected<void, ResourceRefusal>;

    // A scalar value the body computes, as a term over the values its reads
    // gave, of the kernel type Clang's type maps to (MEM-049).
    struct Value {
        kernel::Term term;
        kernel::IntType type;
    };

  private:
    // What a name in scope stands for in the program: an automatic object, or
    // a local reference or pointer, which is a pointer of the program and not
    // an object (MEM-055).
    enum class Naming : std::uint8_t { Object, Reference, Pointer };
    // A name in scope on the path being lowered. `type` is an object's, or
    // the referent's or the pointee's. An object's region, pointers and
    // contents are `object`; a reference or a pointer is `alias`, and
    // designates the object of region `designates`, or nothing where it is
    // null.
    struct Live {
        CXCursor declaration = clang_getNullCursor();
        kernel::IntType type;
        Naming naming = Naming::Object;
        LiveObject object;
        resource::PointerVar alias{};
        std::optional<resource::RegionVar> designates;
    };
    // Where an access goes: through `pointer`, to the object of `region`,
    // which is `object` while it is live and none once its lifetime ended;
    // no region where the pointer is null.
    struct Place {
        resource::PointerVar pointer;
        std::optional<resource::RegionVar> region;
        Live* object = nullptr;
        kernel::IntType type;
    };
    // A pointer's value: a pointer variable's, and the object it designates,
    // or no variable for `nullptr`.
    struct PointerValue {
        std::optional<resource::PointerVar> pointer;
        std::optional<resource::RegionVar> region;
        kernel::IntType type;
    };
    // What the lowering tracks along a path: the live objects, the first
    // declared first, and where each open scope's objects begin among them.
    struct PathState {
        std::vector<Live> live;
        std::vector<std::size_t> scopes;
    };
    // An edge whose target is the next node the lowering emits.
    struct OpenEnd {
        std::uint32_t node = 0;
        resource::EdgeKind kind = resource::EdgeKind::Normal;
    };
    // Ends that reach one point, and the state they reach it in.
    struct Route {
        std::vector<OpenEnd> ends;
        PathState state;
    };
    // A loop being lowered: where `continue` goes, how many scopes stand
    // outside it, and the routes `break` and `continue` left by.
    struct Loop {
        std::size_t scopes = 0;
        std::vector<Route> breaks;
        std::vector<Route> continues;
    };
    // Where a condition sends control.
    struct Routes {
        std::vector<OpenEnd> when_true;
        std::vector<OpenEnd> when_false;
    };

    // The builder (resource_lowering.cpp).
    std::uint32_t emit(resource::Operation operation, CXCursor at);
    void link(const std::vector<OpenEnd>& ends, std::uint32_t target);
    [[nodiscard]] bool reachable() const;
    resource::Version fresh_version();
    resource::LogicalVar fresh_logical(const kernel::IntType& type);
    Done join(std::vector<Route> routes, CXCursor at);
    void rejoin_versions();
    [[nodiscard]] Live* find_live(CXCursor declaration);
    Done open_scope();
    Done close_scope(CXCursor at);
    Done leave_scopes(std::size_t keep, CXCursor at);
    Done end_object(std::size_t index, CXCursor at);

    // Statements (resource_lowering.cpp).
    Done lower_parameters(CXCursor definition);
    Done lower_statement(CXCursor statement, unsigned depth);
    Done lower_compound(CXCursor statement, unsigned depth);
    Done lower_declaration(CXCursor statement);
    Done lower_variable(CXCursor variable);
    Done lower_if(CXCursor statement, unsigned depth);
    Done lower_while(CXCursor statement, unsigned depth);
    Done lower_do(CXCursor statement, unsigned depth);
    Done lower_for(CXCursor statement, unsigned depth);
    Done lower_loop_body(CXCursor body, unsigned depth);
    Done lower_jump(CXCursor statement, bool is_break);
    Done lower_return(CXCursor statement);

    // Expressions (resource_values.cpp).
    Done lower_effect(CXCursor expression);
    Lowered<Value> value_of(CXCursor expression, unsigned depth);
    Lowered<Value> binary_value(CXCursor expression, unsigned depth);
    Lowered<Value> unary_value(CXCursor expression, unsigned depth);
    Lowered<Value> literal_value(CXCursor expression);
    Lowered<Routes> condition(CXCursor expression, unsigned depth);

    // Places, references and pointers (resource_places.cpp).
    Lowered<Place> place_of(CXCursor expression, unsigned depth);
    [[nodiscard]] Place place_through(resource::PointerVar pointer, std::optional<resource::RegionVar> region,
                                      const kernel::IntType& type);
    Lowered<Value> read_place(const Place& place, CXCursor at);
    Done write_place(const Place& place, CXCursor at);
    Lowered<PointerValue> pointer_value(CXCursor expression, unsigned depth);
    Done lower_alias(CXCursor variable, const std::string& name, std::vector<CXCursor> initializer);
    Done assign_pointer(CXCursor left, CXCursor right, CXCursor at);
    Done agree(const PathState& arriving, const PathState& target, CXCursor at) const;

    std::string symbol_;
    std::string prefix_;
    kernel::IntType result_type_{};
    bool returns_value_ = false;

    resource::Function program_;
    std::vector<source::SourceLocation> locations_;
    std::vector<std::vector<LiveObject>> live_;

    std::vector<OpenEnd> open_;
    bool at_entry_ = true;
    PathState state_;
    std::vector<Loop> loops_;
};

// A refusal of what `at` is, under `rule` (MEM-052).
[[nodiscard]] ResourceRefusal resource_refusal(CXCursor at, std::string rule, std::string message);

// The kernel type of a scalar C++ type the resource program models: an
// integer, an enumeration or `bool`. Nothing for any other.
[[nodiscard]] std::expected<kernel::IntType, std::string> resource_scalar(CXType type);

// The refusal of a construct the lowering does not model, named by its kind:
// `what` says whether it is a statement or an expression (MEM-052).
[[nodiscard]] ResourceRefusal resource_unmodeled(CXCursor at, std::string_view what);

// How libclang names a cursor's kind, for a refusal.
[[nodiscard]] std::string resource_kind_name(CXCursor cursor);

} // namespace cppl::clangbridge::detail
