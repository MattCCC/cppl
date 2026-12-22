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
#include <functional>
#include <map>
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

// The summaries a lowering is given, by the semantic identity (USR) of the
// function whose resource contract each states (MEM-059).
using ResourceSummaries = std::map<std::string, resource::Summary, std::less<>>;

// For an exact erased runtime unit, independently refuse constructs whose
// definedness/implicit effects are not covered by the standalone resource
// slice, then use the same resource lowering. No contract is assumed here:
// the summaries, where given, are the ones the driver derived from what the
// verified definitions state, and the gate checks each program's own against
// them (MEM-059).
[[nodiscard]] std::expected<ResourceProgram, ResourceRefusal> lower_certifiable_resource_program(
    CXCursor definition, std::string_view symbol, const ResourceSummaries* summaries = nullptr);

// As `lower_resource_program`, given the summaries of `definition` and of the
// functions it calls, so that their pointer parameters are lowered (MEM-059;
// resource_contract_params.cpp).
[[nodiscard]] std::expected<ResourceProgram, ResourceRefusal> lower_contracted_resource_program(
    CXCursor definition, std::string_view symbol, std::string_view prefix, const ResourceSummaries& summaries);

// How many versions a summary's states name: those a function's own versions
// begin past, and those a call of it reserves for its instantiation.
[[nodiscard]] std::uint32_t resource_summary_versions(const resource::Summary& summary);

class ResourceLowering {
  public:
    ResourceLowering(std::string_view symbol, std::string_view prefix);

    [[nodiscard]] std::expected<ResourceProgram, ResourceRefusal> lower(CXCursor definition);
    void use_summaries(const ResourceSummaries* summaries);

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
        // The element of the object it designates, as a term of `@Z` the
        // checker spells alike; none for the object's first (MEM-057).
        std::optional<kernel::Term> element = std::nullopt;
        // How an object's storage was obtained: dynamic for one `new` made,
        // which no scope ends (MEM-056).
        resource::StorageKind storage = resource::StorageKind::Automatic;
        // While an object's resources are guarded (MEM-014): the pointer
        // whose not-null test opens them, and the state a non-throwing
        // allocation's object begins in once they do; none where the object
        // is begun already.
        std::optional<resource::PointerVar> guard = std::nullopt;
        std::optional<resource::ObjectState> begins = std::nullopt;
    };
    // Where an access goes: through `pointer`, to the object of `region`,
    // which is `object` while it is live and none once its lifetime ended;
    // no region where the pointer is null.
    struct Place {
        resource::PointerVar pointer;
        std::optional<resource::RegionVar> region;
        Live* object = nullptr;
        kernel::IntType type;
        // The element of an array accessed, none for the object's first.
        std::optional<kernel::Term> element = std::nullopt;
    };
    // A pointer's value: a pointer variable's, and the object it designates,
    // or no variable for `nullptr`.
    struct PointerValue {
        std::optional<resource::PointerVar> pointer;
        std::optional<resource::RegionVar> region;
        kernel::IntType type;
        // The element of the object it designates, none for its first.
        std::optional<kernel::Term> element = std::nullopt;
    };
    // What the lowering tracks along a path: the live objects, the first
    // declared first, and where each open scope's objects begin among them.
    struct PathState {
        std::vector<Live> live;
        std::vector<std::size_t> scopes;
        // The objects no scope of the function ends, in the order they came
        // to exist: those `new` made (MEM-056).
        std::vector<Live> unscoped;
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
    // Where a condition sends control, and the state each route is in where
    // a null test made them differ (MEM-056); none where it is the state the
    // condition was lowered in, which lowering a condition leaves as it was.
    struct Routes {
        std::vector<OpenEnd> when_true;
        std::vector<OpenEnd> when_false;
        std::optional<PathState> true_state = std::nullopt;
        std::optional<PathState> false_state = std::nullopt;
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

    // Calls (resource_calls.cpp, MEM-058). `top_value` is the value of a
    // local's initializer, an assignment's right operand or a `return`
    // operand, which may be a call; `lower_call` lowers one, giving its
    // value, or none for a callee returning `void`.
    Lowered<Value> top_value(CXCursor expression);
    Lowered<std::optional<Value>> lower_call(CXCursor call);

    // Pointer parameters and resource contracts (resource_contract_params.cpp,
    // MEM-059). A function whose summary is given has its pointer parameters
    // as the summary's, and what its precondition states held at entry;
    // `settle_contract` brings what it holds to its normal outcome before a
    // `Return`. A pointer argument is passed as a pointer variable, and after
    // the call the objects passed hold what the callee's outcome gives back.
    struct Passed {
        resource::PointerVar pointer;
        std::optional<resource::RegionVar> region;
    };
    [[nodiscard]] const resource::Summary* summary_of(std::string_view symbol) const;
    Done lower_contract_parameters(CXCursor definition);
    Done check_contract_exits(CXCursor definition) const;
    void settle_contract();
    Lowered<Passed> pointer_argument(CXCursor argument, CXCursor parameter);
    void after_call(const resource::Summary& callee, const std::vector<Passed>& passed);

    // Places, references and pointers (resource_places.cpp).
    Lowered<Place> place_of(CXCursor expression, unsigned depth);
    [[nodiscard]] Place place_through(resource::PointerVar pointer, std::optional<resource::RegionVar> region,
                                      const kernel::IntType& type, std::optional<kernel::Term> element = std::nullopt);
    void owe_designated(const Place& place, CXCursor designated, CXCursor at);
    Lowered<Value> read_place(const Place& place, CXCursor at);
    Done write_place(const Place& place, CXCursor at);
    Lowered<PointerValue> pointer_value(CXCursor expression, unsigned depth);
    Done lower_alias(CXCursor variable, const std::string& name, std::vector<CXCursor> initializer);
    Done assign_pointer(CXCursor left, CXCursor right, CXCursor at);
    Done agree(const PathState& arriving, const PathState& target, CXCursor at) const;

    // Arrays and pointer arithmetic (resource_arrays.cpp, MEM-057).
    Done lower_array(CXCursor variable, const std::string& name, std::vector<CXCursor> initializer);
    Lowered<Place> subscript_place(CXCursor expression, unsigned depth);
    Lowered<PointerValue> decayed_pointer(CXCursor array);
    Lowered<PointerValue> offset_pointer(CXCursor expression, unsigned depth);
    Lowered<PointerValue> offset_by(const PointerValue& base, const Value& index, bool negated, CXCursor at,
                                    std::optional<resource::PointerVar> into = std::nullopt);
    Done step_pointer(CXCursor statement, CXCursor pointer, std::optional<CXCursor> amount, bool negated);
    Lowered<Value> read_element(const Place& place, CXCursor at);
    Done write_element(const Place& place, CXCursor at);
    void join_runs(std::size_t index, const std::vector<Route>& routes);
    void collapse_runs(LiveObject& object, bool renamed);

    // Dynamic storage, null tests and exits by an exception
    // (resource_dynamic.cpp, MEM-056). `exit_by_exception` lowers the
    // exceptional continuation of `ends`, edges by which an operation exits
    // by an exception: every automatic object live on the path being lowered
    // is ended and released, the last declared first, and the function
    // unwinds, its contract gaining an exceptional outcome that holds
    // nothing; in a function declared not to throw, execution terminates
    // there instead. Neither the path being lowered nor its open ends change.
    // `test_pointer` lowers a null test of `pointer`, giving its routes and
    // the state each is in: its guarded objects begin or open on the one
    // where it is not null, and do not exist on the other.
    Done exit_by_exception(std::vector<OpenEnd> ends, CXCursor at);
    Lowered<Routes> test_pointer(resource::PointerVar pointer, CXCursor at);
    Lowered<std::optional<Routes>> null_test(CXCursor expression, unsigned depth);
    Lowered<Routes> meet_routes(Routes first, Routes second, bool both, const PathState& entry, CXCursor at);
    [[nodiscard]] static PathState route_state(const Routes& routes, bool when_true, const PathState& otherwise);
    Lowered<resource::RegionVar> lower_new(CXCursor expression, resource::PointerVar into, const kernel::IntType& type,
                                           CXCursor at);
    Done assign_new(CXCursor declaration, CXCursor expression, CXCursor at);
    Done lower_delete(CXCursor statement);
    Done meet_dynamic(std::vector<Route>& routes, CXCursor at);
    Done agree_dynamic(const PathState& arriving, const PathState& target, CXCursor at) const;
    [[nodiscard]] static bool stale_alike(const PathState& arriving, const Live& here, const PathState& target,
                                          const Live& there);
    void rejoin_dynamic();
    void plan_dynamic(std::vector<LiveObject>& live) const;
    [[nodiscard]] Live* find_dynamic(resource::RegionVar region);
    void forget_guarded(resource::PointerVar pointer);
    void leak_dynamic();

    std::string symbol_;
    std::string prefix_;
    kernel::IntType result_type_{};
    bool returns_value_ = false;
    CXCursor definition_ = clang_getNullCursor();
    const ResourceSummaries* summaries_ = nullptr;
    const resource::Summary* own_ = nullptr;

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

// Whether a local `variable` declares an array, or a pointer `auto` deduces
// from one, which MEM-057 lowers or refuses.
[[nodiscard]] bool resource_declares_array(CXCursor variable);

// The new-expression `expression` is, through parentheses and implicit
// conversions that only add qualifiers to what it points to (MEM-056).
[[nodiscard]] std::optional<CXCursor> resource_allocation(CXCursor expression);

// The refusal of a `new` that stands where MEM-056 admits none.
[[nodiscard]] ResourceRefusal resource_misplaced_new(CXCursor expression);

// The refusal of a call that does not stand where MEM-058 admits one.
[[nodiscard]] ResourceRefusal resource_call_inside(CXCursor call);

// Whether `expression`, without parentheses, is a call.
[[nodiscard]] bool resource_is_call(CXCursor expression);

// Why the function `function` is reserved to the implementation, which
// MEM-052 and MEM-058 refuse to define or call: it has C language linkage, or
// is declared in a namespace C++ reserves. None where it is not.
[[nodiscard]] std::optional<std::string> resource_reserved(CXCursor function);

} // namespace cppl::clangbridge::detail
