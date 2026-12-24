#pragma once

#include "cppl/clang/resource_program.hpp"
#include "cppl/clang/runtime_domain.hpp"
#include "cppl/kernel/proposition.hpp"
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
#include <utility>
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
// them (MEM-059). A program that may iterate is admitted only where
// `terminating`, what the ordinary verification established of the unit's
// loops, names each loop statement of the definition (MEM-060).
[[nodiscard]] std::expected<ResourceProgram, ResourceRefusal> lower_certifiable_resource_program(
    CXCursor definition, std::string_view symbol, const ResourceSummaries* summaries = nullptr,
    const TerminationEvidences* terminating = nullptr);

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
        // The class of an object of class type, or of the object a
        // reference or a pointer designates, among `classes_` (MEM-066).
        std::optional<std::size_t> layout = std::nullopt;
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
        // A scalar member of a class object, reached by `Member` (MEM-066).
        bool member = false;
    };
    // A pointer's value: a pointer variable's, and the object it designates,
    // or no variable for `nullptr`.
    struct PointerValue {
        std::optional<resource::PointerVar> pointer;
        std::optional<resource::RegionVar> region;
        kernel::IntType type;
        // The element of the object it designates, none for its first.
        std::optional<kernel::Term> element = std::nullopt;
        // The class of what it points to, for a pointer to a class object
        // (MEM-066).
        std::optional<std::size_t> layout = std::nullopt;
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
    // A loop of the form `form` lowers, with its head rejoined, and lowered
    // again from its entry with none where no iteration returns to its head,
    // which is then no meeting of the program (resource_loops.cpp, MEM-060).
    Done lower_loop(CXCursor statement, unsigned depth, Done (ResourceLowering::*form)(CXCursor, unsigned));
    void rejoin_head();
    Done lower_jump(CXCursor statement, bool is_break);
    Done lower_return(CXCursor statement);

    // Expressions (resource_values.cpp).
    Done lower_effect(CXCursor expression);
    Lowered<Value> value_of(CXCursor expression, unsigned depth);
    Lowered<Value> binary_value(CXCursor expression, unsigned depth);
    Lowered<Value> unary_value(CXCursor expression, unsigned depth);
    Lowered<Value> literal_value(CXCursor expression);
    Lowered<Routes> condition(CXCursor expression, unsigned depth);

    // Definedness (resource_definedness.cpp, MEM-063). Each states, before
    // the operation it lowers, what C++ requires of it as a `Require` node,
    // then gives its value: `arithmetic` of `+`, `-`, `*`, `/` or `%` on two
    // operands of one type, `what` naming the operation; `negation` of unary
    // `-`; `convert_value` of a conversion of a value of C++ type `from` to
    // `to`; and `lower_update` of a compound assignment, an increment or a
    // decrement standing at the top of a full-expression, whose value it
    // stores and names (MEM-062). `requirements_` holds what each `Require`
    // node owes the definedness of, by node, for a reason to name.
    Lowered<Value> arithmetic(CXBinaryOperatorKind op, Value left, Value right, const std::string& what, CXCursor at);
    Lowered<Value> negation(Value operand, CXCursor at);
    Lowered<Value> convert_value(Value value, CXType from, CXType to, CXCursor at);
    Done lower_update(CXCursor top, const std::vector<CXCursor>& operands);
    void require(kernel::Proposition proposition, CXCursor at, const std::string& what);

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
    Done write_place(const Place& place, CXCursor at, const std::optional<Value>& value = std::nullopt);

    // The contents of a version (resource_contents.cpp, MEM-062): a scalar
    // automatic object's contents at `version` are named by a variable, which
    // is assigned `value` first where one is given; versions a call with a
    // pointer argument instantiates are named by none. The variables are
    // numbered once the body is lowered, after every other.
    struct Named {
        resource::Version version;
        kernel::IntType type;
        std::optional<std::uint32_t> assign;
    };
    void name_contents(resource::Version version, const kernel::IntType& type, const std::optional<Value>& value,
                       CXCursor at);
    void settle_contents();
    Lowered<PointerValue> pointer_value(CXCursor expression, unsigned depth);
    Done lower_alias(CXCursor variable, const std::string& name, std::vector<CXCursor> initializer);
    Done assign_pointer(CXCursor left, CXCursor right, CXCursor at);
    Done agree(const PathState& arriving, const PathState& target, CXCursor at) const;

    // Loops (resource_loops.cpp, MEM-060): the end of an iteration, or a
    // `continue`, returning to the head lowered in `head`.
    Done reach_head(const PathState& arriving, const PathState& head, CXCursor at) const;

    // Arrays and pointer arithmetic (resource_arrays.cpp, MEM-057).
    Done lower_array(CXCursor variable, const std::string& name, std::vector<CXCursor> initializer);
    Lowered<std::pair<PointerValue, Value>> pointer_and_index(const std::vector<CXCursor>& operands, unsigned depth);
    Lowered<Place> subscript_place(CXCursor expression, unsigned depth);
    Lowered<PointerValue> decayed_pointer(CXCursor array);
    Lowered<PointerValue> offset_pointer(CXCursor expression, unsigned depth);
    Lowered<PointerValue> offset_by(const PointerValue& base, const Value& index, bool negated, CXCursor at,
                                    std::optional<resource::PointerVar> into = std::nullopt);
    Done step_pointer(CXCursor statement, CXCursor pointer, std::optional<CXCursor> amount, bool negated);
    Lowered<Value> read_element(const Place& place, CXCursor at);
    Done write_element(const Place& place, CXCursor at, const std::optional<Value>& value = std::nullopt);
    void join_runs(std::size_t index, const std::vector<Route>& routes);
    void collapse_runs(LiveObject& object, bool renamed);

    // Contents where routes meet (resource_meets.cpp, MEM-061, MEM-062): the
    // join version a meet or a loop's head gives a scalar object initialized
    // on every route, which each route's `Assign` of its variable reaches,
    // that node and the version the route arrives with. `name_meet` follows
    // `join`, given the first route's state; `name_head` follows a head's
    // rejoin from `entry`; `arrive_named` follows `reach_head` on the ends of
    // one route; `settle_joins` names, once the body is lowered, every join
    // whose routes all bring named contents, as `settle_contents` does.
    struct Joined {
        resource::Version version;
        kernel::IntType type;
        std::vector<std::pair<std::uint32_t, resource::Version>> arrivals;
        // The variable, where a loop's head needs it before the body is
        // lowered: the counter of an array it initializes (MEM-061).
        std::optional<resource::LogicalVar> variable = std::nullopt;
    };
    [[nodiscard]] static bool names_scalar(const Live& live);
    void assign_joins(const PathState& arriving, const std::vector<std::pair<std::size_t, std::size_t>>& at,
                      CXCursor where);
    void name_meet(std::vector<Route>& routes, const PathState& first, CXCursor at);
    void name_head(const PathState& entry, CXCursor at);
    void arrive_named(const PathState& arriving, std::vector<OpenEnd>& ends, const PathState& head, CXCursor at);
    void settle_joins(const std::vector<resource::Version>& passed);
    std::vector<Joined> joined_;

    // Arrays a loop initializes as its counter advances (resource_advances.cpp,
    // MEM-057, MEM-061). At the head of a `for` or `while` loop whose condition
    // is `i < E`, `i` a local scalar counter whose head version is named and
    // whose value on entry is the literal `S`, and `E` a constant, an array
    // the body subscripts by `i` and that is not initialized throughout on
    // entry is planned as its elements below `S` as on entry, `[S, i)`
    // initialized and `[i, N)` in the state it had, the bound `i` the term of
    // `@Z` of the head's variable. In the path state the array stands as the
    // head's rejoin left it, one run, so that every other rule of the lowering
    // sees what it would see without this; each version that run takes by the
    // rules below stands for a shape of the plan, which `plan_advancing`
    // substitutes in each node's plan. A write of `a[i]`, `i` read at its head
    // version, makes element `i` initialized; where routes meet within the body
    // the shapes must agree; each back edge must bring element `i` written and
    // `i` advanced by one; the loop's exit by its condition holds `[S, E)`
    // initialized. Anything else the array meets fails the advance, and the
    // function is lowered again with that array rejoined at that head as
    // MEM-057 states (`lower_advancing`), so a shape this does not model keeps
    // the lowering it had without it. Nothing here decides anything: the
    // certificate checker proves every bound each step moves (MEM-018, MEM-020).
    struct Advance {
        CXCursor loop = clang_getNullCursor();
        CXCursor array = clang_getNullCursor();
        resource::RegionVar region;
        std::uint32_t leaves = 0;
        // The counter's object, its head version and the variable naming it.
        resource::PointerVar counter;
        resource::Version head;
        resource::LogicalVar variable;
        std::uint32_t start = 0;
        std::optional<std::uint32_t> bound;
        std::uint32_t head_node = 0;
        std::optional<std::uint32_t> branch;
        // The prefix below `start` as on entry, the initialized elements and
        // the rest, by their versions at the head.
        std::optional<LiveRun> prefix;
        resource::Version initialized;
        resource::Version rest;
        // The versions the path state's run takes: the head's, and each one
        // after element `i` is written, with the version of that element.
        resource::Version entered;
        std::vector<resource::Version> written;
        // The offset of a write the next node emitted makes (the plan at it).
        std::optional<kernel::Term> writing;
        bool active = true;
        bool failed = false;
    };
    void advance_head(const PathState& entry);
    void plan_advancing(std::vector<LiveObject>& live);
    std::optional<Done> advancing_write(const Place& place, CXCursor at);
    [[nodiscard]] bool advancing_element(const Place& place) const;
    void collapse_advance(const LiveObject& object);
    [[nodiscard]] std::vector<LiveObject> advancing_arrivals(std::size_t index, const std::vector<Route>& routes,
                                                             std::vector<LiveObject> arrivals);
    void advance_joined(std::size_t index, const std::vector<LiveObject>& arrivals);
    void advance_back_edge(const PathState& arriving, const std::vector<OpenEnd>& ends);
    void settle_advances(const std::vector<resource::LogicalVar>& unnamed);
    void fail_advance(Advance& advance);
    void record_value(resource::Version version, const kernel::Term& value);
    [[nodiscard]] std::optional<std::expected<ResourceProgram, ResourceRefusal>> lower_advancing(CXCursor definition);
    std::vector<Advance> advances_;
    std::vector<std::pair<resource::Version, kernel::Term>> values_;
    std::vector<std::pair<CXCursor, CXCursor>> unadvanced_;
    std::vector<std::pair<CXCursor, CXCursor>> failed_;
    bool relowering_ = false;
    bool advancing_ = true;
    bool advanced_ = false;

    // Class objects (resource_objects.cpp, MEM-066). A trivial class is laid
    // out once: its leaves in declaration order, each member a leaf interval
    // at `offset`, an array member its `extent` elements of `scalar`, a member
    // of class type that class's leaves. An object of one is followed as runs
    // of its leaves, as an array is. `ObjectPlace` is where a class object or
    // subobject is: the pointer an access goes through, the leaf offset of the
    // subobject in what that pointer designates, its first leaf in the region,
    // and whether it is all the pointer designates.
    struct ClassField {
        CXCursor declaration = clang_getNullCursor();
        std::string name;
        std::uint32_t offset = 0;
        std::uint32_t leaves = 1;
        kernel::IntType scalar;
        std::uint32_t extent = 0;
        std::optional<std::size_t> layout = std::nullopt;
    };
    struct ClassLayout {
        CXType type{};
        std::string name;
        std::uint32_t leaves = 0;
        std::vector<ClassField> fields;
        std::vector<kernel::IntType> leaf_types;
        // A class that declares a user-provided constructor or destructor
        // (MEM-067): its destructor's definition, null where it is not
        // user-provided, and whether a member has a default initializer.
        bool special = false;
        CXCursor destructor = clang_getNullCursor();
        bool initializers = false;
    };
    struct ObjectPlace {
        resource::PointerVar pointer;
        std::optional<resource::RegionVar> region;
        Live* object = nullptr;
        std::size_t layout = 0;
        std::uint32_t offset = 0;
        std::uint32_t first = 0;
        bool whole = true;
    };
    std::expected<std::size_t, std::string> class_layout(CXType type, unsigned depth = 0);
    [[nodiscard]] const ClassField* field_of(std::size_t layout, CXCursor member) const;
    Done lower_class_variable(CXCursor variable, const std::string& name, std::vector<CXCursor> initializer);
    Done lower_class_alias(CXCursor variable, const std::string& name, std::vector<CXCursor> initializer);
    Lowered<resource::ObjectState> initialize_object(CXCursor variable, const std::string& name, std::size_t layout,
                                                     const std::vector<CXCursor>& initializer);
    Done aggregate_reads(CXCursor list, std::size_t layout, unsigned depth);
    Done element_read(CXCursor element, const ClassField& field);
    Done copy_source(CXCursor source, std::size_t layout);
    Place leaf_place(const ObjectPlace& place, std::uint32_t leaf, CXCursor at);
    Lowered<ObjectPlace> object_place(CXCursor expression, unsigned depth);
    Lowered<ObjectPlace> pointed_object(CXCursor pointer, unsigned depth);
    Lowered<ObjectPlace> member_base(CXCursor access, unsigned depth);
    Lowered<Place> member_place(CXCursor access, unsigned depth);
    Lowered<PointerValue> member_array(CXCursor access, unsigned depth);
    Lowered<PointerValue> object_pointer(CXCursor expression, unsigned depth);
    Lowered<bool> assign_object(CXCursor expression);

    // Constructors and destructors (resource_special_members.cpp, MEM-067). A
    // constructor or destructor being lowered has `special_`: its class, and,
    // for a constructor, the runs of its normal outcome at the summary's
    // versions. A constructor is first lowered as a probe, which only meets
    // the state of each leaf over its returns. The object `this` designates is
    // the first live object, outside every scope.
    struct Special {
        bool constructor = true;
        std::size_t layout = 0;
        bool probe = false;
        bool returned = false;
        std::vector<resource::ObjectState> leaves;
        std::vector<LiveRun> outcome;
        // A non-static member function, `const` or not (MEM-065).
        bool member = false;
        bool read_only = false;
    };
    Done prepare_special(CXCursor definition);
    Done open_special(CXCursor definition);
    Done initialize_member(const ClassField& field, std::optional<CXCursor> initializer, CXCursor at);
    void settle_special(CXCursor at);
    Done finish_special(CXCursor definition);
    Lowered<bool> construct_object(CXCursor variable, const std::string& name, std::size_t layout,
                                   const std::vector<CXCursor>& initializer);
    Lowered<bool> destroy_object(std::size_t index, CXCursor at);
    Lowered<bool> destroy_explicitly(CXCursor call);
    Lowered<const resource::Summary*> special_summary(CXCursor member, CXCursor at);
    void call_special(CXCursor member, const resource::Summary& summary, resource::PointerVar object, CXCursor at);
    [[nodiscard]] Live* self();

    // Member functions (resource_member_functions.cpp, MEM-065). A
    // non-static member function is lowered as a constructor or destructor
    // is, its summary of `this` fixed by whether it is `const`; a call of one
    // passes the object it is called for.
    Done prepare_member(CXCursor definition);
    void settle_member();
    Done finish_member(CXCursor definition);
    Lowered<std::optional<Value>> lower_member_call(CXCursor call);

    // Reference parameters (resource_references.cpp, MEM-069). Each lvalue
    // reference parameter is a pointer parameter of the summary, after
    // `this`, in the one form its type fixes, and the object it designates is
    // held as the summary takes it, no scope of the function ending it. A
    // call binds each reference argument to the object it designates: its
    // pointer, the object's region, the leaf of an element or member, which
    // is a run of its own, and whether the callee gives it back at a version
    // of its own.
    struct Bound {
        Passed passed;
        std::optional<std::uint32_t> leaf;
        bool exclusive = false;
    };
    Done lower_reference_parameters(CXCursor definition);
    Lowered<Bound> reference_argument(CXCursor argument, CXCursor parameter);
    void after_references(const std::vector<Bound>& bound);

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

    // Dynamic arrays (resource_dynamic_arrays.cpp, MEM-064). `lower_new_array`
    // lowers `new T[N]...` into `into` as `lower_new` lowers `new T`, its
    // region one of `N` leaves released by `delete[]`; `declared` is whether
    // the unit declares an allocation or deallocation function of its own.
    // `release_dynamic` ends every element of what `pointer` designates and
    // releases its storage by `form`, whatever that is. `join_dynamic_runs`
    // meets the runs of the array at `index` of the objects no scope ends.
    Lowered<resource::RegionVar> lower_new_array(CXCursor expression, resource::PointerVar into,
                                                 const kernel::IntType& type, CXCursor at, bool declared);
    void release_dynamic(resource::PointerVar pointer, resource::RegionVar region, const kernel::IntType& type,
                         resource::ReleaseForm form, CXCursor at);
    void join_dynamic_runs(std::vector<Route>& routes, std::size_t index);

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
    std::vector<Named> named_;
    // The heads of the loops being lowered, innermost last: whether the head
    // is lowered with no rejoin, and the node it is once emitted (MEM-060).
    struct Head {
        bool straight = false;
        std::optional<std::uint32_t> node;
        // The loop statement, where its entry's `Assign`s stand (MEM-061).
        CXCursor statement = clang_getNullCursor();
    };
    std::vector<Head> heads_;
    // The trivial classes laid out so far (MEM-066).
    std::vector<ClassLayout> classes_;
    // The constructor or destructor being lowered (MEM-067).
    std::optional<Special> special_;
    // The rule the last class refused by `class_layout` is refused under:
    // MEM-066, or MEM-068 for a member that would own or designate storage.
    std::string class_rule_ = "MEM-066";
    // What each `Require` node owes the definedness of (MEM-063).
    std::vector<std::pair<std::uint32_t, std::string>> requirements_;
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

// Whether `type` is of class type, or a reference or a pointer to one, which
// MEM-066 lowers or refuses.
[[nodiscard]] bool resource_names_class(CXType type);

// A refusal of a form of class type under MEM-066.
[[nodiscard]] ResourceRefusal resource_class_unmodeled(CXCursor at, std::string what);

// Whether `definition` is a constructor or a destructor, which MEM-067 lowers
// as a function of its own or refuses.
[[nodiscard]] bool resource_special_member(CXCursor definition);

// Why the lowering refuses the member function `function` by name, as a
// definition or as a callee; none where MEM-065 admits its form, or where it
// is not a non-static member function.
[[nodiscard]] std::optional<ResourceRefusal> resource_member_refusal(CXCursor function);

// Whether `parameter` is declared a reference, lvalue or rvalue, which
// MEM-069 lowers or refuses.
[[nodiscard]] bool resource_reference_parameter(CXCursor parameter);

// Why the lowering refuses the reference parameter `parameter` of `function`
// by its type, under MEM-069; none where its form is one MEM-069 admits, the
// class it designates being laid out by the lowering.
[[nodiscard]] std::optional<ResourceRefusal> resource_reference_refusal(CXCursor function, CXCursor parameter);

// Why the lowering refuses `definition` for returning a reference (MEM-069);
// none where its result is not a reference.
[[nodiscard]] std::optional<ResourceRefusal> resource_reference_result(CXCursor definition);

// The implicit summary of each lvalue reference parameter of `definition`, in
// parameter order, by its type (MEM-069).
[[nodiscard]] std::vector<ImplicitReference> resource_implicit_references(CXCursor definition);

// Whether `definition` is a constructor or destructor defaulted where it is
// defined, which MEM-067 lowers as its implicit definition.
[[nodiscard]] bool resource_defaulted_special(CXCursor definition);

// The refusal of a call that does not stand where MEM-058 admits one.
[[nodiscard]] ResourceRefusal resource_call_inside(CXCursor call);

// Whether `expression`, without parentheses, is a call.
[[nodiscard]] bool resource_is_call(CXCursor expression);

// Why the function or special member `function` is reserved to the
// implementation, which MEM-052 and MEM-058 refuse to define or call: it has
// C language linkage, or is declared in a namespace C++ reserves. None where
// it is not.
[[nodiscard]] std::optional<std::string> resource_reserved(CXCursor function);

// Why the name of `declaration` is reserved to the implementation where it
// is declared: an identifier C++ reserves ([lex.name]), or at global
// namespace scope a name of the C standard library ([extern.names]). None
// where it is not (MEM-052, MEM-058).
[[nodiscard]] std::optional<std::string> resource_reserved_name(CXCursor declaration);

// Why `definition` is refused for what it is, before anything of its body is
// read: it is reserved to the implementation, or it may not be defined as the
// resource program follows functions, since it or its first declaration
// declares it `noreturn`, or has an attribute the lowering could not read,
// which may. None where it is neither (MEM-052).
[[nodiscard]] std::optional<ResourceRefusal> resource_definition_refusal(CXCursor definition);

// Why a call of the function `definition` defines is refused for what that
// function is, in the words of a call of `what`: it is reserved to the
// implementation; or it may not be called as the resource program follows
// calls, since its definition, its first declaration or `named`, the
// declaration of it the call found, declares it `noreturn` or has an
// attribute the lowering could not read; or it is `main`, which a program may
// not use. None where it is none of them (MEM-058).
[[nodiscard]] std::optional<std::string> resource_callee_refusal(std::string_view what, CXCursor named,
                                                                 CXCursor definition);

// The new-expression `expression` is, through parentheses and implicit
// conversions that only add qualifiers to what it points to (MEM-056).
[[nodiscard]] std::optional<CXCursor> resource_allocation(CXCursor expression);

// The refusal of a `new` that stands where MEM-056 admits none.
[[nodiscard]] ResourceRefusal resource_misplaced_new(CXCursor expression);

// Whether the new-expression `expression` allocates an array, or may: its
// type-id writes a bound, or names an array type or a template specialization
// with none (MEM-064).
[[nodiscard]] bool resource_new_array(CXCursor expression);

// A node of `program` that an edge returns to on a path from it: the head of
// a loop that may begin another iteration; none where the program has no
// cycle (MEM-060).
[[nodiscard]] std::optional<std::uint32_t> resource_iteration(const resource::Function& program);

// The refusal of a program, lowered from `definition`, with a loop that may
// begin another iteration, unless `evidence`, what the ordinary verification
// established of the verified definition with its identity, is of this
// definition and names every loop statement of it (MEM-060).
[[nodiscard]] std::expected<void, ResourceRefusal> resource_progress(const ResourceProgram& lowered,
                                                                     CXCursor definition,
                                                                     const TerminationEvidence* evidence);

} // namespace cppl::clangbridge::detail
