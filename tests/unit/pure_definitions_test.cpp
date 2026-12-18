// SPEC: PURE-001, PURE-002, PURE-003, PURE-004, PURE-005, ARITH-011
#include "body_walks.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/testing/test.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"

#include <variant>

namespace {
namespace v = cppl::vir;
using cppl::elaboration::detail::local_definition;

v::Expr scalar() {
    v::Expr expr;
    expr.type = v::Type::integer(32, false);
    expr.node = v::ParameterRef{0, "x"};
    return expr;
}
v::Expr binding() {
    auto read = scalar();
    read.node = v::PlaceRef{1, {}};
    auto body = scalar();
    body.node = v::PlaceVersion{1, {}, {scalar(), read}, read.type};
    return body;
}
} // namespace

CPPL_TEST(only_versions_of_whole_local_scalars_can_be_substituted) {
    auto body = binding();
    auto& write = std::get<v::PlaceVersion>(body.node);
    auto& read = std::get<v::PlaceRef>(write.operands.back().node);
    CPPL_CHECK(local_definition(body));
    for (auto root : {v::PlaceRoot::Kind::Parameter, v::PlaceRoot::Kind::Deref}) {
        read.place.root.kind = root;
        CPPL_CHECK(!local_definition(body));
        read.place.root.kind = v::PlaceRoot::Kind::Local;
        write.place.root.kind = root;
        CPPL_CHECK(!local_definition(body));
        write.place.root.kind = v::PlaceRoot::Kind::Local;
    }
    write.place.path.emplace_back();
    CPPL_CHECK(!local_definition(body));
    write.place.path.clear();
    read.place.path.emplace_back();
    CPPL_CHECK(!local_definition(body));
    read.place.path.clear();
    write.declared.refinements.emplace_back();
    CPPL_CHECK(!local_definition(body));
    write.declared = v::Type::integer(16, false);
    CPPL_CHECK(!local_definition(body));
    write.declared = body.type;
    write.operands.pop_back();
    CPPL_CHECK(!local_definition(body));
}

CPPL_TEST(a_local_helper_cannot_hide_a_boundary_in_an_argument_or_an_arm) {
    const auto accepted = [](const v::Call& call) {
        auto body = binding();
        std::get<v::PlaceVersion>(body.node).operands.front().node = call;
        return local_definition(body);
    };
    v::Call call;
    call.arguments.push_back(scalar());
    CPPL_CHECK(accepted(call));
    call.effects.emplace_back();
    CPPL_CHECK(!accepted(call));
    call.effects.clear();
    call.dispatch.emplace_back();
    CPPL_CHECK(!accepted(call));
    call.dispatch.clear();
    call.library.emplace();
    CPPL_CHECK(!accepted(call));
    call.library.reset();
    call.validation = "Checked";
    CPPL_CHECK(!accepted(call));
    call.validation.reset();
    call.formal_membership = "Checked";
    CPPL_CHECK(!accepted(call));
    call.formal_membership.reset();
    call.dependent_equality = true;
    CPPL_CHECK(!accepted(call));
    call.dependent_equality = false;
    call.arguments.front().type.representation.kind = cppl::source::RepresentationKind::Pointer;
    CPPL_CHECK(!accepted(call));
    call.arguments.front() = scalar();
    call.arguments.front().type.refinements.emplace_back();
    CPPL_CHECK(!accepted(call));
    auto branch = scalar();
    auto condition = scalar();
    condition.type = v::Type::boolean();
    auto arm = scalar();
    arm.node = v::UnknownVersion{};
    branch.node = v::Conditional{{condition, scalar(), arm}};
    CPPL_CHECK(!local_definition(branch));
}
