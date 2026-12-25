#include "throwing.hpp"

#include "cppl/clang/ast.hpp"

#include <algorithm>
#include <functional>
#include <iterator>
#include <set>
#include <string>
#include <variant>
#include <vector>

namespace cppl::elaboration::detail {

namespace {

// Visits `expr` and every expression beneath it until `visit` answers true. What
// an edge without a site evaluates first its other continuation evaluates too,
// and no exception ends the path it does so on, so only that other one is read.
bool any_node(const clangbridge::Expr& expr, const std::function<bool(const clangbridge::Expr&)>& visit) {
    if (visit(expr)) {
        return true;
    }
    if (const auto* edge = std::get_if<clangbridge::ExceptionalEdge>(&expr.node);
        edge != nullptr && edge->kind == clangbridge::ExceptionalEdge::Kind::OperandOrder &&
        edge->operands.size() == 2) {
        return any_node(edge->operands.front(), visit);
    }
    bool found = false;
    const auto search = [&](const std::vector<clangbridge::Expr>& children) {
        for (const clangbridge::Expr& child : children) {
            if (!found) {
                found = any_node(child, visit);
            }
        }
    };
    std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.operands; }) {
                search(node.operands);
            }
            if constexpr (requires { node.arguments; }) {
                search(node.arguments);
            }
            if constexpr (requires { node.extent; }) {
                search(node.extent);
            }
            if constexpr (requires { node.body; }) {
                search(node.body);
            }
        },
        expr.node);
    return found;
}

// Whether `call` may run a function of `throwing`: the one it names, or an
// override its dispatch may run instead (SPEC.md CLASS-016). A library summary
// and a validation's probe are no function of this unit: whether the library
// operation a summary models may throw is read from its declaration, as a site
// of the body (Function::throwing_sites), never from the summary.
bool runs_throwing(const clangbridge::Call& call, const std::set<std::string>& throwing) {
    if (call.library.has_value() || call.validation.has_value()) {
        return false;
    }
    return throwing.contains(call.callee_usr) ||
           std::ranges::any_of(call.dispatch, [&](const std::string& target) { return throwing.contains(target); });
}

// The sites each exceptional continuation of `expr` models and no exception
// leaves by: a handler catches what any of them throws, and nothing after it
// throws (SPEC.md EXCEPTCONCUR-007). A site a continuation that does end by an
// exception models too is none.
std::vector<clangbridge::ThrowingSite> caught_sites(const clangbridge::Expr& expr) {
    std::vector<clangbridge::ThrowingSite> caught;
    std::vector<clangbridge::ThrowingSite> leaving;
    any_node(expr, [&](const clangbridge::Expr& node) {
        if (const auto* edge = std::get_if<clangbridge::ExceptionalEdge>(&node.node)) {
            const bool leaves =
                edge->operands.size() != 2 || any_node(edge->operands.back(), [](const clangbridge::Expr& inner) {
                    return std::holds_alternative<clangbridge::ExceptionalExit>(inner.node);
                });
            std::ranges::copy(edge->sites, std::back_inserter(leaves ? leaving : caught));
        }
        return false;
    });
    std::erase_if(caught, [&](const clangbridge::ThrowingSite& site) {
        return std::ranges::any_of(leaving, [&](const clangbridge::ThrowingSite& other) {
            return other.callee_usr == site.callee_usr && other.location == site.location;
        });
    });
    return caught;
}

} // namespace

bool shown(const std::string& usr, const std::vector<clangbridge::Function>& functions,
           const std::set<std::string>& throwing) {
    return !usr.empty() && !throwing.contains(usr) && std::ranges::any_of(functions, [&](const auto& candidate) {
        return candidate.usr == usr && candidate.returned_value.has_value();
    });
}

std::set<std::string> may_throw(const std::vector<clangbridge::Function>& functions) {
    std::set<std::string> throwing;
    for (const clangbridge::Function& function : functions) {
        const bool throws = !function.returned_value.has_value() || exits_by_exception(*function.returned_value);
        if (throws) {
            throwing.insert(function.usr);
        }
    }
    for (bool grew = true; grew;) {
        grew = false;
        for (const clangbridge::Function& function : functions) {
            if (throwing.contains(function.usr) || !function.returned_value.has_value()) {
                continue;
            }
            if (first_throwing_call(*function.returned_value, throwing) != nullptr ||
                first_unshown_site(function, functions, throwing) != nullptr ||
                first_unshown_unsafe(function, functions, throwing) != nullptr) {
                throwing.insert(function.usr);
                grew = true;
            }
        }
    }
    return throwing;
}

const clangbridge::Call* first_throwing_call(const clangbridge::Expr& expr, const std::set<std::string>& throwing) {
    const auto runs = [&](const clangbridge::Expr& node) {
        const auto* call = std::get_if<clangbridge::Call>(&node.node);
        return call != nullptr && runs_throwing(*call, throwing) ? call : nullptr;
    };
    if (!any_node(expr, [&](const clangbridge::Expr& node) { return runs(node) != nullptr; })) {
        return nullptr;
    }
    const std::vector<clangbridge::ThrowingSite> caught = caught_sites(expr);
    const clangbridge::Call* found = nullptr;
    any_node(expr, [&](const clangbridge::Expr& node) {
        const clangbridge::Call* call = runs(node);
        if (call == nullptr || std::ranges::any_of(caught, [&](const clangbridge::ThrowingSite& site) {
                return site.callee_usr == call->callee_usr && site.location == node.location;
            })) {
            return false;
        }
        found = call;
        return true;
    });
    return found;
}

bool exits_by_exception(const clangbridge::Expr& expr) {
    if (std::holds_alternative<clangbridge::ExceptionalExit>(expr.node)) {
        return true;
    }
    // The exceptional continuation of a statement is reached only where one
    // of its sites throws, and each site is one of the body's own, which the
    // fixpoint reads (Function::throwing_sites).
    if (const auto* edge = std::get_if<clangbridge::ExceptionalEdge>(&expr.node)) {
        return !edge->operands.empty() && exits_by_exception(edge->operands.front());
    }
    bool found = false;
    std::visit(
        [&](const auto& node) {
            const auto search = [&](const std::vector<clangbridge::Expr>& children) {
                found = found || std::ranges::any_of(children, [](const clangbridge::Expr& child) {
                            return exits_by_exception(child);
                        });
            };
            if constexpr (requires { node.operands; }) {
                search(node.operands);
            }
            if constexpr (requires { node.arguments; }) {
                search(node.arguments);
            }
            if constexpr (requires { node.extent; }) {
                search(node.extent);
            }
            if constexpr (requires { node.body; }) {
                search(node.body);
            }
        },
        expr.node);
    return found;
}

const clangbridge::Function::ExposedCall* first_unshown_exposed(const clangbridge::Function& function,
                                                                const std::vector<clangbridge::Function>& functions,
                                                                const std::set<std::string>& throwing) {
    const auto found = std::ranges::find_if(
        function.exposed_calls, [&](const auto& call) { return !shown(call.callee_usr, functions, throwing); });
    return found == function.exposed_calls.end() ? nullptr : &*found;
}

const clangbridge::Function::ExposedCall* first_unshown_site(const clangbridge::Function& function,
                                                             const std::vector<clangbridge::Function>& functions,
                                                             const std::set<std::string>& throwing) {
    const auto found = std::ranges::find_if(
        function.throwing_sites, [&](const auto& site) { return !shown(site.callee_usr, functions, throwing); });
    return found == function.throwing_sites.end() ? nullptr : &*found;
}

const clangbridge::Function::ExposedCall* first_unshown_unsafe(const clangbridge::Function& function,
                                                               const std::vector<clangbridge::Function>& functions,
                                                               const std::set<std::string>& throwing) {
    const auto found = std::ranges::find_if(
        function.unsafe_throwing, [&](const auto& site) { return !shown(site.callee_usr, functions, throwing); });
    return found == function.unsafe_throwing.end() ? nullptr : &*found;
}

} // namespace cppl::elaboration::detail
