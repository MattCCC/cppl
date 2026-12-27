#pragma once

#include <clang-c/Index.h>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// Lambdas in a verified body (SPEC.md EXPR-029, F.13, CONSTRUCT-078): which
// calls run a lambda's body where they stand, what a lambda captures and how,
// and what its body may reach (closures.cpp, where each is documented).
namespace cppl::clangbridge::detail {

// A call whose lambda body is lowered where the call stands: a call of a
// closure local this body creates from a lambda expression, or of a lambda
// called where it is written.
struct ClosureCall {
    CXCursor call = clang_getNullCursor();
    CXCursor lambda = clang_getNullCursor();
    // The closure local; null for a lambda called where it is written.
    CXCursor closure = clang_getNullCursor();
    // The call operator the call runs: for a generic lambda, the
    // specialization Clang instantiated for this call.
    CXCursor call_operator = clang_getNullCursor();
    std::vector<CXCursor> arguments; // one per parameter, the closure aside
};

[[nodiscard]] std::optional<ClosureCall> closure_call(CXCursor call);

// A scalar selection with a direct lambda call in at least one arm and
// no other effects in its arms. A missing arm is a short-circuit constant.
[[nodiscard]] bool selects_closure(std::optional<CXCursor> when_true, std::optional<CXCursor> when_false);

// Whether `inner` is written inside the text of `outer`.
[[nodiscard]] bool written_inside(CXCursor inner, CXCursor outer);

// The lambda expression a local is initialized with, if it is a closure local.
[[nodiscard]] std::optional<CXCursor> closure_lambda(CXCursor declaration);

// Direct lvalue aliases share all capture versions with their owner.
[[nodiscard]] CXCursor closure_owner(CXCursor declaration);

// The expression naming a local copied by a same-type local declaration.
// The caller still checks that this type is a lambda's closure class.
[[nodiscard]] std::optional<CXCursor> local_copy_operand(CXCursor declaration);

// The body of a function, its last compound statement.
[[nodiscard]] CXCursor body_of(CXCursor function);

// A variable a lambda captures by copy, and the expression in the lambda that
// initializes the closure's copy of it, which is what tells the copy from the
// variable: the body names both by one name (C++ [expr.prim.lambda.capture]).
// For `*this`, the name is the class of the object `this` points to, which
// roots every place of that object.
struct CapturedCopy {
    CXCursor name = clang_getNullCursor();
    CXCursor copy = clang_getNullCursor();
    // In a copied closure the local roots each captured value. The field
    // is its logical projection, independent of the closure's ABI layout.
    std::optional<std::uint32_t> field = std::nullopt;
};

// What a lambda captures by copy: variables named in its capture, or captured
// by its `=` default, and the variables its init-captures declare, which hold a
// value or, for `&r = e`, are references.
struct Captures {
    std::vector<CapturedCopy> copied;
    std::vector<CXCursor> initialized;

    // A mutable call may change the closure itself, independently of
    // anything the body reaches by reference.
    [[nodiscard]] bool may_write_copies(CXCursor call_operator) const;
};

// The variable the initializer of a closure's copy names; null for any other
// expression.
[[nodiscard]] CXCursor captured_name(CXCursor copy);

// What initializes the variable `capture`, a child of `lambda`, declares, where
// it is an init-capture; null otherwise. libclang lists what stands inside such
// an initializer among the lambda's children, and not the initializer itself:
// `[&r = x]` never shows `x`, so whoever asks what a lambda names asks here.
[[nodiscard]] CXCursor capture_initializer(CXCursor capture, CXCursor lambda);

// A built-in ++ or -- on a named scalar, as the whole initializer.
[[nodiscard]] std::optional<CXCursor> capture_update(CXCursor initializer);

[[nodiscard]] std::expected<Captures, std::string> captures_of(CXCursor lambda);

// Why the body of `call_operator`, a lambda's, is not lowered where it is
// called, if it is not.
[[nodiscard]] std::optional<std::string> unmodeled_lambda(CXCursor call_operator, const Captures& captures,
                                                          const std::string& prefix);

// Whether a reference parameter bound to `argument` binds a temporary: an
// object, or a value, made where the call stands.
[[nodiscard]] bool binds_temporary(CXCursor argument);

// What a lambda's body may reach when it runs: the variables declared outside
// it that it names, which it did not capture by copy, and whether it may reach
// storage no name of it designates -- through a call, a pointer or `this`.
struct ClosureReach {
    std::vector<CXCursor> named;
    bool unnamed = false;
};

[[nodiscard]] ClosureReach closure_reach(const ClosureCall& call, const Captures& captures);

// The variable `captures` copies that the body of `call` reaches by another
// name -- a reference or a structured binding declared outside the lambda --
// which is the variable itself and not the copy, if there is one.
[[nodiscard]] std::optional<CXCursor> copied_by_another_name(const ClosureCall& call, const Captures& captures);

// The parameters that calls of lambdas in `root` bind by reference, and the
// references lambdas' init-captures declare, each with the variable what it is
// bound to lies in, both by the hash of their declarations.
[[nodiscard]] std::vector<std::pair<unsigned, unsigned>> bound_parameters(CXCursor root);

// Why closure local `closure` is named, within `scope`, outside a call
// or the construction of another local closure, if it is.
[[nodiscard]] std::optional<std::string> closure_escape(CXCursor scope, CXCursor closure);

// The bodies of the specializations of generic lambdas' call operators that
// the calls in `root` run, and in turn the calls in those run.
[[nodiscard]] std::vector<CXCursor> instantiated_lambda_bodies(CXCursor root);

} // namespace cppl::clangbridge::detail
