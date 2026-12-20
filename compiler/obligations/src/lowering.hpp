#pragma once

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/refinement_index.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <functional>
#include <map>
#include <optional>
#include <string>
#include <vector>

namespace cppl::obligations::detail {

struct Failure {
    std::string reason;
    source::SourceLocation location;
    std::string missing_symbol;
};

using DefinitionMap = std::map<std::string, kernel::DefId>;
// The definitions a specification may apply only where it owes their
// preconditions (`Program::guarded`, SPEC.md PURE-008); null where nothing may
// apply one.
using Guarded = const std::vector<GuardedDefinition>*;
using CallBindings = std::map<std::uint32_t, std::size_t>;

// SPECEXPR-006. Index trees have no VIR expression IDs. Number their
// characterized applications privately, in postorder, and match the
// entire resolved tree before reading its clause binder. Zero is reserved
// for ordinary definitions. None of these positions comes from an archive.
struct IndexApplications {
    std::vector<const source::BoundIndex*> terms;
    CallBindings calls;
    Guarded guards = nullptr;
};
// The value each logical version of a local denotes, for the versions a path
// has established before the expression being lowered.
using VersionBindings = std::map<std::uint32_t, const vir::Expr*>;
// The versions that denote a bound variable rather than a value to replay: a
// loop's head versions, each at its binder position. Only what the path states
// about them is known.
using OpaqueBindings = std::map<std::uint32_t, std::size_t>;

std::optional<kernel::Type> core_type(const vir::Type& type);
// With `guarded`, a specification's term: it may apply the guarded definitions
// and read case-analysis payloads, each of which the specification owes.
std::expected<kernel::Term, Failure> lower_value(const vir::Expr& expression, const DefinitionMap& definitions,
                                                 std::size_t binders, const CallBindings* calls = nullptr,
                                                 const VersionBindings* versions = nullptr,
                                                 const OpaqueBindings* opaque = nullptr, Guarded guarded = nullptr);
std::expected<kernel::Proposition, Failure> lower_predicate(const vir::Expr& expression, const Program& program,
                                                            const DefinitionMap& definitions, std::size_t binders);
// A source proposition in a path scope. Source quantifier indices are relative
// to the function's parameters, not to the path's additional logical binders.
// Local versions are replayed from the unmodified path, never from a renamed
// copy of a value. Loop entry, head and preservation use this same operation.
std::expected<kernel::Proposition, Failure> lower_scoped_predicate(
    const vir::Expr& expression, const Program& program, const DefinitionMap& definitions,
    std::size_t source_parameters, std::size_t logical_binders, const CallBindings& calls,
    const VersionBindings& versions, const OpaqueBindings& opaque);
// What `value` must satisfy to stand as a value of `type`: the predicate of
// every refinement the type names, and of every refined component, or nothing
// for a type that names none (SPEC.md 17.2, 17.6). A refinement `program` has
// not stated is a failure, never an empty requirement.
std::expected<std::optional<kernel::Proposition>, Failure> refinement_membership(const Program& program,
                                                                                 const vir::Type& type,
                                                                                 const kernel::Term& value);
ObligationId identify_goal(const kernel::Context& context, const std::string& subject, const kernel::Proposition& goal);
void generate_contracts(const vir::Module& module, const DefinitionMap& pure_definitions, Program& program,
                        diagnostics::Engine& engine, const std::function<std::string(const Failure&)>& explain,
                        const Imports& imports);

// A contract statement's canonical identity and its description (SPEC.md
// TUBOUND-004). `plan` must already state the contract: its parameter and result
// types, preconditions and postcondition. With `Measures::Requested`, each
// measure is replaced by whether termination is asked for at all, and the
// definitions only a measure reaches do not enter it: the identity another
// unit compares (ContractVerification::interface_statement). Each guarded
// definition reached is stated with its precondition.
enum class Measures : std::uint8_t { Stated, Requested };
struct Statement {
    source::Digest identity;
    std::string description;
};
[[nodiscard]] std::expected<Statement, Failure> state_statement(const vir::Function& function,
                                                                const ContractVerification& plan,
                                                                const kernel::Context& context,
                                                                const DefinitionMap& pure_definitions, Guarded guarded,
                                                                Measures measures = Measures::Stated);

} // namespace cppl::obligations::detail
