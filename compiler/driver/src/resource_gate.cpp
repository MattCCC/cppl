#include "resource_gate.hpp"

#include "cppl/artifact/certificate.hpp"
#include "cppl/artifact/evidence.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/version.hpp"
#ifdef CPPL_CAPTURE_REPLAY
#include "cppl/obligations/replay_observation.hpp"
#endif
#include "cppl/obligations/resource_certificate.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "evidence_io.hpp"
#include "resource_capture.hpp"
#include "resource_contracts.hpp"
#include "resource_implicit.hpp"
#include "resource_isolation.hpp"
#include "resource_meet_facts.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <map>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::driver::detail {
namespace {

// Keep this first producer within the logical kernel's closure/term depth
// and the evidence reader's bounds. A larger program is not certified by
// skipping a node or truncating its obligations.
constexpr std::size_t kMaxStandaloneNodes = 512;
constexpr std::size_t kMaxStandaloneLogical = 96;
constexpr std::size_t kMaxStandaloneObligations = 2048;
constexpr std::size_t kMaxStandaloneLive = 128;
// One unit's document: every function it certifies together (MEM-058).
constexpr std::size_t kMaxUnitObligations = 8192;

using Plan = std::vector<std::vector<obligations::PlannedChunk>>;
using Result = std::expected<void, std::string>;

bool digest_spelling(std::string_view digest) {
    return digest.size() == 64 && std::ranges::all_of(digest, [](char value) {
               return (value >= '0' && value <= '9') || (value >= 'a' && value <= 'f');
           });
}

std::string implementation_of(std::string_view runtime_digest, std::string_view configuration,
                              std::string_view symbol) {
    source::Hasher identity;
    identity.update_field("cppl-compile-local-resource-v1");
    identity.update_field(runtime_digest);
    identity.update_field(configuration);
    identity.update_field(symbol);
    return identity.finish().to_hex();
}

// A summary that requires nothing, leaves nothing and states no fact.
bool states_nothing(const resource::Summary& contract) {
    return contract.origin == resource::SummaryOrigin::Checked && contract.pointer_parameters == 0 &&
           contract.pointer_results == 0 && contract.fresh_regions == 0 && contract.regions == 0 &&
           contract.logical_parameters.empty() && contract.ghost_parameters.empty() && contract.preconditions.empty() &&
           contract.normal.facts.empty() && contract.live.empty() &&
           (!contract.exceptional.has_value() || *contract.exceptional == resource::Outcome{}) &&
           contract.pre == resource::ResourceState{} && contract.normal.state == resource::ResourceState{};
}

// `stated` is the summary the compile derived from the function's verified
// contract, or null where it states none (MEM-059).
std::expected<Plan, std::string> plan_of(const clangbridge::ResourceProgram& lowered, const resource::Summary* stated) {
    const auto& program = lowered.program;
    if (program.nodes.empty() || program.nodes.size() > kMaxStandaloneNodes ||
        program.logical.size() > kMaxStandaloneLogical || lowered.live.size() != program.nodes.size() ||
        lowered.locations.size() != program.nodes.size()) {
        return std::unexpected("the standalone resource graph exceeds its bounds or has an incomplete node inventory");
    }
    // A callee is named by its identity alone; the gate binds the
    // implementation identity of every function of the document itself.
    if (std::ranges::any_of(program.callees, [&](const resource::Callee& callee) {
            return callee.symbol.empty() || !callee.implementation.empty() || callee.symbol == program.contract.symbol;
        })) {
        return std::unexpected("a callee of the standalone resource program is unnamed, bound already, or itself");
    }
    // A program states the summary the compile derived from its verified
    // definition's contract, compared atom by atom, or none: never a contract
    // of its own making (MEM-033, MEM-059).
    if (stated != nullptr && !(program.contract == *stated)) {
        return std::unexpected("the resource program does not state the summary its verified contract states");
    }
    if (stated == nullptr && !states_nothing(program.contract)) {
        return std::unexpected("a standalone resource certificate cannot rest on a contract assumption");
    }
    // Do not admit additional resource operations merely because a future
    // lowering learns to produce them. A source contract is admitted only as
    // the summary the compile derived from it (MEM-059); a call is admitted
    // only with no exceptional edge, to a callee of the same document
    // (MEM-058). Dynamic storage is admitted as
    // `new` and `delete` of one scalar, and `new[]` and `delete[]` of a
    // constant number of them (MEM-064), whose allocation alone may exit by an
    // exception, which leaves holding nothing (MEM-056).
    for (const resource::Node& node : program.nodes) {
        const auto& op = node.operation;
        const auto* acquire = std::get_if<resource::Acquire>(&op);
        const bool dynamic = acquire != nullptr && acquire->storage == resource::StorageKind::Dynamic &&
                             (acquire->form == resource::ReleaseForm::DeleteScalar ||
                              acquire->form == resource::ReleaseForm::DeleteArray) && // MEM-064
                             acquire->deallocator.empty();
        if (acquire != nullptr) {
            const bool automatic = acquire->storage == resource::StorageKind::Automatic &&
                                   acquire->form == resource::ReleaseForm::ScopeEnd && !acquire->may_return_null;
            if (!automatic && !dynamic) {
                return std::unexpected("the standalone slice admits automatic storage and 'new' of scalars only");
            }
        } else if (const auto* release = std::get_if<resource::Release>(&op)) {
            if ((release->form != resource::ReleaseForm::ScopeEnd &&
                 release->form != resource::ReleaseForm::DeleteScalar &&
                 release->form != resource::ReleaseForm::DeleteArray) ||
                !release->deallocator.empty()) {
                return std::unexpected("the standalone slice releases automatic storage at scope exit and 'new' "
                                       "of scalars by 'delete' or 'delete[]' only");
            }
        } else if (!std::holds_alternative<resource::Unwind>(op) && !std::holds_alternative<resource::Terminate>(op) &&
                   !std::holds_alternative<resource::Assign>(op) && !std::holds_alternative<resource::Branch>(op) &&
                   !std::holds_alternative<resource::TestNull>(op) && !std::holds_alternative<resource::Begin>(op) &&
                   !std::holds_alternative<resource::Read>(op) && !std::holds_alternative<resource::Write>(op) &&
                   !std::holds_alternative<resource::End>(op) && !std::holds_alternative<resource::Copy>(op) &&
                   !std::holds_alternative<resource::Null>(op) && !std::holds_alternative<resource::Call>(op) &&
                   !std::holds_alternative<resource::Offset>(op) &&
                   !std::holds_alternative<resource::Member>(op) &&  // a member of a class object (MEM-066)
                   !std::holds_alternative<resource::Require>(op) && // an operation's definedness (MEM-063)
                   !std::holds_alternative<resource::Return>(op)) {
            return std::unexpected(
                "the resource program contains an operation outside the standalone certificate slice");
        }
        if (node.edges.size() > 2 || std::ranges::any_of(node.edges, [&](const resource::Edge& edge) {
                return edge.target >= program.nodes.size() ||
                       (edge.kind == resource::EdgeKind::Exceptional && !dynamic);
            })) {
            return std::unexpected("the standalone resource graph contains an invalid or exceptional edge");
        }
    }
    Plan plan;
    plan.reserve(lowered.live.size());
    for (const auto& live : lowered.live) {
        if (live.size() > kMaxStandaloneLive) {
            return std::unexpected("the standalone resource plan exceeds its live-object bound");
        }
        std::vector<obligations::PlannedChunk> chunks;
        chunks.reserve(live.size());
        for (const auto& object : live) {
            if (object.region.value >= program.regions || object.version.value >= program.versions ||
                std::ranges::any_of(
                    chunks, [&](const obligations::PlannedChunk& chunk) { return chunk.region == object.region; })) {
                return std::unexpected("the standalone resource plan contains a duplicate or out-of-range identity");
            }
            // Guarded resources are held by no chunk until a test opens them
            // (MEM-014, MEM-056).
            if (object.guarded) {
                continue;
            }
            if (object.runs.empty()) {
                chunks.push_back({object.region, object.state, object.version});
                continue;
            }
            // An array's elements, planned run by run; the producer refuses
            // runs that do not follow one another, the checker the rest (MEM-057).
            if (object.runs.size() > kMaxStandaloneLive || chunks.size() + object.runs.size() > kMaxStandaloneLive) {
                return std::unexpected("the standalone resource plan exceeds its live-object bound");
            }
            for (const auto& run : object.runs) {
                if (run.version.value >= program.versions) {
                    return std::unexpected("the standalone resource plan contains an out-of-range identity");
                }
                chunks.push_back({object.region, run.state, run.version,
                                  obligations::PlannedLeaves{run.lo, run.hi, run.from, run.to}}); // MEM-061
            }
        }
        plan.push_back(std::move(chunks));
    }
    return plan;
}

// What an obligation the kernel did not prove owes, where it is a `Require`'s
// definedness of an operation (MEM-063): diagnostic text only.
std::string definedness_of(const obligations::ProducedCertificate& produced, std::size_t position,
                           const clangbridge::ResourceProgram& lowered) {
    if (position >= produced.owing.size()) {
        return {};
    }
    const std::uint32_t node = produced.owing[position];
    for (const auto& [required, what] : lowered.requirements) {
        if (required == node && node < lowered.locations.size()) {
            return "SPEC.md MEM-063: the definedness of " + what + " at " + source::describe(lowered.locations[node]) +
                   " is not proven: ";
        }
    }
    return {};
}

// Proves each obligation the producer cited, appending it to `document` at
// the position the certificate cites it by.
Result prove_owed(const kernel::Context& context, const obligations::ProducedCertificate& produced,
                  std::string_view symbol, const source::SourceLocation& location, artifact::EvidenceDocument& document,
                  const clangbridge::ResourceProgram& lowered) {
    if (produced.obligations.size() > kMaxStandaloneObligations ||
        document.obligations.size() + produced.obligations.size() > kMaxUnitObligations) {
        return std::unexpected("the standalone resource certificate exceeds its obligation bound");
    }
    for (std::size_t position = 0; position < produced.obligations.size(); ++position) {
        const auto& goal = produced.obligations[position];
        const std::size_t index = document.obligations.size();
        const auto candidate = automation::propose(context, goal);
        if (!candidate) {
            return std::unexpected(definedness_of(produced, position, lowered) +
                                   "no proof candidate for resource obligation " + std::to_string(index));
        }
        const auto checked = kernel::check(context, goal, candidate->proof, kernel::CoreLimits{});
#ifdef CPPL_CAPTURE_REPLAY
        obligations::observe_auxiliary_check("resource certificate obligation", context, goal, candidate->proof,
                                             location, checked.has_value());
#endif
        if (!checked || !checked->matches_context(context) || !(checked->proposition() == goal)) {
            return std::unexpected(definedness_of(produced, position, lowered) +
                                   "the logical kernel refused resource obligation " + std::to_string(index) + ": " +
                                   (checked ? std::string("mismatched judgment") : checked.error().detail));
        }
        artifact::EvidenceObligation entry;
        entry.id = "resource:" + std::to_string(index);
        entry.origin = "resource certificate obligation";
        entry.subject = std::string(symbol);
        entry.location = {location.file, location.line, location.column};
        entry.strategy = candidate->strategy;
        entry.goal = goal;
        entry.proof = candidate->proof;
        document.obligations.push_back(std::move(entry));
    }
    return {};
}

// Where a refused access stands and which End or Release ended what it
// designates (RFC 0031 section 10): diagnostic text only, never a verdict.
std::string lapsed(const clangbridge::ResourceProgram& lowered, const std::optional<resource::Lapse>& lapse) {
    if (!lapse || lapse->node >= lowered.locations.size() || lapse->by >= lowered.locations.size()) {
        return {};
    }
    const bool released = lapse->event == resource::Lapse::Event::Release;
    return "; the access at " + source::describe(lowered.locations[lapse->node]) + " designates " +
           (released ? "storage released at " : "an object whose lifetime ended at ") +
           source::describe(lowered.locations[lapse->by]);
}

// The rule a refusal of the resource calculus names first, as the checker
// and the producer through its rules name it, "MEM-" and three digits
// (SPEC.md MEM-022), or `otherwise` where it names none: diagnostic text only.
std::string named_rule(std::string_view refusal, std::string_view otherwise) {
    for (std::size_t at = refusal.find("MEM-"); at != std::string_view::npos; at = refusal.find("MEM-", at + 1)) {
        const std::string_view digits = refusal.substr(at + 4, 3);
        if (digits.size() == 3 && std::ranges::all_of(digits, [](char c) { return c >= '0' && c <= '9'; }) &&
            (at + 7 == refusal.size() || refusal[at + 7] < '0' || refusal[at + 7] > '9')) {
            return std::string(refusal.substr(at, 7));
        }
    }
    return std::string(otherwise);
}

// What the gate knows of one unit's functions: why each is refused, if it is,
// and which of them each calls.
class Unit {
  public:
    Unit(std::span<const RuntimeFunction> functions, std::string_view digest, std::string_view configuration,
         const DerivedResourceContracts& contracts)
        : functions_(functions),
          digest_(digest),
          configuration_(configuration),
          contracts_(&contracts),
          refused_(functions.size()),
          rules_(functions.size()),
          plans_(functions.size()),
          calls_(functions.size()) {}

    std::vector<RuntimeJudgment> run() {
        if (!digest_spelling(digest_) || configuration_.empty()) {
            for (auto& refusal : refused_) {
                refusal = "the runtime resource program lacks its source or semantic identity";
            }
            return results();
        }
        index();
        recursion();
        propagate();
        // A function whose certificate cannot be produced, proven or checked
        // is not covered, and neither is any function calling it; the
        // document is made again without them, at most once per function. A
        // document the first attempt checks is the only one made.
        for (std::size_t attempt = 0; attempt <= functions_.size(); ++attempt) {
            if (certify()) {
                break;
            }
            propagate();
        }
        return results();
    }

  private:
    [[nodiscard]] const resource::Function& program(std::size_t index) const {
        return functions_[index].program->program;
    }

    void index() {
        std::map<std::string, std::size_t> symbols;
        for (std::size_t index = 0; index < functions_.size(); ++index) {
            const RuntimeFunction& function = functions_[index];
            if (function.symbol.empty()) {
                refused_[index] = "the runtime resource program lacks its source or semantic identity";
                continue;
            }
            const auto [known, fresh] = symbols.try_emplace(function.symbol, index);
            if (!fresh) {
                refused_[index] = refused_[known->second] = "two runtime definitions of the unit have one identity";
                continue;
            }
            // The summary of a verified contract is this definition's only
            // where its definition is this one: the same identity, at the
            // place the verified definition names the function (MEM-059).
            const resource::Summary* stated = nullptr;
            if (const auto derived = contracts_->find(function.symbol); derived != contracts_->end()) {
                if (!derived->second.summary) {
                    refused_[index] = "its resource contract is not modeled: " + derived->second.summary.error();
                    continue;
                }
                if (!(derived->second.definition == function.location)) {
                    refused_[index] = "the verified definition stating its resource contract, at " +
                                      source::describe(derived->second.definition) + ", is not this runtime definition";
                    continue;
                }
                stated = &*derived->second.summary;
            }
            if (function.program == nullptr) {
                refused_[index] = function.refusal.empty() ? "it has no modeled program" : function.refusal;
                continue;
            }
            if (function.program->program.contract.symbol != function.symbol) {
                refused_[index] = "the resource program names another definition";
                continue;
            }
            // A constructor's, destructor's or member function's summary of
            // the object `this` designates is derived from its class and body
            // by the lowering, in its rule's one form, never stated (MEM-065,
            // MEM-067).
            // So is a reference parameter's, by its type (MEM-069).
            if (stated == nullptr && (function.program->implicit != clangbridge::ImplicitSummary::None ||
                                      !function.program->references.empty())) {
                if (auto form = implicit_summary_form(*function.program); !form) {
                    refused_[index] = std::move(form.error());
                    continue;
                }
                stated = &function.program->program.contract;
            }
            auto plan = plan_of(*function.program, stated);
            if (!plan) {
                refused_[index] = std::move(plan.error());
                continue;
            }
            plans_[index] = std::move(*plan);
        }
        for (std::size_t index = 0; index < functions_.size(); ++index) {
            if (refused_[index] || functions_[index].program == nullptr) {
                continue;
            }
            for (const resource::Callee& callee : program(index).callees) {
                const auto found = symbols.find(callee.symbol);
                if (found == symbols.end()) {
                    refused_[index] = "it calls a function this unit does not define as a runtime definition the "
                                      "profile checks (SPEC.md MEM-058)";
                    break;
                }
                // A callee that can exit by an exception needs an exceptional
                // edge at the call, which the lowering does not make yet.
                const RuntimeFunction& called = functions_[found->second];
                if (called.program != nullptr && called.program->program.contract.exceptional.has_value()) {
                    refused_[index] = "it calls '" + called.name +
                                      "', which can exit by an exception, and the resource program makes no "
                                      "exceptional edge at a call yet (SPEC.md MEM-058)";
                    break;
                }
                calls_[index].push_back(found->second);
            }
        }
    }

    // A function calling itself through others is recursive (MEM-058). Those
    // that call no remaining function are removed until none is left but the
    // ones on a cycle and those reaching one; of these, the ones that reach
    // themselves are on a cycle.
    void recursion() {
        const std::size_t count = functions_.size();
        std::vector<bool> remaining(count, false);
        for (std::size_t index = 0; index < count; ++index) {
            remaining[index] = !refused_[index];
        }
        for (bool removed = true; removed;) {
            removed = false;
            for (std::size_t index = 0; index < count; ++index) {
                if (remaining[index] &&
                    std::ranges::none_of(calls_[index], [&](std::size_t callee) { return remaining[callee]; })) {
                    remaining[index] = false;
                    removed = true;
                }
            }
        }
        for (std::size_t start = 0; start < count; ++start) {
            if (!remaining[start]) {
                continue;
            }
            std::vector<bool> seen(count, false);
            std::vector<std::size_t> pending(calls_[start].begin(), calls_[start].end());
            bool cycle = false;
            while (!pending.empty() && !cycle) {
                const std::size_t next = pending.back();
                pending.pop_back();
                if (next == start) {
                    cycle = true;
                } else if (remaining[next] && !seen[next]) {
                    seen[next] = true;
                    pending.insert(pending.end(), calls_[next].begin(), calls_[next].end());
                }
            }
            if (cycle) {
                refused_[start] = "it calls itself through the functions it calls, which is recursion the resource "
                                  "program does not model (SPEC.md MEM-058)";
            }
        }
    }

    // A function calling one that is not covered is not covered, and says
    // which (MEM-058).
    void propagate() {
        for (bool changed = true; changed;) {
            changed = false;
            for (std::size_t index = 0; index < functions_.size(); ++index) {
                if (refused_[index]) {
                    continue;
                }
                for (const std::size_t callee : calls_[index]) {
                    if (const auto& reason = refused_[callee]) {
                        refused_[index] =
                            "it calls '" + functions_[callee].name + "', which is not covered: " + *reason;
                        rules_[index] = rules_[callee];
                        changed = true;
                        break;
                    }
                }
            }
        }
    }

    // One document of every function not refused, checked as `decide` does.
    // False where a function was refused on the way: the one the producer, a
    // proof or the checker names, or else the one bisection isolates, so that
    // a rejection uncovers that function and its callers, and the rest is
    // checked again. True once the document is checked, or refused whole by a
    // bound on its size.
    bool certify() {
        std::vector<std::size_t> members;
        for (std::size_t index = 0; index < functions_.size(); ++index) {
            if (!refused_[index]) {
                members.push_back(index);
            }
        }
        if (members.empty()) {
            return true;
        }
        if (members.size() > resource::kMaxFunctions) {
            for (const std::size_t member : members) {
                refused_[member] = "the unit has more functions than a resource certificate may hold";
            }
            return true;
        }
        bool bound = false;
        const DocumentDecision whole = decide(members, bound);
        if (whole.checked) {
            return true;
        }
        const std::vector<std::size_t> order = callees_first(members, calls_);
        if (bound || order.size() != members.size()) {
            for (const std::size_t member : members) {
                refused_[member] = whole.reason;
                rules_[member] = whole.rule;
            }
            return true;
        }
        const DocumentFault fault = function_at_fault(order, whole, [this](std::span<const std::size_t> prefix) {
            bool exceeded = false;
            return decide(prefix, exceeded);
        });
        refused_[fault.function] = fault.reason;
        rules_[fault.function] = fault.rule;
        return false;
    }

    // The decision on one document of `members`: produced, proven, written,
    // read back and checked by the independent checker, as `Checked` with no
    // assumption. A function the producer or a proof refuses is at fault, and
    // so is one the checker's refusal names. `bound` is set where the document
    // is refused whole: it exceeds a bound on its size, or does not survive
    // being written and read back.
    DocumentDecision decide(std::span<const std::size_t> members, bool& bound) {
        const kernel::Context context;
        resource::Certificate certificate;
        certificate.binding = {std::string(resource::kResourceCalculusVersion),
                               std::string(kernel::kKernelVersion),
                               std::string(kernel::kFormalCoreVersion),
                               configuration_,
                               {}};
        for (const std::size_t member : members) {
            resource::FunctionCertificate function;
            function.program = program(member);
            function.program.contract.implementation =
                implementation_of(digest_, configuration_, function.program.contract.symbol);
            for (resource::Callee& callee : function.program.callees) {
                callee.implementation = implementation_of(digest_, configuration_, callee.symbol);
            }
            certificate.functions.push_back(std::move(function));
        }
        auto evidence = no_evidence();
        evidence.definitions = context.definitions();
        // The facts where routes meet are put to the kernel (MEM-061).
        const obligations::Entailment entails = kernel_entailment(context);
        for (std::size_t position = 0; position < members.size(); ++position) {
            const std::size_t member = members[position];
            const auto first = static_cast<std::uint32_t>(evidence.obligations.size());
            std::optional<resource::Lapse> lapse;
            const auto produced = obligations::produce_certificate(certificate, context, position, plans_[member],
                                                                   first, &lapse, entails);
            if (!produced) {
                return {false, member,
                        "resource certificate production refused: " + produced.error() +
                            lapsed(*functions_[member].program, lapse),
                        named_rule(produced.error(), {})};
            }
            // A proposition the certificate owes and the kernel does not
            // accept is not established (MEM-020), unless a bound refused it.
            const bool exceeds = produced->obligations.size() > kMaxStandaloneObligations ||
                                 evidence.obligations.size() + produced->obligations.size() > kMaxUnitObligations;
            if (auto proven = prove_owed(context, *produced, program(member).contract.symbol,
                                         functions_[member].location, evidence, *functions_[member].program);
                !proven) {
                proven.error() += unkept_fact(*functions_[member].program, certificate.functions[position].program,
                                              *produced, entails); // MEM-061
                std::string rule = exceeds ? std::string() : named_rule(proven.error(), "MEM-020");
                return {false, member, std::move(proven.error()), std::move(rule)};
            }
        }
        const auto refuse_all = [&](std::string reason) {
            bound = true;
            return DocumentDecision{false, std::nullopt, std::move(reason), {}};
        };
        const std::string evidence_text = artifact::write_evidence(evidence);
        if (evidence_text.size() > artifact::kMaxEvidenceBytes) {
            return refuse_all("the resource proof evidence exceeds its serialization bound");
        }
        certificate.binding.evidence = artifact::evidence_digest(evidence_text);
        const std::string certificate_text = artifact::write_certificate(certificate);
        if (certificate_text.size() > artifact::kMaxCertificateBytes) {
            return refuse_all("the resource certificate exceeds its serialization bound");
        }
        // Replay the canonical bytes, rather than treating the producer's node
        // states or its logical proof search results as a memory-safety verdict.
        const auto decoded = artifact::read_certificate(certificate_text);
        if (!decoded) {
            return refuse_all("resource certificate decoding refused: " + decoded.error());
        }
        bool preserved = decoded->functions.size() == certificate.functions.size() && decoded->imports.empty() &&
                         decoded->binding == certificate.binding &&
                         artifact::write_certificate(*decoded) == certificate_text;
        for (std::size_t position = 0; preserved && position < certificate.functions.size(); ++position) {
            preserved = decoded->functions[position].program == certificate.functions[position].program;
        }
        if (!preserved) {
            return refuse_all("the decoded resource certificate does not preserve this runtime program and evidence");
        }
        const auto verdict = artifact::check_certificate(*decoded, evidence_text);
        // The check as the reference checker reads it, where a record is
        // asked for (TRUST.md TCB-RES-005); nothing otherwise.
        if (!capture_resource_check(*decoded, evidence, verdict)) {
            return refuse_all("the resource check could not be recorded for the reference checker");
        }
        if (verdict.assurance != resource::Assurance::Checked || !verdict.assumptions.empty()) {
            const std::string where = verdict.lapse && verdict.lapse->function < members.size()
                                          ? lapsed(*functions_[members[verdict.lapse->function]].program, verdict.lapse)
                                          : std::string();
            // The checker names the function it refused by its position, or
            // by its symbol at the head of its refusal.
            std::optional<std::size_t> fault;
            if (verdict.lapse && verdict.lapse->function < members.size()) {
                fault = members[verdict.lapse->function];
            }
            for (std::size_t position = 0; !fault && position < members.size(); ++position) {
                if (verdict.refusal.starts_with("function " + program(members[position]).contract.symbol + ": ")) {
                    fault = members[position];
                }
            }
            return {false, fault,
                    "independent resource checking refused unconditional coverage: " + verdict.refusal + where,
                    named_rule(verdict.refusal, {})};
        }
        return {true, std::nullopt, {}, {}};
    }

    [[nodiscard]] std::vector<RuntimeJudgment> results() const {
        std::vector<RuntimeJudgment> outcome;
        outcome.reserve(refused_.size());
        for (std::size_t index = 0; index < refused_.size(); ++index) {
            const auto& reason = refused_[index];
            outcome.push_back(reason ? RuntimeJudgment{std::unexpected(*reason), rules_[index]}
                                     : RuntimeJudgment{Result(), {}});
        }
        return outcome;
    }

    std::span<const RuntimeFunction> functions_;
    std::string digest_;
    std::string configuration_;
    const DerivedResourceContracts* contracts_;
    std::vector<std::optional<std::string>> refused_;
    // The rule of the resource calculus each refusal names, where the
    // producer, the kernel or the checker refused the function or a function
    // it calls; empty for any other refusal.
    std::vector<std::string> rules_;
    std::vector<Plan> plans_;
    std::vector<std::vector<std::size_t>> calls_;
};

} // namespace

std::vector<std::expected<void, std::string>> certify_runtime_unit(std::span<const RuntimeFunction> functions,
                                                                   std::string_view runtime_digest,
                                                                   std::string_view configuration,
                                                                   const DerivedResourceContracts& contracts) {
    std::vector<std::expected<void, std::string>> results;
    for (RuntimeJudgment& judged : judge_runtime_unit(functions, runtime_digest, configuration, contracts)) {
        results.push_back(std::move(judged.result));
    }
    return results;
}

std::vector<RuntimeJudgment> judge_runtime_unit(std::span<const RuntimeFunction> functions,
                                                std::string_view runtime_digest, std::string_view configuration,
                                                const DerivedResourceContracts& contracts) {
    Unit unit(functions, runtime_digest, configuration, contracts);
    return unit.run();
}

} // namespace cppl::driver::detail
