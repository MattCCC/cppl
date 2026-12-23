#include "resource_capture.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "refinement_snapshot.hpp"

#include <array>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <ios>
#include <optional>
#include <ostream>
#include <sstream>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::driver::detail {
namespace {

// The record's version, which formal/rocq/ResourceReference.v d_snapshot
// requires. A change of a former below changes it.
constexpr std::uint32_t kRecordVersion = 1;
constexpr std::size_t kMaxRecordBytes = std::size_t{128} << 20U;

// The model reads an enumeration by its position (ResourceReference.v
// d_ostate and the others): a reordering here must fail compilation.
using refinement_snapshot::wire_codes_match;
static_assert(wire_codes_match(std::array{resource::ObjectState::Absent, resource::ObjectState::Indeterminate,
                                          resource::ObjectState::Initialized}));
static_assert(wire_codes_match(std::array{resource::StorageKind::Automatic, resource::StorageKind::Temporary,
                                          resource::StorageKind::Static, resource::StorageKind::ThreadLocal,
                                          resource::StorageKind::Dynamic, resource::StorageKind::Caller}));
static_assert(wire_codes_match(std::array{resource::ReleaseForm::ScopeEnd, resource::ReleaseForm::DeleteScalar,
                                          resource::ReleaseForm::DeleteArray, resource::ReleaseForm::OperatorDelete,
                                          resource::ReleaseForm::Free, resource::ReleaseForm::Custom,
                                          resource::ReleaseForm::Unspecified}));
static_assert(wire_codes_match(std::array{resource::Nullness::NotNull, resource::Nullness::Null,
                                          resource::Nullness::MaybeNull}));
static_assert(wire_codes_match(std::array{resource::EdgeKind::Normal, resource::EdgeKind::Exceptional,
                                          resource::EdgeKind::True, resource::EdgeKind::False,
                                          resource::EdgeKind::NotNull, resource::EdgeKind::Null}));
static_assert(wire_codes_match(std::array{resource::SummaryOrigin::Checked, resource::SummaryOrigin::Imported,
                                          resource::SummaryOrigin::Asserted}));
static_assert(wire_codes_match(std::array{resource::Assurance::Checked, resource::Assurance::Conditional,
                                          resource::Assurance::Rejected}));
static_assert(wire_codes_match(std::array{
    resource::Assumption::Kind::ImportedSummary, resource::Assumption::Kind::AssertedSummary,
    resource::Assumption::Kind::TrustedBoundary, resource::Assumption::Kind::RelativeEvidence}));
static_assert(std::variant_size_v<resource::Operation> == 23);
static_assert(std::variant_size_v<resource::GhostStep> == 12);
static_assert(std::variant_size_v<resource::Discharge> == 2);

// Writes the formers of the resource calculus; a kernel object, a number, a
// truth value and a string are written by the refinement snapshot's writer,
// which also bounds the record.
class Record {
  public:
    explicit Record(std::ostream& out) : out_(out), kernel_(out) {}

    template <class... Fields> void record(std::string_view tag, const Fields&... fields) {
        out_ << "(R " << tag;
        (field(fields), ...);
        out_ << ')';
    }

    void put(bool value) {
        kernel_.write(value);
    }
    template <std::unsigned_integral T>
        requires(!std::same_as<T, bool>)
    void put(T value) {
        kernel_.write(static_cast<std::uint64_t>(value));
    }
    template <class T>
        requires std::is_enum_v<T>
    void put(T value) {
        kernel_.write(static_cast<std::uint64_t>(value));
    }
    void put(const std::string& value) {
        kernel_.write(std::string_view(value));
    }
    void put(const kernel::Type& x) {
        kernel_.write(x);
    }
    void put(const kernel::Term& x) {
        kernel_.write(x);
    }
    void put(const kernel::Proposition& x) {
        kernel_.write(x);
    }
    void put(const kernel::Definition& x) {
        kernel_.write(x);
    }
    void put(resource::RegionVar x) {
        put(x.value);
    }
    void put(resource::PointerVar x) {
        put(x.value);
    }
    void put(resource::LogicalVar x) {
        put(x.value);
    }
    void put(resource::Generation x) {
        put(x.value);
    }
    void put(resource::Version x) {
        put(x.value);
    }
    template <class T> void put(const std::vector<T>& xs) {
        out_ << "(L";
        for (const T& x : xs) {
            field(x);
        }
        out_ << ')';
    }
    template <class T> void put(const std::optional<T>& x) {
        if (x) {
            out_ << "(S ";
            put(*x);
            out_ << ')';
        } else {
            out_ << "none";
        }
    }

    // state.hpp, as Resource.v states each.
    void put(const resource::Footprint& x) {
        record("RFootprint", x.region, x.generation, x.lo, x.hi);
    }
    void put(const resource::Chunk& x) {
        record("RChunk", x.footprint, x.permission.numerator, x.permission.exponent, x.state, x.version);
    }
    void put(const resource::ReleaseToken& x) {
        record("RRelease", x.region, x.form, x.deallocator, x.owned);
    }
    void put(const resource::Provenance& x) {
        record("RProvenance", x.pointer, x.region, x.generation, x.offset, x.object_lo, x.object_hi, x.stride);
    }
    void put(const resource::RegionExtent& x) {
        record("RExtent", x.region, x.leaves, x.storage);
    }
    void put(const resource::Guarded& x) {
        record("RGuarded", x.pointer, x.provenance, x.chunks, x.releases, x.extents);
    }
    void put(const resource::Ownership& x) {
        record("ROwnership", x.leaves, x.stride, x.state, x.form, x.deallocator);
    }
    void put(const resource::Stored& x) {
        record("RStored", x.holder, x.opened, x.nullness, x.owns);
    }
    void put(const resource::ResourceState& x) {
        record("RState", x.chunks, x.releases, x.guarded, x.provenance, x.extents, x.null, x.stored);
    }

    // program.hpp.
    void put(const resource::Outcome& x) {
        record("ROutcome", x.state, x.facts);
    }
    void put(const resource::Summary& x) {
        record("RSummary", x.symbol, x.implementation, x.origin, x.logical_parameters, x.ghost_parameters,
               x.pointer_parameters, x.regions, x.logical_results, x.pointer_results, x.fresh_regions, x.pre,
               x.preconditions, x.live, x.normal, x.exceptional);
    }
    void put(const resource::Assign& x) {
        record("OAssign", x.target, x.value, x.saved);
    }
    void put(const resource::Branch& x) {
        record("OBranch", x.condition);
    }
    void put(const resource::TestNull& x) {
        record("OTestNull", x.pointer);
    }
    void put(const resource::Acquire& x) {
        record("OAcquire", x.result, x.region, x.storage, x.form, x.deallocator, x.leaves, x.stride, x.may_return_null);
    }
    void put(const resource::Begin& x) {
        record("OBegin", x.result, x.storage, x.leaves, x.stride, x.established, x.version);
    }
    void put(const resource::Read& x) {
        record("ORead", x.target, x.saved, x.pointer, x.leaves, x.version);
    }
    void put(const resource::ReadPointer& x) {
        record("OReadPointer", x.target, x.pointer, x.version);
    }
    void put(const resource::Write& x) {
        record("OWrite", x.pointer, x.leaves, x.version);
    }
    void put(const resource::End& x) {
        record("OEnd", x.pointer, x.leaves, x.version);
    }
    void put(const resource::Release& x) {
        record("ORelease", x.pointer, x.form, x.deallocator);
    }
    void put(const resource::Launder& x) {
        record("OLaunder", x.result, x.pointer, x.leaves, x.stride);
    }
    void put(const resource::Offset& x) {
        record("OOffset", x.result, x.pointer, x.index);
    }
    void put(const resource::Member& x) {
        record("OMember", x.result, x.pointer, x.leaf_offset, x.leaves, x.stride);
    }
    void put(const resource::Copy& x) {
        record("OCopy", x.result, x.source);
    }
    void put(const resource::Null& x) {
        record("ONull", x.result);
    }
    void put(const resource::Call& x) {
        record("OCall", x.callee, x.logical, x.pointers, x.logical_results, x.saved, x.pointer_results);
    }
    void put(const resource::Assume& x) {
        record("OAssume", x.granted, x.boundary);
    }
    void put(const resource::Return& x) {
        record("OReturn", x.logical_results, x.pointer_results);
    }
    void put(const resource::Unwind& /*x*/) {
        record("OUnwind");
    }
    void put(const resource::Terminate& /*x*/) {
        record("OTerminate");
    }
    void put(const resource::Require& x) {
        record("ORequire", x.proposition);
    }
    void put(const resource::Store& x) {
        record("OStore", x.pointer, x.leaf, x.source, x.version);
    }
    void put(const resource::ReadStored& x) {
        record("OReadStored", x.target, x.pointer, x.leaf, x.region, x.version);
    }
    void put(const resource::Operation& x) {
        std::visit([&](const auto& node) { put(node); }, x);
    }
    void put(const resource::Edge& x) {
        record("REdge", x.kind, x.target);
    }
    void put(const resource::Node& x) {
        record("RNode", x.operation, x.edges);
    }
    void put(const resource::Callee& x) {
        record("RCallee", x.symbol, x.implementation);
    }
    void put(const resource::Contents& x) {
        record("RContents", x.version, x.value);
    }
    void put(const resource::Function& x) {
        record("RFunction", x.contract, x.logical, x.pointers, x.regions, x.versions, x.callees, x.nodes, x.contents);
    }

    // certificate.hpp.
    void put(const resource::NodeState& x) {
        record("RNodeState", x.context, x.resources);
    }
    void put(const resource::FromContext& x) {
        record("RFromContext", x.index);
    }
    void put(const resource::FromEvidence& x) {
        record("RFromEvidence", x.obligation);
    }
    void put(const resource::Discharge& x) {
        std::visit([&](const auto& node) { put(node); }, x);
    }
    void put(const resource::SplitRange& x) {
        record("GSplitRange", x.chunk, x.at);
    }
    void put(const resource::JoinRange& x) {
        record("GJoinRange", x.first, x.second, x.version);
    }
    void put(const resource::SplitPermission& x) {
        record("GSplitPerm", x.chunk);
    }
    void put(const resource::JoinPermission& x) {
        record("GJoinPerm", x.first, x.second);
    }
    void put(const resource::Forget& x) {
        record("GForget", x.chunk);
    }
    void put(const resource::DropChunk& x) {
        record("GDropChunk", x.chunk);
    }
    void put(const resource::DropRelease& x) {
        record("GDropRelease", x.token);
    }
    void put(const resource::DropGuarded& x) {
        record("GDropGuarded", x.guarded);
    }
    void put(const resource::Revise& x) {
        record("GRevise", x.chunk, x.version);
    }
    void put(const resource::Close& x) {
        record("GClose", x.stored, x.chunk, x.token, x.owns);
    }
    void put(const resource::Weaken& x) {
        record("GWeaken", x.stored);
    }
    void put(const resource::Unhold& x) {
        record("GUnhold", x.stored);
    }
    void put(const resource::GhostStep& x) {
        std::visit([&](const auto& node) { put(node); }, x);
    }
    void put(const resource::Instantiation& x) {
        record("RInstantiation", x.regions, x.generations, x.fresh, x.versions, x.logical);
    }
    void put(const resource::NodeProof& x) {
        record("RNodeProof", x.input, x.discharges, x.chunk, x.instantiation);
    }
    void put(const resource::EdgeProof& x) {
        record("REdgeProof", x.node, x.edge, x.infeasible, x.steps, x.discharges);
    }
    void put(const resource::FunctionCertificate& x) {
        record("RFunctionCertificate", x.program, x.nodes, x.edges);
    }
    void put(const resource::Binding& x) {
        record("RBinding", x.calculus, x.kernel, x.core, x.configuration, x.evidence);
    }
    void put(const resource::Certificate& x) {
        record("RCertificate", x.binding, x.imports, x.functions);
    }

    // The evidence an obligation carries. A proof of a typed Law reduction is
    // not a proof of the goal as written, so it is no entry of the oracle.
    void put(const artifact::EvidenceObligation& x) {
        out_ << "(R REvidence";
        field(x.premises.size());
        field(x.goal);
        out_ << ' ';
        if (x.proof && x.schema.empty()) {
            out_ << "(S ";
            kernel_.write(*x.proof);
            out_ << ')';
        } else {
            out_ << "none";
        }
        out_ << ')';
    }
    void put(const resource::Verdict& x) {
        std::vector<resource::Assumption::Kind> kinds;
        kinds.reserve(x.assumptions.size());
        for (const resource::Assumption& assumption : x.assumptions) {
            kinds.push_back(assumption.kind);
        }
        record("RVerdict", x.assurance, kinds);
    }

  private:
    template <class T> void field(const T& value) {
        out_ << ' ';
        put(value);
    }

    std::ostream& out_;
    refinement_snapshot::Writer kernel_;
};

} // namespace

std::optional<std::string> resource_check_record(const resource::Certificate& certificate,
                                                 const artifact::EvidenceDocument& evidence,
                                                 const resource::Verdict& verdict) {
    std::ostringstream out;
    Record writer(out);
    writer.record("ResourceCheck", kRecordVersion, evidence.kernel, evidence.core, evidence.definitions,
                  evidence.obligations, certificate, verdict);
    if (!out) {
        return std::nullopt;
    }
    std::string text = std::move(out).str();
    if (text.size() >= kMaxRecordBytes || text.find('\n') != std::string::npos) {
        return std::nullopt;
    }
    text.push_back('\n');
    return text;
}

bool capture_resource_check(const resource::Certificate& certificate, const artifact::EvidenceDocument& evidence,
                            const resource::Verdict& verdict) {
    // NOLINTNEXTLINE(concurrency-mt-unsafe): the compiler never modifies its environment.
    const char* path = std::getenv("CPPL_CAPTURE_RESOURCE");
    if (path == nullptr || std::string_view(path).empty()) {
        return true;
    }
    const std::optional<std::string> record = resource_check_record(certificate, evidence, verdict);
    if (!record) {
        return false;
    }
    std::ofstream file(path, std::ios::binary | std::ios::app);
    file << *record;
    file.flush();
    return static_cast<bool>(file);
}

} // namespace cppl::driver::detail
