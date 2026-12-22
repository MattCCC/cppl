#include "certificate_names.hpp"
#include "cppl/artifact/certificate.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "evidence_names.hpp"
#include "evidence_writer.hpp"

#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::artifact {

namespace {

using detail::Overloaded;

// Writes the certificate's own forms; kernel formers and tokens are the
// evidence writer's.
class CertificateWriter {
  public:
    detail::Writer out;

    void certificate(const resource::Certificate& certificate) {
        out.open(kCertificateMagic);
        out.number(kCertificateVersion);
        out.line();
        out.open("binding");
        out.string(certificate.binding.calculus);
        out.string(certificate.binding.kernel);
        out.string(certificate.binding.core);
        out.string(certificate.binding.configuration);
        out.string(certificate.binding.evidence);
        out.close();
        out.line();
        out.open("imports");
        for (const resource::Summary& imported : certificate.imports) {
            out.line();
            summary(imported);
        }
        out.close();
        out.line();
        out.open("functions");
        for (const resource::FunctionCertificate& function : certificate.functions) {
            out.line();
            this->function(function);
        }
        out.close();
        out.close();
        out.line();
    }

  private:
    void numbers(std::string_view tag, const auto& values) {
        out.open(tag);
        for (const auto& value : values) {
            out.number(value.value);
        }
        out.close();
    }

    void types(std::string_view tag, const std::vector<kernel::Type>& types) {
        out.open(tag);
        for (const kernel::Type& type : types) {
            out.type(type);
        }
        out.close();
    }

    void terms(std::string_view tag, const std::vector<kernel::Term>& terms) {
        out.open(tag);
        for (const kernel::Term& term : terms) {
            out.term(term);
        }
        out.close();
    }

    void propositions(std::string_view tag, const std::vector<kernel::Proposition>& propositions) {
        out.open(tag);
        for (const kernel::Proposition& proposition : propositions) {
            out.proposition(proposition);
        }
        out.close();
    }

    void flag(bool value) {
        out.symbol(value ? "yes" : "no");
    }

    void place(const resource::Footprint& footprint) {
        out.open("place");
        out.number(footprint.region.value);
        out.number(footprint.generation.value);
        out.term(footprint.lo);
        out.term(footprint.hi);
        out.close();
    }

    void chunk(const resource::Chunk& chunk) {
        out.open("chunk");
        place(chunk.footprint);
        out.number(static_cast<kernel::Wide>(chunk.permission.numerator));
        out.number(chunk.permission.exponent);
        out.symbol(detail::name_of(detail::kObjectStateNames, chunk.state));
        out.number(chunk.version.value);
        out.close();
    }

    void token(const resource::ReleaseToken& token) {
        out.open("token");
        out.number(token.region.value);
        out.symbol(detail::name_of(detail::kReleaseFormNames, token.form));
        out.string(token.deallocator);
        // An authority a stored leaf owned (MEM-071); absent otherwise, so
        // every other certificate's text is unchanged.
        if (token.owned) {
            out.symbol("owned");
        }
        out.close();
    }

    void ownership(const resource::Ownership& owns) {
        out.open("owns");
        out.number(owns.leaves);
        out.number(owns.stride);
        out.symbol(detail::name_of(detail::kObjectStateNames, owns.state));
        out.symbol(detail::name_of(detail::kReleaseFormNames, owns.form));
        out.string(owns.deallocator);
        out.close();
    }

    // A stored leaf (MEM-070): its holder, and the pointer it is open with or
    // what it owns closed.
    void stored(const resource::Stored& stored) {
        out.open("stored-leaf");
        chunk(stored.holder);
        if (stored.opened.has_value()) {
            out.open("open");
            out.number(stored.opened->value);
        } else {
            out.open("closed");
            out.symbol(detail::name_of(detail::kNullnessNames, stored.nullness));
            if (stored.owns.has_value()) {
                ownership(*stored.owns);
            }
        }
        out.close();
        out.close();
    }

    void provenance(const resource::Provenance& fact) {
        out.open("provenance");
        out.number(fact.pointer.value);
        out.number(fact.region.value);
        out.number(fact.generation.value);
        out.term(fact.offset);
        out.term(fact.object_lo);
        out.term(fact.object_hi);
        out.number(fact.stride);
        out.close();
    }

    void extent(const resource::RegionExtent& fact) {
        out.open("extent");
        out.number(fact.region.value);
        out.term(fact.leaves);
        out.symbol(detail::name_of(detail::kStorageNames, fact.storage));
        out.close();
    }

    template <typename Item, typename Write>
    void list(std::string_view tag, const std::vector<Item>& items, Write write) {
        out.open(tag);
        for (const Item& item : items) {
            write(item);
        }
        out.close();
    }

    void linear(const std::vector<resource::Chunk>& chunks, const std::vector<resource::ReleaseToken>& tokens,
                const std::vector<resource::RegionExtent>& extents) {
        list("chunks", chunks, [this](const resource::Chunk& item) { chunk(item); });
        list("tokens", tokens, [this](const resource::ReleaseToken& item) { token(item); });
        list("extents", extents, [this](const resource::RegionExtent& item) { extent(item); });
    }

    void state(const resource::ResourceState& state) {
        out.open("state");
        linear(state.chunks, state.releases, state.extents);
        list("guarded", state.guarded, [this](const resource::Guarded& guarded) {
            out.open("under");
            out.number(guarded.pointer.value);
            provenance(guarded.provenance);
            linear(guarded.chunks, guarded.releases, guarded.extents);
            out.close();
        });
        list("provenances", state.provenance, [this](const resource::Provenance& fact) { provenance(fact); });
        numbers("null", state.null);
        if (!state.stored.empty()) {
            list("stored", state.stored, [this](const resource::Stored& item) { stored(item); });
        }
        out.close();
    }

    void outcome(const resource::Outcome& outcome) {
        out.open("outcome");
        state(outcome.state);
        propositions("facts", outcome.facts);
        out.close();
    }

    void summary(const resource::Summary& summary) {
        out.open("summary");
        out.string(summary.symbol);
        out.string(summary.implementation);
        out.symbol(detail::name_of(detail::kSummaryOriginNames, summary.origin));
        types("logical", summary.logical_parameters);
        types("ghosts", summary.ghost_parameters);
        out.number(summary.pointer_parameters);
        out.number(summary.regions);
        types("results", summary.logical_results);
        out.number(summary.pointer_results);
        out.number(summary.fresh_regions);
        state(summary.pre);
        propositions("requires", summary.preconditions);
        list("live", summary.live, [this](const resource::Footprint& footprint) { place(footprint); });
        outcome(summary.normal);
        if (summary.exceptional.has_value()) {
            outcome(*summary.exceptional);
        } else {
            out.open("none");
            out.close();
        }
        out.close();
    }

    void operation(const resource::Operation& operation) {
        out.open(detail::kOperationTags[operation.index()]);
        std::visit(Overloaded{
                       [&](const resource::Assign& assign) {
                           out.number(assign.target.value);
                           out.term(assign.value);
                           out.number(assign.saved.value);
                       },
                       [&](const resource::Branch& branch) { out.proposition(branch.condition); },
                       [&](const resource::TestNull& test) { out.number(test.pointer.value); },
                       [&](const resource::Acquire& acquire) {
                           out.number(acquire.result.value);
                           out.number(acquire.region.value);
                           out.symbol(detail::name_of(detail::kStorageNames, acquire.storage));
                           out.symbol(detail::name_of(detail::kReleaseFormNames, acquire.form));
                           out.string(acquire.deallocator);
                           out.term(acquire.leaves);
                           out.number(acquire.stride);
                           flag(acquire.may_return_null);
                       },
                       [&](const resource::Begin& begin) {
                           out.number(begin.result.value);
                           out.number(begin.storage.value);
                           out.number(begin.leaves);
                           out.number(begin.stride);
                           out.symbol(detail::name_of(detail::kObjectStateNames, begin.established));
                           out.number(begin.version.value);
                       },
                       [&](const resource::Read& read) {
                           out.number(read.target.value);
                           out.number(read.saved.value);
                           out.number(read.pointer.value);
                           out.number(read.leaves);
                           out.number(read.version.value);
                       },
                       [&](const resource::ReadPointer& read) {
                           out.number(read.target.value);
                           out.number(read.pointer.value);
                           out.number(read.version.value);
                       },
                       [&](const resource::Write& write) {
                           out.number(write.pointer.value);
                           out.number(write.leaves);
                           out.number(write.version.value);
                       },
                       [&](const resource::End& end) {
                           out.number(end.pointer.value);
                           out.number(end.leaves);
                           out.number(end.version.value);
                       },
                       [&](const resource::Release& release) {
                           out.number(release.pointer.value);
                           out.symbol(detail::name_of(detail::kReleaseFormNames, release.form));
                           out.string(release.deallocator);
                       },
                       [&](const resource::Launder& launder) {
                           out.number(launder.result.value);
                           out.number(launder.pointer.value);
                           out.number(launder.leaves);
                           out.number(launder.stride);
                       },
                       [&](const resource::Offset& offset) {
                           out.number(offset.result.value);
                           out.number(offset.pointer.value);
                           out.term(offset.index);
                       },
                       [&](const resource::Member& member) {
                           out.number(member.result.value);
                           out.number(member.pointer.value);
                           out.number(member.leaf_offset);
                           out.number(member.leaves);
                           out.number(member.stride);
                       },
                       [&](const resource::Copy& copy) {
                           out.number(copy.result.value);
                           out.number(copy.source.value);
                       },
                       [&](const resource::Null& null) { out.number(null.result.value); },
                       [&](const resource::Call& call) {
                           out.number(call.callee);
                           terms("logical", call.logical);
                           numbers("pointers", call.pointers);
                           numbers("results", call.logical_results);
                           numbers("saved", call.saved);
                           numbers("pointer-results", call.pointer_results);
                       },
                       [&](const resource::Assume& assume) {
                           state(assume.granted);
                           out.string(assume.boundary);
                       },
                       [&](const resource::Return& exit) {
                           terms("logical", exit.logical_results);
                           numbers("pointers", exit.pointer_results);
                       },
                       [](const resource::Unwind&) {},
                       [](const resource::Terminate&) {},
                       [&](const resource::Require& require) { out.proposition(require.proposition); },
                       [&](const resource::Store& store) {
                           out.number(store.pointer.value);
                           out.number(store.leaf);
                           out.number(store.source.value);
                           out.number(store.version.value);
                       },
                       [&](const resource::ReadStored& read) {
                           out.number(read.target.value);
                           out.number(read.pointer.value);
                           out.number(read.leaf);
                           out.number(read.region.value);
                           out.number(read.version.value);
                       },
                   },
                   operation);
        out.close();
    }

    void node(const resource::Node& node) {
        out.open("node");
        operation(node.operation);
        for (const resource::Edge& edge : node.edges) {
            out.open("edge");
            out.symbol(detail::name_of(detail::kEdgeKindNames, edge.kind));
            out.number(edge.target);
            out.close();
        }
        out.close();
    }

    void discharges(const std::vector<resource::Discharge>& discharges) {
        out.open("discharges");
        for (const resource::Discharge& discharge : discharges) {
            std::visit(Overloaded{
                           [&](const resource::FromContext& from) {
                               out.open("from-context");
                               out.number(from.index);
                           },
                           [&](const resource::FromEvidence& from) {
                               out.open("from-evidence");
                               out.number(from.obligation);
                           },
                       },
                       discharge);
            out.close();
        }
        out.close();
    }

    void node_proof(const resource::NodeProof& proof) {
        out.open("node-proof");
        propositions("context", proof.input.context);
        state(proof.input.resources);
        discharges(proof.discharges);
        if (proof.chunk.has_value()) {
            out.open("taking");
            out.number(*proof.chunk);
        } else {
            out.open("none");
        }
        out.close();
        if (const std::optional<resource::Instantiation>& at = proof.instantiation; at.has_value()) {
            out.open("instantiation");
            numbers("regions", at->regions);
            numbers("generations", at->generations);
            numbers("fresh", at->fresh);
            numbers("versions", at->versions);
            terms("logical", at->logical);
        } else {
            out.open("none");
        }
        out.close();
        out.close();
    }

    void step(const resource::GhostStep& step) {
        out.open(detail::kStepTags[step.index()]);
        std::visit(Overloaded{
                       [&](const resource::SplitRange& split) {
                           out.number(split.chunk);
                           out.term(split.at);
                       },
                       [&](const resource::JoinRange& join) {
                           out.number(join.first);
                           out.number(join.second);
                           out.number(join.version.value);
                       },
                       [&](const resource::SplitPermission& split) { out.number(split.chunk); },
                       [&](const resource::JoinPermission& join) {
                           out.number(join.first);
                           out.number(join.second);
                       },
                       [&](const resource::Forget& forget) { out.number(forget.chunk); },
                       [&](const resource::DropChunk& drop) { out.number(drop.chunk); },
                       [&](const resource::DropRelease& drop) { out.number(drop.token); },
                       [&](const resource::DropGuarded& drop) { out.number(drop.guarded); },
                       [&](const resource::Revise& revise) {
                           out.number(revise.chunk);
                           out.number(revise.version.value);
                       },
                       [&](const resource::Close& close) {
                           out.number(close.stored);
                           out.open("over-chunk");
                           if (close.chunk.has_value()) {
                               out.number(*close.chunk);
                           }
                           out.close();
                           out.open("over-token");
                           if (close.token.has_value()) {
                               out.number(*close.token);
                           }
                           out.close();
                           ownership(close.owns);
                       },
                       [&](const resource::Weaken& weaken) { out.number(weaken.stored); },
                       [&](const resource::Unhold& unhold) { out.number(unhold.stored); },
                   },
                   step);
        out.close();
    }

    void edge_proof(const resource::EdgeProof& proof) {
        out.open("edge-proof");
        out.number(proof.node);
        out.number(proof.edge);
        out.symbol(proof.infeasible ? "infeasible" : "feasible");
        out.open("steps");
        for (const resource::GhostStep& ghost : proof.steps) {
            step(ghost);
        }
        out.close();
        discharges(proof.discharges);
        out.close();
    }

    void function(const resource::FunctionCertificate& function) {
        const resource::Function& program = function.program;
        out.open("function");
        summary(program.contract);
        types("logical", program.logical);
        out.number(program.pointers);
        out.number(program.regions);
        out.number(program.versions);
        list("callees", program.callees, [this](const resource::Callee& callee) {
            out.open("callee");
            out.string(callee.symbol);
            out.string(callee.implementation);
            out.close();
        });
        // Written only where a version's contents are named (MEM-062), so a
        // certificate that names none is spelled as before.
        if (!program.contents.empty()) {
            list("contents", program.contents, [this](const resource::Contents& named) {
                out.open("named");
                out.number(named.version.value);
                out.number(named.value.value);
                out.close();
            });
        }
        out.line();
        out.open("nodes");
        for (const resource::Node& item : program.nodes) {
            out.line();
            node(item);
        }
        out.close();
        out.line();
        out.open("proofs");
        for (const resource::NodeProof& proof : function.nodes) {
            out.line();
            node_proof(proof);
        }
        out.close();
        out.line();
        out.open("edges");
        for (const resource::EdgeProof& proof : function.edges) {
            out.line();
            edge_proof(proof);
        }
        out.close();
        out.close();
    }
};

} // namespace

std::string write_certificate(const resource::Certificate& certificate) {
    CertificateWriter writer;
    writer.certificate(certificate);
    return std::move(writer.out.text);
}

} // namespace cppl::artifact
