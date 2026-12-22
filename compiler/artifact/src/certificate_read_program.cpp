#include "certificate_names.hpp"
#include "certificate_reader.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"

#include <algorithm>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {

std::optional<resource::Operation> CertificateReader::operation() {
    const std::optional<std::string_view> tag = open_any();
    if (!tag) {
        return std::nullopt;
    }
    std::optional<resource::Operation> read;
    if (*tag == "acquire" || *tag == "begin" || *tag == "read" || *tag == "read-pointer" || *tag == "write" ||
        *tag == "end" || *tag == "release" || *tag == "launder") {
        read = memory_operation(*tag);
    } else if (*tag == "test-null" || *tag == "offset" || *tag == "member" || *tag == "copy" || *tag == "null") {
        read = pointer_operation(*tag);
    } else if (*tag == "assign" || *tag == "branch" || *tag == "call" || *tag == "assume" || *tag == "return" ||
               *tag == "unwind" || *tag == "terminate" || *tag == "require") {
        read = control_operation(*tag);
    } else if (*tag == "store" || *tag == "read-stored") {
        read = stored_operation(*tag);
    } else {
        fail("an operation was expected, not '" + std::string(*tag) + "'");
        return std::nullopt;
    }
    if (!read || !close()) {
        return std::nullopt;
    }
    return read;
}

std::optional<resource::Operation> CertificateReader::memory_operation(std::string_view tag) {
    if (tag == "acquire") {
        resource::Acquire read;
        const std::optional<std::uint32_t> result = count();
        const std::optional<std::uint32_t> region = result ? count() : std::nullopt;
        const std::optional<resource::StorageKind> storage =
            region ? enumerator<resource::StorageKind>(kStorageNames, "a storage kind") : std::nullopt;
        const std::optional<resource::ReleaseForm> form =
            storage ? enumerator<resource::ReleaseForm>(kReleaseFormNames, "a release form") : std::nullopt;
        std::optional<std::string> deallocator = form ? text() : std::nullopt;
        std::optional<kernel::Term> leaves = deallocator ? term() : std::nullopt;
        const std::optional<std::uint32_t> stride = leaves ? count() : std::nullopt;
        const std::optional<bool> may_return_null = stride ? flag() : std::nullopt;
        if (!may_return_null) {
            return std::nullopt;
        }
        return resource::Operation(resource::Acquire{resource::PointerVar{*result}, resource::RegionVar{*region},
                                                     *storage, *form, std::move(*deallocator), std::move(*leaves),
                                                     *stride, *may_return_null});
    }
    if (tag == "begin") {
        const std::optional<std::uint32_t> result = count();
        const std::optional<std::uint32_t> storage = result ? count() : std::nullopt;
        const std::optional<std::uint32_t> leaves = storage ? count() : std::nullopt;
        const std::optional<std::uint32_t> stride = leaves ? count() : std::nullopt;
        const std::optional<resource::ObjectState> established =
            stride ? enumerator<resource::ObjectState>(kObjectStateNames, "an object state") : std::nullopt;
        const std::optional<std::uint32_t> version = established ? count() : std::nullopt;
        if (!version) {
            return std::nullopt;
        }
        return resource::Operation(resource::Begin{resource::PointerVar{*result}, resource::PointerVar{*storage},
                                                   *leaves, *stride, *established, resource::Version{*version}});
    }
    if (tag == "read") {
        const std::optional<std::uint32_t> target = count();
        const std::optional<std::uint32_t> saved = target ? count() : std::nullopt;
        const std::optional<std::uint32_t> pointer = saved ? count() : std::nullopt;
        const std::optional<std::uint32_t> leaves = pointer ? count() : std::nullopt;
        const std::optional<std::uint32_t> version = leaves ? count() : std::nullopt;
        if (!version) {
            return std::nullopt;
        }
        return resource::Operation(resource::Read{resource::LogicalVar{*target}, resource::LogicalVar{*saved},
                                                  resource::PointerVar{*pointer}, *leaves,
                                                  resource::Version{*version}});
    }
    if (tag == "read-pointer") {
        const std::optional<std::uint32_t> target = count();
        const std::optional<std::uint32_t> pointer = target ? count() : std::nullopt;
        const std::optional<std::uint32_t> version = pointer ? count() : std::nullopt;
        if (!version) {
            return std::nullopt;
        }
        return resource::Operation(resource::ReadPointer{resource::PointerVar{*target}, resource::PointerVar{*pointer},
                                                         resource::Version{*version}});
    }
    if (tag == "write" || tag == "end") {
        const std::optional<std::uint32_t> pointer = count();
        const std::optional<std::uint32_t> leaves = pointer ? count() : std::nullopt;
        const std::optional<std::uint32_t> version = leaves ? count() : std::nullopt;
        if (!version) {
            return std::nullopt;
        }
        if (tag == "write") {
            return resource::Operation(
                resource::Write{resource::PointerVar{*pointer}, *leaves, resource::Version{*version}});
        }
        return resource::Operation(resource::End{resource::PointerVar{*pointer}, *leaves, resource::Version{*version}});
    }
    if (tag == "release") {
        const std::optional<std::uint32_t> pointer = count();
        const std::optional<resource::ReleaseForm> form =
            pointer ? enumerator<resource::ReleaseForm>(kReleaseFormNames, "a release form") : std::nullopt;
        std::optional<std::string> deallocator = form ? text() : std::nullopt;
        if (!deallocator) {
            return std::nullopt;
        }
        return resource::Operation(resource::Release{resource::PointerVar{*pointer}, *form, std::move(*deallocator)});
    }
    const std::optional<std::uint32_t> result = count();
    const std::optional<std::uint32_t> pointer = result ? count() : std::nullopt;
    const std::optional<std::uint32_t> leaves = pointer ? count() : std::nullopt;
    const std::optional<std::uint32_t> stride = leaves ? count() : std::nullopt;
    if (!stride) {
        return std::nullopt;
    }
    return resource::Operation(
        resource::Launder{resource::PointerVar{*result}, resource::PointerVar{*pointer}, *leaves, *stride});
}

// The operations on stored pointers (MEM-070).
std::optional<resource::Operation> CertificateReader::stored_operation(std::string_view tag) {
    if (tag == "store") {
        const std::optional<std::uint32_t> pointer = count();
        const std::optional<std::uint32_t> leaf = pointer ? count() : std::nullopt;
        const std::optional<std::uint32_t> source = leaf ? count() : std::nullopt;
        const std::optional<std::uint32_t> version = source ? count() : std::nullopt;
        if (!version) {
            return std::nullopt;
        }
        return resource::Operation(resource::Store{resource::PointerVar{*pointer}, *leaf,
                                                   resource::PointerVar{*source}, resource::Version{*version}});
    }
    const std::optional<std::uint32_t> target = count();
    const std::optional<std::uint32_t> pointer = target ? count() : std::nullopt;
    const std::optional<std::uint32_t> leaf = pointer ? count() : std::nullopt;
    const std::optional<std::uint32_t> region = leaf ? count() : std::nullopt;
    const std::optional<std::uint32_t> version = region ? count() : std::nullopt;
    if (!version) {
        return std::nullopt;
    }
    return resource::Operation(resource::ReadStored{resource::PointerVar{*target}, resource::PointerVar{*pointer},
                                                    *leaf, resource::RegionVar{*region},
                                                    resource::Version{*version}});
}

std::optional<resource::Operation> CertificateReader::pointer_operation(std::string_view tag) {
    if (tag == "test-null" || tag == "null") {
        const std::optional<std::uint32_t> pointer = count();
        if (!pointer) {
            return std::nullopt;
        }
        if (tag == "null") {
            return resource::Operation(resource::Null{resource::PointerVar{*pointer}});
        }
        return resource::Operation(resource::TestNull{resource::PointerVar{*pointer}});
    }
    const std::optional<std::uint32_t> result = count();
    const std::optional<std::uint32_t> pointer = result ? count() : std::nullopt;
    if (!pointer) {
        return std::nullopt;
    }
    if (tag == "copy") {
        return resource::Operation(resource::Copy{resource::PointerVar{*result}, resource::PointerVar{*pointer}});
    }
    if (tag == "offset") {
        std::optional<kernel::Term> index = term();
        if (!index) {
            return std::nullopt;
        }
        return resource::Operation(
            resource::Offset{resource::PointerVar{*result}, resource::PointerVar{*pointer}, std::move(*index)});
    }
    const std::optional<std::uint32_t> leaf_offset = count();
    const std::optional<std::uint32_t> leaves = leaf_offset ? count() : std::nullopt;
    const std::optional<std::uint32_t> stride = leaves ? count() : std::nullopt;
    if (!stride) {
        return std::nullopt;
    }
    return resource::Operation(resource::Member{resource::PointerVar{*result}, resource::PointerVar{*pointer},
                                                *leaf_offset, *leaves, *stride});
}

std::optional<resource::Operation> CertificateReader::control_operation(std::string_view tag) {
    if (tag == "assign") {
        const std::optional<std::uint32_t> target = count();
        std::optional<kernel::Term> value = target ? term() : std::nullopt;
        const std::optional<std::uint32_t> saved = value ? count() : std::nullopt;
        if (!saved) {
            return std::nullopt;
        }
        return resource::Operation(
            resource::Assign{resource::LogicalVar{*target}, std::move(*value), resource::LogicalVar{*saved}});
    }
    if (tag == "branch" || tag == "require") {
        std::optional<kernel::Proposition> condition = proposition();
        if (!condition) {
            return std::nullopt;
        }
        if (tag == "require") {
            return resource::Operation(resource::Require{std::move(*condition)});
        }
        return resource::Operation(resource::Branch{std::move(*condition)});
    }
    if (tag == "call") {
        resource::Call read;
        const std::optional<std::uint32_t> callee = count();
        if (!callee || !terms("logical", read.logical) || !variables("pointers", read.pointers) ||
            !variables("results", read.logical_results) || !variables("saved", read.saved) ||
            !variables("pointer-results", read.pointer_results)) {
            return std::nullopt;
        }
        read.callee = *callee;
        return resource::Operation(std::move(read));
    }
    if (tag == "assume") {
        std::optional<resource::ResourceState> granted = state();
        std::optional<std::string> boundary = granted ? text() : std::nullopt;
        if (!boundary) {
            return std::nullopt;
        }
        return resource::Operation(resource::Assume{std::move(*granted), std::move(*boundary)});
    }
    if (tag == "return") {
        resource::Return read;
        if (!terms("logical", read.logical_results) || !variables("pointers", read.pointer_results)) {
            return std::nullopt;
        }
        return resource::Operation(std::move(read));
    }
    if (tag == "unwind") {
        return resource::Operation(resource::Unwind{});
    }
    return resource::Operation(resource::Terminate{});
}

std::optional<resource::Node> CertificateReader::node() {
    if (!open("node")) {
        return std::nullopt;
    }
    std::optional<resource::Operation> operation = this->operation();
    if (!operation) {
        return std::nullopt;
    }
    resource::Node read{std::move(*operation), {}};
    const bool edges = items(read.edges, [this]() -> std::optional<resource::Edge> {
        if (!open("edge")) {
            return std::nullopt;
        }
        const std::optional<resource::EdgeKind> kind = enumerator<resource::EdgeKind>(kEdgeKindNames, "an edge kind");
        const std::optional<std::uint32_t> target = kind ? count() : std::nullopt;
        if (!target) {
            return std::nullopt;
        }
        return ended(resource::Edge{*kind, *target});
    });
    if (!edges) {
        return std::nullopt;
    }
    return ended(std::move(read));
}

bool CertificateReader::discharges(std::vector<resource::Discharge>& read) {
    return open("discharges") && rest(read, [this]() -> std::optional<resource::Discharge> {
               const std::optional<std::string_view> tag = open_any();
               if (!tag) {
                   return std::nullopt;
               }
               if (*tag != "from-context" && *tag != "from-evidence") {
                   fail("'from-context' or 'from-evidence' was expected");
                   return std::nullopt;
               }
               const bool context = *tag == "from-context";
               const std::optional<std::uint32_t> index = count();
               if (!index) {
                   return std::nullopt;
               }
               if (context) {
                   return ended(resource::Discharge(resource::FromContext{*index}));
               }
               return ended(resource::Discharge(resource::FromEvidence{*index}));
           });
}

std::optional<resource::Instantiation> CertificateReader::instantiation_rest() {
    resource::Instantiation read;
    if (!variables("regions", read.regions) || !variables("generations", read.generations) ||
        !variables("fresh", read.fresh) || !variables("versions", read.versions) || !terms("logical", read.logical)) {
        return std::nullopt;
    }
    return ended(std::move(read));
}

std::optional<resource::NodeProof> CertificateReader::node_proof() {
    if (!open("node-proof")) {
        return std::nullopt;
    }
    resource::NodeProof read;
    if (!propositions("context", read.input.context)) {
        return std::nullopt;
    }
    std::optional<resource::ResourceState> resources = state();
    if (!resources || !discharges(read.discharges)) {
        return std::nullopt;
    }
    read.input.resources = std::move(*resources);
    const std::optional<std::string_view> taking = open_any();
    if (!taking) {
        return std::nullopt;
    }
    if (*taking == "taking") {
        read.chunk = count();
        if (!read.chunk) {
            return std::nullopt;
        }
    } else if (*taking != "none") {
        fail("'taking' or 'none' was expected");
        return std::nullopt;
    }
    const std::optional<std::string_view> instantiated = close() ? open_any() : std::nullopt;
    if (!instantiated) {
        return std::nullopt;
    }
    if (*instantiated == "instantiation") {
        read.instantiation = instantiation_rest();
        if (!read.instantiation) {
            return std::nullopt;
        }
    } else if (*instantiated != "none" || !close()) {
        fail("'instantiation' or 'none' was expected");
        return std::nullopt;
    }
    return ended(std::move(read));
}

std::optional<resource::GhostStep> CertificateReader::step() {
    const std::optional<std::string_view> tag = open_any();
    if (!tag) {
        return std::nullopt;
    }
    if (std::ranges::find(kStepTags, *tag) == kStepTags.end()) {
        fail("a ghost step was expected, not '" + std::string(*tag) + "'");
        return std::nullopt;
    }
    const std::optional<std::uint32_t> first = count();
    if (!first) {
        return std::nullopt;
    }
    std::optional<resource::GhostStep> read;
    if (*tag == "split-range") {
        std::optional<kernel::Term> at = term();
        if (at) {
            read = resource::SplitRange{*first, std::move(*at)};
        }
    } else if (*tag == "join-range") {
        const std::optional<std::uint32_t> second = count();
        const std::optional<std::uint32_t> version = second ? count() : std::nullopt;
        if (version) {
            read = resource::JoinRange{*first, *second, resource::Version{*version}};
        }
    } else if (*tag == "join-permission") {
        const std::optional<std::uint32_t> second = count();
        if (second) {
            read = resource::JoinPermission{*first, *second};
        }
    } else if (*tag == "revise") {
        const std::optional<std::uint32_t> version = count();
        if (version) {
            read = resource::Revise{*first, resource::Version{*version}};
        }
    } else if (*tag == "split-permission") {
        read = resource::SplitPermission{*first};
    } else if (*tag == "forget") {
        read = resource::Forget{*first};
    } else if (*tag == "drop-chunk") {
        read = resource::DropChunk{*first};
    } else if (*tag == "drop-token") {
        read = resource::DropRelease{*first};
    } else if (*tag == "drop-guarded") {
        read = resource::DropGuarded{*first};
    } else {
        read = stored_step(*tag, *first);
    }
    if (!read || !close()) {
        return std::nullopt;
    }
    return read;
}

// The steps on stored leaves (MEM-071): `(close s (over-chunk c?) (over-token
// t?) owns)`, `(weaken s)` and `(unhold s)`.
std::optional<resource::GhostStep> CertificateReader::stored_step(std::string_view tag, std::uint32_t stored) {
    if (tag == "weaken") {
        return resource::Weaken{stored};
    }
    if (tag == "unhold") {
        return resource::Unhold{stored};
    }
    struct Index {
        std::uint32_t value = 0;
    };
    std::vector<Index> chunk;
    std::vector<Index> token;
    if (!variables("over-chunk", chunk) || !variables("over-token", token)) {
        return std::nullopt;
    }
    if (chunk.size() > 1 || token.size() > 1) {
        fail("a stored leaf closes over at most one chunk and one authority");
        return std::nullopt;
    }
    std::optional<resource::Ownership> owns = ownership();
    if (!owns) {
        return std::nullopt;
    }
    resource::Close read{stored, std::nullopt, std::nullopt, std::move(*owns)};
    if (!chunk.empty()) {
        read.chunk = chunk.front().value;
    }
    if (!token.empty()) {
        read.token = token.front().value;
    }
    return read;
}

std::optional<resource::EdgeProof> CertificateReader::edge_proof() {
    if (!open("edge-proof")) {
        return std::nullopt;
    }
    resource::EdgeProof read;
    const std::optional<std::uint32_t> node = count();
    const std::optional<std::uint32_t> edge = node ? count() : std::nullopt;
    const std::optional<std::string_view> feasibility = edge ? symbol() : std::nullopt;
    if (!feasibility) {
        return std::nullopt;
    }
    if (*feasibility != "feasible" && *feasibility != "infeasible") {
        fail("'feasible' or 'infeasible' was expected");
        return std::nullopt;
    }
    read.node = *node;
    read.edge = *edge;
    read.infeasible = *feasibility == "infeasible";
    if (!open("steps") || !rest(read.steps, [this] { return step(); }) || !discharges(read.discharges)) {
        return std::nullopt;
    }
    return ended(std::move(read));
}

} // namespace cppl::artifact::detail
