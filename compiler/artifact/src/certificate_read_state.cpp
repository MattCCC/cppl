#include "certificate_names.hpp"
#include "certificate_reader.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {

std::optional<resource::Footprint> CertificateReader::place() {
    if (!open("place")) {
        return std::nullopt;
    }
    const std::optional<std::uint32_t> region = count();
    const std::optional<std::uint32_t> generation = region ? count() : std::nullopt;
    std::optional<kernel::Term> lo = generation ? term() : std::nullopt;
    std::optional<kernel::Term> hi = lo ? term() : std::nullopt;
    if (!hi) {
        return std::nullopt;
    }
    return ended(resource::Footprint{resource::RegionVar{*region}, resource::Generation{*generation}, std::move(*lo),
                                     std::move(*hi)});
}

std::optional<resource::Chunk> CertificateReader::chunk() {
    if (!open("chunk")) {
        return std::nullopt;
    }
    std::optional<resource::Footprint> footprint = place();
    const std::optional<std::uint64_t> numerator = footprint ? bounded<std::uint64_t>() : std::nullopt;
    const std::optional<std::uint8_t> exponent = numerator ? bounded<std::uint8_t>() : std::nullopt;
    const std::optional<resource::ObjectState> state =
        exponent ? enumerator<resource::ObjectState>(kObjectStateNames, "an object state") : std::nullopt;
    const std::optional<std::uint32_t> version = state ? count() : std::nullopt;
    if (!version) {
        return std::nullopt;
    }
    return ended(resource::Chunk{std::move(*footprint), resource::Fraction{*numerator, *exponent}, *state,
                                 resource::Version{*version}});
}

std::optional<resource::ReleaseToken> CertificateReader::token() {
    if (!open("token")) {
        return std::nullopt;
    }
    const std::optional<std::uint32_t> region = count();
    const std::optional<resource::ReleaseForm> form =
        region ? enumerator<resource::ReleaseForm>(kReleaseFormNames, "a release form") : std::nullopt;
    std::optional<std::string> deallocator = form ? text() : std::nullopt;
    if (!deallocator) {
        return std::nullopt;
    }
    // An authority a stored leaf owned is marked so (MEM-071).
    bool owned = false;
    if (!at_close()) {
        const std::optional<std::string_view> mark = symbol();
        if (!mark || *mark != "owned") {
            fail("'owned' or the end of a token was expected");
            return std::nullopt;
        }
        owned = true;
    }
    return ended(resource::ReleaseToken{resource::RegionVar{*region}, *form, std::move(*deallocator), owned});
}

std::optional<resource::Ownership> CertificateReader::ownership() {
    if (!open("owns")) {
        return std::nullopt;
    }
    const std::optional<std::uint32_t> leaves = count();
    const std::optional<std::uint32_t> stride = leaves ? count() : std::nullopt;
    const std::optional<resource::ObjectState> state =
        stride ? enumerator<resource::ObjectState>(kObjectStateNames, "an object state") : std::nullopt;
    const std::optional<resource::ReleaseForm> form =
        state ? enumerator<resource::ReleaseForm>(kReleaseFormNames, "a release form") : std::nullopt;
    std::optional<std::string> deallocator = form ? text() : std::nullopt;
    if (!deallocator) {
        return std::nullopt;
    }
    return ended(resource::Ownership{*leaves, *stride, *state, *form, std::move(*deallocator)});
}

std::optional<resource::Stored> CertificateReader::stored() {
    if (!open("stored-leaf")) {
        return std::nullopt;
    }
    resource::Stored read;
    std::optional<resource::Chunk> holder = chunk();
    const std::optional<std::string_view> how = holder ? open_any() : std::nullopt;
    if (!how) {
        return std::nullopt;
    }
    read.holder = std::move(*holder);
    if (*how == "open") {
        const std::optional<std::uint32_t> pointer = count();
        if (!pointer || !close()) {
            return std::nullopt;
        }
        read.opened = resource::PointerVar{*pointer};
    } else if (*how == "closed") {
        const std::optional<resource::Nullness> nullness =
            enumerator<resource::Nullness>(kNullnessNames, "a nullness");
        if (!nullness) {
            return std::nullopt;
        }
        read.nullness = *nullness;
        if (!at_close()) {
            read.owns = ownership();
            if (!read.owns) {
                return std::nullopt;
            }
        }
        if (!close()) {
            return std::nullopt;
        }
    } else {
        fail("'open' or 'closed' was expected");
        return std::nullopt;
    }
    return ended(std::move(read));
}

std::optional<resource::Provenance> CertificateReader::provenance() {
    if (!open("provenance")) {
        return std::nullopt;
    }
    const std::optional<std::uint32_t> pointer = count();
    const std::optional<std::uint32_t> region = pointer ? count() : std::nullopt;
    const std::optional<std::uint32_t> generation = region ? count() : std::nullopt;
    std::optional<kernel::Term> offset = generation ? term() : std::nullopt;
    std::optional<kernel::Term> object_lo = offset ? term() : std::nullopt;
    std::optional<kernel::Term> object_hi = object_lo ? term() : std::nullopt;
    const std::optional<std::uint32_t> stride = object_hi ? count() : std::nullopt;
    if (!stride) {
        return std::nullopt;
    }
    return ended(resource::Provenance{resource::PointerVar{*pointer}, resource::RegionVar{*region},
                                      resource::Generation{*generation}, std::move(*offset), std::move(*object_lo),
                                      std::move(*object_hi), *stride});
}

std::optional<resource::RegionExtent> CertificateReader::extent() {
    if (!open("extent")) {
        return std::nullopt;
    }
    const std::optional<std::uint32_t> region = count();
    std::optional<kernel::Term> leaves = region ? term() : std::nullopt;
    const std::optional<resource::StorageKind> storage =
        leaves ? enumerator<resource::StorageKind>(kStorageNames, "a storage kind") : std::nullopt;
    if (!storage) {
        return std::nullopt;
    }
    return ended(resource::RegionExtent{resource::RegionVar{*region}, std::move(*leaves), *storage});
}

bool CertificateReader::linear(std::vector<resource::Chunk>& chunks, std::vector<resource::ReleaseToken>& tokens,
                               std::vector<resource::RegionExtent>& extents) {
    return open("chunks") && rest(chunks, [this] { return chunk(); }) && open("tokens") &&
           rest(tokens, [this] { return token(); }) && open("extents") && rest(extents, [this] { return extent(); });
}

std::optional<resource::Guarded> CertificateReader::guarded() {
    if (!open("under")) {
        return std::nullopt;
    }
    resource::Guarded read;
    const std::optional<std::uint32_t> pointer = count();
    std::optional<resource::Provenance> fact = pointer ? provenance() : std::nullopt;
    if (!fact || !linear(read.chunks, read.releases, read.extents)) {
        return std::nullopt;
    }
    read.pointer = resource::PointerVar{*pointer};
    read.provenance = std::move(*fact);
    return ended(std::move(read));
}

std::optional<resource::ResourceState> CertificateReader::state() {
    resource::ResourceState read;
    if (!open("state") || !linear(read.chunks, read.releases, read.extents) || !open("guarded") ||
        !rest(read.guarded, [this] { return guarded(); }) || !open("provenances") ||
        !rest(read.provenance, [this] { return provenance(); }) || !variables("null", read.null)) {
        return std::nullopt;
    }
    // Stored leaves, where the state holds any (MEM-070).
    if (!at_close() && (!open("stored") || !rest(read.stored, [this] { return stored(); }))) {
        return std::nullopt;
    }
    return ended(std::move(read));
}

std::optional<resource::Outcome> CertificateReader::outcome_rest() {
    resource::Outcome read;
    std::optional<resource::ResourceState> resources = state();
    if (!resources || !propositions("facts", read.facts)) {
        return std::nullopt;
    }
    read.state = std::move(*resources);
    return ended(std::move(read));
}

std::optional<resource::Summary> CertificateReader::summary() {
    if (!open("summary")) {
        return std::nullopt;
    }
    resource::Summary read;
    std::optional<std::string> symbol = text();
    std::optional<std::string> implementation = symbol ? text() : std::nullopt;
    const std::optional<resource::SummaryOrigin> origin =
        implementation ? enumerator<resource::SummaryOrigin>(kSummaryOriginNames, "a summary's origin") : std::nullopt;
    if (!origin || !types("logical", read.logical_parameters) || !types("ghosts", read.ghost_parameters)) {
        return std::nullopt;
    }
    const std::optional<std::uint32_t> pointers = count();
    const std::optional<std::uint32_t> regions = pointers ? count() : std::nullopt;
    if (!regions || !types("results", read.logical_results)) {
        return std::nullopt;
    }
    const std::optional<std::uint32_t> pointer_results = count();
    const std::optional<std::uint32_t> fresh = pointer_results ? count() : std::nullopt;
    std::optional<resource::ResourceState> pre = fresh ? state() : std::nullopt;
    if (!pre || !propositions("requires", read.preconditions) || !open("live") ||
        !rest(read.live, [this] { return place(); }) || !open("outcome")) {
        return std::nullopt;
    }
    std::optional<resource::Outcome> normal = outcome_rest();
    const std::optional<std::string_view> exceptional = normal ? open_any() : std::nullopt;
    if (!exceptional) {
        return std::nullopt;
    }
    if (*exceptional == "outcome") {
        read.exceptional = outcome_rest();
        if (!read.exceptional) {
            return std::nullopt;
        }
    } else if (*exceptional != "none" || !close()) {
        fail("'outcome' or 'none' was expected");
        return std::nullopt;
    }
    read.symbol = std::move(*symbol);
    read.implementation = std::move(*implementation);
    read.origin = *origin;
    read.pointer_parameters = *pointers;
    read.regions = *regions;
    read.pointer_results = *pointer_results;
    read.fresh_regions = *fresh;
    read.pre = std::move(*pre);
    read.normal = std::move(*normal);
    return ended(std::move(read));
}

} // namespace cppl::artifact::detail
