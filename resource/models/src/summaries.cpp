#include "cppl/resource/models/summaries.hpp"

#include "build.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/resource/models/catalog.hpp"
#include "cppl/resource/models/configuration.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::resource::models {

namespace {

using O = Operation;

// How the key's fields are spelled in an implementation identity. A token is
// never renamed: an identity written by one build is read by another.
constexpr auto kOperations = std::to_array<std::pair<Operation, std::string_view>>({
    {O::DefaultConstruct, "default-construct"},
    {O::CountConstruct, "count-construct"},
    {O::ListConstruct, "list-construct"},
    {O::CopyConstruct, "copy-construct"},
    {O::MoveConstruct, "move-construct"},
    {O::CopyAssign, "copy-assign"},
    {O::MoveAssign, "move-assign"},
    {O::NullAssign, "null-assign"},
    {O::Destroy, "destroy"},
    {O::MakeUnique, "make-unique"},
    {O::FromContainer, "from-container"},
    {O::FromPointer, "from-pointer"},
    {O::Size, "size"},
    {O::Empty, "empty"},
    {O::Data, "data"},
    {O::Begin, "begin"},
    {O::End, "end"},
    {O::Subscript, "subscript"},
    {O::At, "at"},
    {O::Front, "front"},
    {O::Back, "back"},
    {O::Get, "get"},
    {O::Dereference, "dereference"},
    {O::Arrow, "arrow"},
    {O::Test, "test"},
    {O::First, "first"},
    {O::Last, "last"},
    {O::Subspan, "subspan"},
    {O::PushBack, "push-back"},
    {O::PopBack, "pop-back"},
    {O::Clear, "clear"},
    {O::Reserve, "reserve"},
    {O::Resize, "resize"},
    {O::Insert, "insert"},
    {O::Erase, "erase"},
    {O::Swap, "swap"},
    {O::Append, "append"},
    {O::Fill, "fill"},
    {O::Reset, "reset"},
    {O::ResetTo, "reset-to"},
    {O::Release, "release"},
    {O::Increment, "increment"},
    {O::Decrement, "decrement"},
    {O::Advance, "advance"},
    {O::Distance, "distance"},
    {O::Compare, "compare"},
});

constexpr auto kFamilies = std::to_array<std::pair<Family, std::string_view>>({
    {Family::UniquePtr, "unique_ptr"},
    {Family::Vector, "vector"},
    {Family::String, "string"},
    {Family::Span, "span"},
    {Family::Array, "array"},
    {Family::Iterator, "iterator"},
});

constexpr auto kHoldings = std::to_array<std::pair<Holding, std::string_view>>({
    {Holding::Known, "known"},
    {Holding::Unknown, "unknown"},
    {Holding::Empty, "empty"},
    {Holding::Engaged, "engaged"},
    {Holding::Maybe, "maybe"},
});

constexpr auto kComparisons = std::to_array<std::pair<Comparison, std::string_view>>({
    {Comparison::Equal, "eq"},
    {Comparison::NotEqual, "ne"},
    {Comparison::Less, "lt"},
    {Comparison::LessEqual, "le"},
    {Comparison::Greater, "gt"},
    {Comparison::GreaterEqual, "ge"},
});

template <typename Value, std::size_t Size>
std::string_view token(const std::array<std::pair<Value, std::string_view>, Size>& table, Value value) {
    const auto* found = std::ranges::find(table, value, &std::pair<Value, std::string_view>::first);
    return found == table.end() ? std::string_view{} : found->second;
}

template <typename Value, std::size_t Size>
std::optional<Value> value_of(const std::array<std::pair<Value, std::string_view>, Size>& table,
                              std::string_view text) {
    const auto* found = std::ranges::find(table, text, &std::pair<Value, std::string_view>::second);
    return found == table.end() ? std::nullopt : std::optional<Value>(found->first);
}

std::optional<std::uint32_t> number(std::string_view text) {
    constexpr std::size_t kMaxDigits = 9;
    if (text.empty() || text.size() > kMaxDigits || (text.size() > 1 && text.front() == '0')) {
        return std::nullopt;
    }
    std::uint32_t value = 0;
    for (const char digit : text) {
        if (digit < '0' || digit > '9') {
            return std::nullopt;
        }
        value = (value * 10U) + static_cast<std::uint32_t>(digit - '0');
    }
    return value;
}

std::optional<bool> flag(std::string_view text) {
    if (text == "1") {
        return true;
    }
    if (text == "0") {
        return false;
    }
    return std::nullopt;
}

std::string bit(bool value) {
    return value ? "1" : "0";
}

// `c++20/libstdc++-16`: the configuration as an identity and a binding spell it.
std::string spelled(const Configuration& configuration) {
    return describe(configuration.standard) + "/" + describe(configuration.family) + "-" +
           std::to_string(configuration.release);
}

std::optional<Configuration> configuration_spelled(std::string_view text) {
    const std::size_t slash = text.find('/');
    const std::size_t dash = text.rfind('-');
    if (slash == std::string_view::npos || dash == std::string_view::npos || dash < slash) {
        return std::nullopt;
    }
    Configuration configuration;
    const std::string_view standard = text.substr(0, slash);
    const std::string_view family = text.substr(slash + 1, dash - slash - 1);
    const std::optional<std::uint32_t> release = number(text.substr(dash + 1));
    bool known = false;
    for (const Standard candidate : {Standard::Cxx17, Standard::Cxx20, Standard::Cxx23, Standard::Cxx26}) {
        if (standard == describe(candidate)) {
            configuration.standard = candidate;
            known = true;
        }
    }
    if (family == describe(LibraryFamily::Libstdcxx)) {
        configuration.family = LibraryFamily::Libstdcxx;
    } else if (family == describe(LibraryFamily::Libcxx)) {
        configuration.family = LibraryFamily::Libcxx;
    } else {
        known = false;
    }
    if (!known || !release.has_value()) {
        return std::nullopt;
    }
    const bool gnu = configuration.family == LibraryFamily::Libstdcxx;
    if (*release < (gnu ? kOldestLibstdcxx : kOldestLibcxx) || *release > (gnu ? kNewestLibstdcxx : kNewestLibcxx)) {
        return std::nullopt;
    }
    configuration.release = *release;
    return configuration;
}

// The fields after the statement's identity, in order; the symbol is last.
std::string fields(const SpecializationKey& key) {
    const Specialization& specialization = key.specialization;
    std::string text;
    const auto field = [&text](std::string_view name, std::string_view value) {
        text += ';';
        text += name;
        text += '=';
        text += value;
    };
    field("family", token(kFamilies, specialization.family));
    field("operation", token(kOperations, key.operation));
    field("scalar", bit(specialization.scalar_element));
    field("bool", bit(specialization.boolean_vector));
    field("default", bit(specialization.default_policy));
    field("array-object", bit(specialization.array_object));
    field("dynamic", bit(specialization.dynamic_extent));
    field("char", bit(specialization.character_string));
    field("leaves", std::to_string(key.object_leaves));
    field("operand-leaves", std::to_string(key.operand_leaves));
    field("extent", std::to_string(key.extent));
    field("source", key.source.has_value() ? token(kFamilies, *key.source) : std::string_view("none"));
    field("object", token(kHoldings, key.object));
    field("operand", token(kHoldings, key.operand));
    field("comparison", token(kComparisons, key.comparison));
    field("arguments", std::to_string(key.arguments));
    field("throws", bit(key.may_throw));
    field("symbol", key.symbol);
    return text;
}

// Reads `name=value;` from the front of `rest`; the symbol takes the rest.
std::optional<std::string_view> next_field(std::string_view& rest, std::string_view name) {
    if (!rest.starts_with(';') || rest.substr(1, name.size()) != name || rest.substr(1 + name.size(), 1) != "=") {
        return std::nullopt;
    }
    rest.remove_prefix(name.size() + 2);
    if (name == "symbol") {
        const std::string_view value = rest;
        rest = {};
        return value;
    }
    const std::size_t end = rest.find(';');
    const std::string_view value = rest.substr(0, end);
    rest = end == std::string_view::npos ? std::string_view{} : rest.substr(end);
    return value;
}

// The namespaces a modeled operation is declared in (STDOBL-045): `std`, its
// inline namespaces included, and for libstdc++'s iterators `__gnu_cxx`.
bool declared_in_library(const SpecializationKey& key) {
    if (key.symbol.starts_with("c:@N@std@")) {
        return true;
    }
    return key.specialization.family == Family::Iterator && key.configuration.family == LibraryFamily::Libstdcxx &&
           key.symbol.starts_with("c:@N@__gnu_cxx@");
}

// Whether every variable the summary mentions is one it declares.
bool mentions_only(const kernel::Term& term, std::uint32_t variables) {
    return kernel::shift(term, 1, variables) == term;
}

bool mentions_only(const kernel::Proposition& proposition, std::uint32_t variables) {
    return kernel::shift(proposition, 1, variables) == proposition;
}

// What a part of a summary may mention: variables below `variables`, pointer
// variables below `pointers`, regions below `regions`.
struct Scope {
    std::uint32_t variables = 0;
    std::uint32_t pointers = 0;
    std::uint32_t regions = 0;
};

bool within(const Footprint& place, const Scope& scope) {
    return place.region.value < scope.regions && mentions_only(place.lo, scope.variables) &&
           mentions_only(place.hi, scope.variables);
}

bool within(const Provenance& fact, const Scope& scope) {
    return fact.pointer.value < scope.pointers && fact.region.value < scope.regions &&
           mentions_only(fact.offset, scope.variables) && mentions_only(fact.object_lo, scope.variables) &&
           mentions_only(fact.object_hi, scope.variables);
}

bool within(const std::vector<Chunk>& chunks, const std::vector<ReleaseToken>& releases,
            const std::vector<RegionExtent>& extents, const Scope& scope) {
    return std::ranges::all_of(chunks, [&](const Chunk& chunk) { return within(chunk.footprint, scope); }) &&
           std::ranges::all_of(releases,
                               [&](const ReleaseToken& token) { return token.region.value < scope.regions; }) &&
           std::ranges::all_of(extents, [&](const RegionExtent& extent) {
               return extent.region.value < scope.regions && mentions_only(extent.leaves, scope.variables);
           });
}

bool within(const ResourceState& state, const Scope& scope) {
    return within(state.chunks, state.releases, state.extents, scope) &&
           std::ranges::all_of(state.provenance, [&](const Provenance& fact) { return within(fact, scope); }) &&
           std::ranges::all_of(state.null, [&](const PointerVar& pointer) { return pointer.value < scope.pointers; }) &&
           std::ranges::all_of(state.guarded, [&](const Guarded& guard) {
               return guard.provenance.pointer == guard.pointer && within(guard.provenance, scope) &&
                      within(guard.chunks, guard.releases, guard.extents, scope);
           });
}

bool within(const std::vector<kernel::Proposition>& facts, const Scope& scope) {
    return std::ranges::all_of(facts,
                               [&](const kernel::Proposition& fact) { return mentions_only(fact, scope.variables); });
}

bool all_within(const Summary& made) {
    const auto parameters = static_cast<std::uint32_t>(made.logical_parameters.size() + made.ghost_parameters.size());
    const Scope before{parameters, made.pointer_parameters, made.regions};
    const Scope normal{static_cast<std::uint32_t>(parameters + made.logical_results.size()),
                       made.pointer_parameters + made.pointer_results, made.regions + made.fresh_regions};
    const Scope exceptional{parameters, made.pointer_parameters, made.regions + made.fresh_regions};
    return within(made.pre, before) && within(made.preconditions, before) &&
           std::ranges::all_of(made.live, [&](const Footprint& place) { return within(place, before); }) &&
           within(made.normal.state, normal) && within(made.normal.facts, normal) &&
           (!made.exceptional.has_value() ||
            (within(made.exceptional->state, exceptional) && within(made.exceptional->facts, exceptional)));
}

} // namespace

std::expected<Summary, std::string> summary(const SpecializationKey& key) {
    const std::expected<Statement, std::string> statement =
        find_statement(key.configuration, key.specialization, key.operation);
    if (!statement.has_value()) {
        return std::unexpected(statement.error());
    }
    if (key.object_leaves == 0) {
        return std::unexpected(detail::subject(key) +
                               " is given an object of no leaves, which no modeled type is (SPEC.md STDOBL-057)");
    }
    if (!declared_in_library(key)) {
        return std::unexpected(detail::subject(key) + " is resolved to '" + key.symbol +
                               "', which is not declared in namespace std (SPEC.md STDOBL-045)");
    }
    detail::Built built = std::unexpected(std::string());
    switch (key.specialization.family) {
        case Family::UniquePtr:
            built = detail::owning_summary(key, *statement);
            break;
        case Family::Vector:
        case Family::String:
            built = detail::container_summary(key, *statement);
            break;
        case Family::Span:
        case Family::Array:
            built = detail::view_summary(key, *statement);
            break;
        case Family::Iterator:
            built = detail::iterator_summary(key, *statement);
            break;
    }
    if (!built.has_value()) {
        return built;
    }
    if (!well_formed(*built)) {
        return std::unexpected(detail::subject(key) + ": the summary mentions a variable it does not declare");
    }
    const std::expected<std::string, std::string> identity = implementation_of(key);
    if (!identity.has_value()) {
        return std::unexpected(identity.error());
    }
    built->symbol = key.symbol;
    built->implementation = *identity;
    built->origin = SummaryOrigin::Asserted;
    return built;
}

std::expected<std::string, std::string> implementation_of(const SpecializationKey& key) {
    const std::expected<Statement, std::string> statement =
        find_statement(key.configuration, key.specialization, key.operation);
    if (!statement.has_value()) {
        return std::unexpected(statement.error());
    }
    return implementation_identity(*statement, key.configuration) + fields(key);
}

std::optional<SpecializationKey> parse_key(std::string_view implementation) {
    const std::string_view prefix = "cppl-model:";
    const std::size_t end = implementation.find(';');
    if (!implementation.starts_with(prefix) || end == std::string_view::npos) {
        return std::nullopt;
    }
    const std::string_view head = implementation.substr(0, end);
    const std::size_t at = head.rfind('@');
    const std::string version = std::string(kCatalogVersion) + "/";
    if (at == std::string_view::npos || !head.substr(at + 1).starts_with(version)) {
        return std::nullopt;
    }
    const std::optional<Configuration> configuration = configuration_spelled(head.substr(at + 1 + version.size()));
    if (!configuration.has_value()) {
        return std::nullopt;
    }

    SpecializationKey key;
    key.configuration = *configuration;
    std::string_view rest = implementation.substr(end);
    constexpr auto kNames = std::to_array<std::string_view>(
        {"family", "operation", "scalar", "bool", "default", "array-object", "dynamic", "char", "leaves",
         "operand-leaves", "extent", "source", "object", "operand", "comparison", "arguments", "throws", "symbol"});
    std::array<std::string_view, kNames.size()> text{};
    for (std::size_t index = 0; index < kNames.size(); ++index) {
        const std::optional<std::string_view> value = next_field(rest, kNames.at(index));
        if (!value.has_value()) {
            return std::nullopt;
        }
        text.at(index) = *value;
    }
    // Each field read, and whether every one was well formed.
    bool parsed = true;
    const auto must = [&parsed]<typename Value>(std::optional<Value> value) {
        parsed = parsed && value.has_value();
        return value.value_or(Value{});
    };
    key.specialization.family = must(value_of(kFamilies, text[0]));
    key.operation = must(value_of(kOperations, text[1]));
    key.specialization.scalar_element = must(flag(text[2]));
    key.specialization.boolean_vector = must(flag(text[3]));
    key.specialization.default_policy = must(flag(text[4]));
    key.specialization.array_object = must(flag(text[5]));
    key.specialization.dynamic_extent = must(flag(text[6]));
    key.specialization.character_string = must(flag(text[7]));
    key.object_leaves = must(number(text[8]));
    key.operand_leaves = must(number(text[9]));
    key.extent = must(number(text[10]));
    if (text[11] != "none") {
        key.source = must(value_of(kFamilies, text[11]));
    }
    key.object = must(value_of(kHoldings, text[12]));
    key.operand = must(value_of(kHoldings, text[13]));
    key.comparison = must(value_of(kComparisons, text[14]));
    key.arguments = must(number(text[15]));
    key.may_throw = must(flag(text[16]));
    key.symbol = std::string(text[17]);
    if (!parsed || key.symbol.empty()) {
        return std::nullopt;
    }
    // Exactly what this catalog writes for the key, and nothing else.
    const std::expected<std::string, std::string> written = implementation_of(key);
    if (!written.has_value() || *written != implementation) {
        return std::nullopt;
    }
    return key;
}

std::string configuration_component(const Configuration& configuration) {
    return "library-models=" + spelled(configuration);
}

std::optional<Configuration> configuration_of(std::string_view binding_configuration) {
    const std::string_view name = "library-models=";
    std::optional<Configuration> found;
    std::size_t count = 0;
    while (!binding_configuration.empty()) {
        const std::size_t end = binding_configuration.find(';');
        const std::string_view component = binding_configuration.substr(0, end);
        if (component.starts_with(name)) {
            found = configuration_spelled(component.substr(name.size()));
            ++count;
        }
        binding_configuration =
            end == std::string_view::npos ? std::string_view{} : binding_configuration.substr(end + 1);
    }
    return count == 1 ? found : std::nullopt;
}

std::vector<Summary> library_summaries(std::string_view binding_configuration,
                                       std::span<const SpecializationKey> keys) {
    std::vector<Summary> catalog;
    const std::optional<Configuration> configuration = configuration_of(binding_configuration);
    if (!configuration.has_value()) {
        return catalog;
    }
    for (const SpecializationKey& key : keys) {
        if (key.configuration != *configuration) {
            continue;
        }
        std::expected<Summary, std::string> made = summary(key);
        if (made.has_value()) {
            catalog.push_back(std::move(*made));
        }
    }
    return catalog;
}

bool well_formed(const Summary& summary) {
    return all_within(summary);
}

std::string describe(Holding holding) {
    return std::string(token(kHoldings, holding));
}

} // namespace cppl::resource::models
