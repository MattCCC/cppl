// The resource summaries of the standard-library models (SPEC.md STDOBL-056 to
// STDOBL-062; RFC 0031 MSP-022, MSP-053 b).
//
// Each statement of the table is made an asserted summary of the resource
// calculus for one call, in each standard it holds in: what the call takes,
// what it gives back, and what an exceptional exit leaves. These tests hold
// each summary to the statement it is made from -- above all, that an
// operation that may replace a container's storage takes every element and
// gives back storage in a fresh region, so nothing formed before reaches it --
// and hold the identity a producer asserts and the catalog the checker is
// given to each other, failing closed.

#include "cppl/kernel/term.hpp"
#include "cppl/resource/models/catalog.hpp"
#include "cppl/resource/models/configuration.hpp"
#include "cppl/resource/models/summaries.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/testing/test.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <span>
#include <string>
#include <vector>

namespace {

namespace models = cppl::resource::models;
namespace resource = cppl::resource;

using models::Family;
using models::Holding;
using models::Operation;
using models::Standard;

constexpr auto kStandards =
    std::to_array<Standard>({Standard::Cxx17, Standard::Cxx20, Standard::Cxx23, Standard::Cxx26});

models::Configuration gnu(Standard standard) {
    return models::Configuration{standard, models::LibraryFamily::Libstdcxx, 16};
}

// A key for a call on a scalar specialization of `family`, as a producer would
// read it from Clang.
models::SpecializationKey key(Standard standard, Family family, Operation operation) {
    models::SpecializationKey made;
    made.configuration = gnu(standard);
    made.specialization.family = family;
    made.specialization.scalar_element = true;
    made.operation = operation;
    made.object_leaves = family == Family::Span ? 2 : family == Family::Vector ? 3 : 1;
    made.symbol = "c:@N@std@S@model@F@operation#";
    if (family == Family::UniquePtr) {
        made.object = Holding::Engaged;
    }
    if (family == Family::Array) {
        made.object_leaves = 4;
        made.extent = 4;
    }
    return made;
}

bool refused(const std::expected<resource::Summary, std::string>& made, const std::string& words,
             const std::string& rule) {
    return !made.has_value() && made.error().find(words) != std::string::npos &&
           made.error().find(rule) != std::string::npos;
}

bool has_region(const std::vector<resource::Chunk>& chunks, std::uint32_t region) {
    return std::ranges::any_of(
        chunks, [region](const resource::Chunk& chunk) { return chunk.footprint.region.value == region; });
}

// The region of a vector's or string's elements in a summary's pre-state: the
// region its pin names.
std::optional<std::uint32_t> pinned_region(const resource::ResourceState& state) {
    if (state.guarded.empty()) {
        return std::nullopt;
    }
    return state.guarded.front().provenance.region.value;
}

} // namespace

// SPEC: STDOBL-056
CPPL_TEST(EveryStatementIsAnAssertedSummaryOrRefusedByName) {
    std::size_t made = 0;
    for (const Standard standard : kStandards) {
        for (const models::Statement& statement : models::statements()) {
            models::SpecializationKey asked = key(standard, statement.family, statement.operation);
            asked.may_throw = statement.on_exception != models::OnException::NotThrowing;
            if (statement.operation == Operation::MakeUnique || statement.operation == Operation::Subspan) {
                asked.arguments = 1;
            }
            if (statement.operation == Operation::ResetTo) {
                asked.operand = Holding::Engaged;
            }
            if (statement.operation == Operation::FromContainer) {
                asked.source = Family::Vector;
            }
            const bool unique = statement.family == Family::UniquePtr;
            const bool observes = statement.operation == Operation::Get || statement.operation == Operation::Test ||
                                  statement.operation == Operation::Release ||
                                  statement.operation == Operation::Dereference ||
                                  statement.operation == Operation::Arrow;
            if (unique && !observes) {
                asked.object = Holding::Known;
            }
            const bool operand = statement.operand != models::Effect::Keeps ||
                                 statement.operation == Operation::CopyConstruct ||
                                 statement.operation == Operation::CopyAssign ||
                                 statement.operation == Operation::Append || statement.operation == Operation::Swap;
            if (operand || statement.operation == Operation::FromContainer) {
                asked.operand_leaves = statement.operation == Operation::FromContainer ? 3 : asked.object_leaves;
            }
            const std::expected<resource::Summary, std::string> summary = models::summary(asked);
            if (!summary.has_value()) {
                // Only what STDOBL-059 refuses of a string, and a span before C++20.
                const bool string = statement.family == Family::String;
                const bool early = statement.family == Family::Span && standard == Standard::Cxx17;
                CPPL_CHECK(string || early);
                CPPL_CHECK(summary.error().find("STDOBL-0") != std::string::npos);
                continue;
            }
            ++made;
            CPPL_CHECK(summary->origin == resource::SummaryOrigin::Asserted);
            CPPL_CHECK_EQ(summary->symbol, asked.symbol);
            CPPL_CHECK(summary->implementation.starts_with("cppl-model:" + std::string(statement.name) + "@"));
            const std::optional<models::SpecializationKey> parsed = models::parse_key(summary->implementation);
            CPPL_CHECK(parsed.has_value());
            CPPL_CHECK((parsed.has_value() && *parsed == asked));
            // A summary states an exceptional exit exactly where the call may
            // throw, read from the declaration (STDOBL-049).
            CPPL_CHECK_EQ(summary->exceptional.has_value(), asked.may_throw);
        }
    }
    CPPL_CHECK(made > 200);
}

// SPEC: STDOBL-059
CPPL_TEST(AnOperationThatMayReplaceAVectorsStorageTakesEveryElement) {
    // RFC 6.5: an iterator, pointer or reference formed before push_back
    // reaches nothing after it.
    for (const Standard standard : kStandards) {
        for (const Operation operation : {Operation::PushBack, Operation::Clear, Operation::Reserve, Operation::Resize,
                                          Operation::Insert, Operation::Erase}) {
            models::SpecializationKey asked = key(standard, Family::Vector, operation);
            const auto made = models::summary(asked);
            CPPL_CHECK(made.has_value());
            if (!made.has_value()) {
                continue;
            }
            const std::optional<std::uint32_t> elements = pinned_region(made->pre);
            CPPL_CHECK(elements.has_value());
            if (!elements.has_value()) {
                continue;
            }
            CPPL_CHECK(has_region(made->pre.chunks, *elements));
            // Nothing of the old region comes back: every chunk and pin of the
            // outcome is the object's own or a fresh region's.
            CPPL_CHECK(!has_region(made->normal.state.chunks, *elements));
            CPPL_CHECK(std::ranges::none_of(made->normal.state.guarded, [&](const resource::Guarded& guard) {
                return guard.provenance.region.value == *elements;
            }));
            CPPL_CHECK_EQ(made->fresh_regions, 1U);
            CPPL_CHECK(has_region(made->normal.state.chunks, made->regions));
            CPPL_CHECK(made->pointer_results >= 1);
        }
    }
}

// SPEC: STDOBL-059
CPPL_TEST(PopBackEndsOnlyTheLastElementOfAVector) {
    for (const Standard standard : kStandards) {
        const auto made = models::summary(key(standard, Family::Vector, Operation::PopBack));
        CPPL_CHECK(made.has_value());
        const std::optional<std::uint32_t> elements = pinned_region(made->pre);
        CPPL_CHECK(elements.has_value());
        if (!elements.has_value()) {
            continue;
        }
        // The rest keep their region and generation, under a pin of one fewer.
        CPPL_CHECK(has_region(made->normal.state.chunks, *elements));
        CPPL_CHECK_EQ(made->fresh_regions, 0U);
        CPPL_CHECK_EQ(made->preconditions.size(), 1U);
        const auto string = models::summary(key(standard, Family::String, Operation::PopBack));
        CPPL_CHECK(string.has_value());
        CPPL_CHECK_EQ(string->fresh_regions, 1U);
    }
}

// SPEC: STDOBL-059
CPPL_TEST(AReadKeepsTheElementsAndOwesWhatTheStandardRequires) {
    for (const Standard standard : kStandards) {
        for (const Operation operation : {Operation::Size, Operation::Subscript, Operation::Begin, Operation::Front}) {
            const auto made = models::summary(key(standard, Family::Vector, operation));
            CPPL_CHECK(made.has_value());
            // Half the object, the pin taken and given back, no element chunk.
            CPPL_CHECK_EQ(made->pre.chunks.size(), 1U);
            CPPL_CHECK(made->pre.chunks.front().permission == (resource::Fraction{1, 1}));
            CPPL_CHECK(made->pre.guarded == made->normal.state.guarded);
            CPPL_CHECK_EQ(made->fresh_regions, 0U);
        }
        // An empty vector may hold no storage: begin, end and data owe 0 < n.
        for (const Operation operation :
             {Operation::Begin, Operation::End, Operation::Data, Operation::Front, Operation::Back}) {
            CPPL_CHECK_EQ(models::summary(key(standard, Family::Vector, operation))->preconditions.size(), 1U);
        }
        CPPL_CHECK_EQ(models::summary(key(standard, Family::Vector, Operation::Subscript))->preconditions.size(), 2U);
    }
}

// SPEC: STDOBL-059
CPPL_TEST(AStringsCharactersAreNeverAddressed) {
    for (const Standard standard : kStandards) {
        for (const Operation operation : {Operation::Data, Operation::Begin, Operation::End, Operation::Subscript,
                                          Operation::At, Operation::Front, Operation::Back}) {
            CPPL_CHECK(refused(models::summary(key(standard, Family::String, operation)),
                               "forms a pointer or reference to a character", "STDOBL-059"));
        }
        CPPL_CHECK(refused(models::summary(key(standard, Family::String, Operation::ListConstruct)),
                           "up to the first null character", "STDOBL-059"));
        CPPL_CHECK(models::summary(key(standard, Family::String, Operation::Size)).has_value());
    }
}

// SPEC: STDOBL-049, STDOBL-057
CPPL_TEST(AnExceptionalExitLeavesWhatTheStatementSays) {
    for (const Standard standard : kStandards) {
        // push_back has no effect where it throws: everything comes back.
        models::SpecializationKey push = key(standard, Family::Vector, Operation::PushBack);
        push.may_throw = true;
        const auto pushed = models::summary(push);
        CPPL_CHECK(pushed.has_value());
        CPPL_CHECK(pushed->exceptional.has_value());
        CPPL_CHECK(pushed->exceptional->state.chunks == pushed->pre.chunks);
        CPPL_CHECK(pushed->exceptional->state.guarded == pushed->pre.guarded);

        // A vector's copy assignment may leave it in a state no model states:
        // its own storage, and none of its elements.
        models::SpecializationKey assign = key(standard, Family::Vector, Operation::CopyAssign);
        assign.operand_leaves = 3;
        assign.may_throw = true;
        const auto assigned = models::summary(assign);
        CPPL_CHECK(assigned.has_value());
        CPPL_CHECK(assigned->exceptional.has_value());
        const std::optional<std::uint32_t> elements = pinned_region(assigned->pre);
        CPPL_CHECK(elements.has_value());
        CPPL_CHECK(!has_region(assigned->exceptional->state.chunks, *elements));

        // Such a vector may be destroyed and assigned, and nothing else.
        models::SpecializationKey unknown = key(standard, Family::Vector, Operation::Destroy);
        unknown.object = Holding::Unknown;
        CPPL_CHECK(models::summary(unknown).has_value());
        unknown.operation = Operation::Size;
        CPPL_CHECK(refused(models::summary(unknown), "is not stated for a container that is unknown", "STDOBL-059"));

        // at() owes nothing, and states i < n where it returns and n <= i where
        // it throws.
        models::SpecializationKey at = key(standard, Family::Vector, Operation::At);
        at.may_throw = true;
        const auto checked = models::summary(at);
        CPPL_CHECK(checked.has_value());
        CPPL_CHECK_EQ(checked->normal.facts.size(), 1U);
        CPPL_CHECK(checked->exceptional.has_value());
        CPPL_CHECK_EQ(checked->exceptional->facts.size(), 1U);

        // A unique_ptr operation stated to throw nothing whose declaration
        // lets an exception out has no state to leave.
        models::SpecializationKey reset = key(standard, Family::UniquePtr, Operation::Reset);
        reset.object = Holding::Known;
        reset.may_throw = true;
        CPPL_CHECK(refused(models::summary(reset), "lets an exception out", "STDOBL-049"));
    }
}

// SPEC: STDOBL-058
CPPL_TEST(AUniquePtrOwnsOneObjectMadeByNew) {
    for (const Standard standard : kStandards) {
        models::SpecializationKey make = key(standard, Family::UniquePtr, Operation::MakeUnique);
        make.object = Holding::Known;
        make.arguments = 1;
        make.may_throw = true;
        const auto made = models::summary(make);
        CPPL_CHECK(made.has_value());
        CPPL_CHECK_EQ(made->fresh_regions, 1U);
        const resource::ResourceState& owned = made->normal.state;
        CPPL_CHECK_EQ(owned.releases.size(), 1U);
        CPPL_CHECK(owned.releases.front().form == resource::ReleaseForm::DeleteScalar);
        CPPL_CHECK_EQ(owned.extents.size(), 1U);
        // Nothing is acquired where it throws.
        CPPL_CHECK(made->exceptional.has_value());
        CPPL_CHECK(made->exceptional->state.releases.empty());
        CPPL_CHECK(made->exceptional->state.chunks == made->pre.chunks);

        // Destroying takes the owned object guarded by its pointer, which a
        // caller meets holding it, holding the guard, or with a null pointer.
        for (const Operation operation :
             {Operation::Destroy, Operation::Reset, Operation::NullAssign, Operation::MoveAssign}) {
            models::SpecializationKey destroy = key(standard, Family::UniquePtr, operation);
            destroy.object = Holding::Known;
            destroy.operand_leaves = 1;
            const auto destroyed = models::summary(destroy);
            CPPL_CHECK(destroyed.has_value());
            CPPL_CHECK_EQ(destroyed->pre.guarded.size(), 1U);
            CPPL_CHECK(destroyed->pre.guarded.front().releases.front().form == resource::ReleaseForm::DeleteScalar);
            CPPL_CHECK(destroyed->normal.state.guarded.empty());
            CPPL_CHECK(destroyed->normal.state.releases.empty());
        }

        // * and -> require an engaged unique_ptr.
        for (const Holding holding : {Holding::Empty, Holding::Maybe}) {
            models::SpecializationKey star = key(standard, Family::UniquePtr, Operation::Dereference);
            star.object = holding;
            CPPL_CHECK(refused(models::summary(star), "requires a unique_ptr that is not null", "STDOBL-048"));
        }
        CPPL_CHECK(models::summary(key(standard, Family::UniquePtr, Operation::Dereference)).has_value());

        // release() passes the guard of a unique_ptr that may own one to the
        // pointer it returns.
        models::SpecializationKey release = key(standard, Family::UniquePtr, Operation::Release);
        release.object = Holding::Maybe;
        const auto released = models::summary(release);
        CPPL_CHECK(released.has_value());
        CPPL_CHECK_EQ(released->normal.state.guarded.size(), 1U);
        CPPL_CHECK_EQ(released->normal.state.guarded.front().pointer.value, released->pointer_parameters);
    }
}

// SPEC: STDOBL-060, STDOBL-062
CPPL_TEST(ASpanAndAnIteratorReachOnlyARangeHeldAlive) {
    for (const Standard standard : {Standard::Cxx20, Standard::Cxx23}) {
        const auto element = models::summary(key(standard, Family::Span, Operation::Subscript));
        CPPL_CHECK(element.has_value());
        CPPL_CHECK_EQ(element->live.size(), 1U);
        CPPL_CHECK_EQ(element->preconditions.size(), 2U);

        models::SpecializationKey from = key(standard, Family::Span, Operation::FromContainer);
        from.source = Family::String;
        from.operand_leaves = 4;
        CPPL_CHECK(refused(models::summary(from), "a span views a vector's or an array's elements", "STDOBL-060"));
    }
    CPPL_CHECK(refused(models::summary(key(Standard::Cxx17, Family::Span, Operation::Size)),
                       "std::span is declared from C++20", "STDOBL-045"));

    for (const Standard standard : kStandards) {
        for (const Operation operation :
             {Operation::Dereference, Operation::Increment, Operation::Decrement, Operation::Advance,
              Operation::Distance, Operation::Compare, Operation::CopyConstruct}) {
            const auto made = models::summary(key(standard, Family::Iterator, operation));
            CPPL_CHECK(made.has_value());
            // Every use of an iterator requires its range held alive, so one
            // into storage replaced since is refused wherever it is used.
            CPPL_CHECK_EQ(made->live.size(), 1U);
        }
        CPPL_CHECK_EQ(models::summary(key(standard, Family::Iterator, Operation::Dereference))->preconditions.size(),
                      1U);
        // Two iterators of one range: the same region and bounds.
        const auto distance = models::summary(key(standard, Family::Iterator, Operation::Distance));
        CPPL_CHECK_EQ(distance->pre.provenance.size(), 2U);
        CPPL_CHECK(distance->pre.provenance[0].region == distance->pre.provenance[1].region);
        CPPL_CHECK(distance->pre.provenance[0].object_hi == distance->pre.provenance[1].object_hi);
    }
}

// SPEC: STDOBL-061
CPPL_TEST(AnArraysElementsAreLeavesOfItsOwnObject) {
    for (const Standard standard : kStandards) {
        const auto made = models::summary(key(standard, Family::Array, Operation::Subscript));
        CPPL_CHECK(made.has_value());
        CPPL_CHECK_EQ(made->regions, 1U);
        CPPL_CHECK(made->normal.state.provenance.front().region.value == 0);
        models::SpecializationKey wrong = key(standard, Family::Array, Operation::Size);
        wrong.object_leaves = 3;
        CPPL_CHECK(refused(models::summary(wrong), "an array of N scalars is N leaves", "STDOBL-061"));
        wrong.object_leaves = 0;
        wrong.extent = 0;
        CPPL_CHECK(refused(models::summary(wrong), "of no leaves", "STDOBL-057"));
    }
}

// SPEC: STDOBL-056
CPPL_TEST(AModelAppliesOnlyToTheLibrarysOwnDeclarations) {
    models::SpecializationKey user = key(Standard::Cxx20, Family::Vector, Operation::Size);
    user.symbol = "c:@N@mine@S@vector@F@size#";
    CPPL_CHECK(refused(models::summary(user), "which is not declared in namespace std", "STDOBL-045"));
    user.symbol = "c:@N@__gnu_cxx@S@vector@F@size#";
    CPPL_CHECK(refused(models::summary(user), "which is not declared in namespace std", "STDOBL-045"));

    models::SpecializationKey iterator = key(Standard::Cxx20, Family::Iterator, Operation::Increment);
    iterator.symbol = "c:@N@__gnu_cxx@S@__normal_iterator>#*I#$@N@std@S@vector@F@operator++#";
    CPPL_CHECK(models::summary(iterator).has_value());
    iterator.configuration.family = models::LibraryFamily::Libcxx;
    iterator.configuration.release = 22;
    CPPL_CHECK(!models::summary(iterator).has_value());
}

// SPEC: STDOBL-056
CPPL_TEST(AnIdentityIsReadOnlyAsTheCatalogWritesIt) {
    models::SpecializationKey asked = key(Standard::Cxx20, Family::Vector, Operation::PushBack);
    const std::string written = *models::implementation_of(asked);
    CPPL_CHECK(models::parse_key(written).has_value());
    CPPL_CHECK(written.ends_with(";symbol=" + asked.symbol));

    const auto replaced = [&written](const std::string& from, const std::string& to) {
        std::string changed = written;
        changed.replace(changed.find(from), from.size(), to);
        return changed;
    };
    CPPL_CHECK(!models::parse_key(replaced("cppl-model:", "cppl-model;")).has_value());
    CPPL_CHECK(!models::parse_key(replaced(std::string(models::kCatalogVersion), "cppl-library-models-9.9.9")));
    CPPL_CHECK(!models::parse_key(replaced("std::vector::push_back", "std::vector::pop_back")).has_value());
    CPPL_CHECK(!models::parse_key(replaced("libstdc++-16", "libstdc++-17")).has_value());
    CPPL_CHECK(!models::parse_key(replaced(";leaves=3", ";leaves=03")).has_value());
    CPPL_CHECK(!models::parse_key(replaced(";family=vector;operation=push-back", ";operation=push-back;family=vector"))
                    .has_value());
    CPPL_CHECK(!models::parse_key(replaced(";throws=0", ";throws=2")).has_value());
    CPPL_CHECK(!models::parse_key(replaced(";symbol=" + asked.symbol, ";symbol=")).has_value());
    const std::optional<models::SpecializationKey> trailing = models::parse_key(written + ";");
    if (trailing.has_value()) {
        CPPL_CHECK(trailing->symbol != asked.symbol);
    }
    CPPL_CHECK(!models::parse_key("").has_value());
}

// SPEC: STDOBL-056
CPPL_TEST(TheCatalogHoldsOnlyTheBindingsConfiguration) {
    const models::Configuration configuration = gnu(Standard::Cxx20);
    const std::string component = models::configuration_component(configuration);
    CPPL_CHECK_EQ(component, std::string("library-models=c++20/libstdc++-16"));
    const std::string binding = component + ";standard=c++20;target=x86_64-linux";
    CPPL_CHECK((models::configuration_of(binding) == configuration));

    std::vector<models::SpecializationKey> keys = {key(Standard::Cxx20, Family::Vector, Operation::Size),
                                                   key(Standard::Cxx23, Family::Vector, Operation::Size),
                                                   key(Standard::Cxx20, Family::String, Operation::Data)};
    const std::vector<cppl::resource::Summary> catalog = models::library_summaries(binding, keys);
    // Another configuration's key, and one with no summary, yield no entry.
    CPPL_CHECK_EQ(catalog.size(), 1U);
    CPPL_CHECK_EQ(catalog.front().implementation, *models::implementation_of(keys.front()));

    CPPL_CHECK(models::library_summaries("standard=c++20", keys).empty());
    CPPL_CHECK(models::library_summaries(component + ";" + component, keys).empty());
    CPPL_CHECK(models::library_summaries("library-models=c++20/libstdc++-10", keys).empty());
    CPPL_CHECK(models::library_summaries("library-models=c++26/libstdc++-16", keys).empty());
    keys.push_back(key(Standard::Cxx26, Family::Vector, Operation::Size));
    const auto draft = models::library_summaries("library-models=c++26/libstdc++-16", keys);
    CPPL_CHECK_EQ(draft.size(), 1U);
    CPPL_CHECK_EQ(draft.front().implementation, *models::implementation_of(keys.back()));
    CPPL_CHECK(!models::configuration_of("library-models=c++2c/libstdc++-16").has_value());
    CPPL_CHECK(!models::configuration_of("library-models=c++29/libstdc++-16").has_value());
    CPPL_CHECK(!models::configuration_of("library-models=c++20/libc++-15").has_value());
    CPPL_CHECK(models::configuration_of("library-models=c++17/libc++-22").has_value());
}

// SPEC: STDOBL-057
CPPL_TEST(ASummaryMentionsOnlyWhatItDeclares) {
    const auto made = models::summary(key(Standard::Cxx20, Family::Vector, Operation::PushBack));
    CPPL_CHECK(made.has_value());
    CPPL_CHECK(models::well_formed(*made));

    // A pre-state naming a pointer result, or a fresh region.
    resource::Summary result_before = *made;
    result_before.pre.null.push_back(resource::PointerVar{made->pointer_parameters});
    CPPL_CHECK(!models::well_formed(result_before));
    resource::Summary fresh_before = *made;
    fresh_before.pre.chunks.front().footprint.region = resource::RegionVar{made->regions};
    CPPL_CHECK(!models::well_formed(fresh_before));

    // A logical variable beyond those declared.
    resource::Summary unbound = *made;
    unbound.normal.facts.push_back(
        resource::equal(cppl::kernel::Term::variable(cppl::kernel::VarIndex{100}), resource::integer(0)));
    CPPL_CHECK(!models::well_formed(unbound));

    // A guard whose provenance is another pointer's.
    resource::Summary misguarded = *made;
    misguarded.pre.guarded.front().provenance.pointer = resource::PointerVar{0};
    CPPL_CHECK(!models::well_formed(misguarded));

    // An exceptional exit naming a result.
    models::SpecializationKey throwing = key(Standard::Cxx20, Family::Vector, Operation::PushBack);
    throwing.may_throw = true;
    const auto thrown = models::summary(throwing);
    CPPL_CHECK(thrown.has_value());
    resource::Summary exceptional = *thrown;
    CPPL_CHECK(models::well_formed(exceptional));
    CPPL_CHECK(exceptional.exceptional.has_value());
    exceptional.exceptional->state.null.push_back(resource::PointerVar{exceptional.pointer_parameters});
    CPPL_CHECK(!models::well_formed(exceptional));
}
