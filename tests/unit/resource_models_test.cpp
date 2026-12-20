// The standard-library models of the memory safety profile: the configuration
// each is bound to and the table of what each operation does to memory
// (SPEC.md STDOBL-044 to STDOBL-055; RFC 0031 4.6, MSP-028, MSP-053).
//
// A model is read from the compile's own macros and refused for a standard,
// library or release it is not bound to; an operation or specialization the
// table has no statement for is refused by name; and each statement says what
// the standard says the operation invalidates, in every standard it holds in.

#include "cppl/resource/models/catalog.hpp"
#include "cppl/resource/models/configuration.hpp"
#include "cppl/testing/test.hpp"

#include <array>
#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <utility>

namespace {

namespace models = cppl::resource::models;

using models::Effect;
using models::Family;
using models::Operation;
using models::Precondition;
using models::Standard;

models::LibraryMacros libstdcxx(std::string cplusplus, std::string release) {
    models::LibraryMacros macros;
    macros.cplusplus = std::move(cplusplus);
    macros.glibcxx_release = std::move(release);
    macros.glibcxx_cxx11_abi = "1";
    return macros;
}

models::LibraryMacros libcxx(std::string cplusplus, std::string version) {
    models::LibraryMacros macros;
    macros.cplusplus = std::move(cplusplus);
    macros.libcpp_version = std::move(version);
    macros.libcpp_abi_version = "1";
    return macros;
}

bool refused_with(const std::expected<models::Configuration, std::string>& read, const std::string& words) {
    return !read.has_value() && read.error().find(words) != std::string::npos &&
           read.error().find("STDOBL-044") != std::string::npos;
}

constexpr auto kStandards =
    std::to_array<Standard>({Standard::Cxx17, Standard::Cxx20, Standard::Cxx23, Standard::Cxx26});

models::Configuration configuration(Standard standard) {
    return models::Configuration{standard, models::LibraryFamily::Libstdcxx, 16};
}

models::Specialization scalar(Family family) {
    models::Specialization specialization;
    specialization.family = family;
    specialization.scalar_element = true;
    return specialization;
}

models::Statement found(Standard standard, Family family, Operation operation) {
    const std::expected<models::Statement, std::string> statement =
        models::find_statement(configuration(standard), scalar(family), operation);
    CPPL_CHECK(statement.has_value());
    return *statement;
}

bool refused(const std::expected<models::Statement, std::string>& statement, const std::string& words,
             const std::string& rule) {
    return !statement.has_value() && statement.error().find(words) != std::string::npos &&
           statement.error().find(rule) != std::string::npos;
}

} // namespace

// SPEC: STDOBL-044
CPPL_TEST(ConfigurationIsReadFromTheCompilesOwnMacros) {
    const auto gnu = models::read_configuration(libstdcxx("202002L", "16"));
    CPPL_CHECK(gnu.has_value());
    CPPL_CHECK((*gnu == models::Configuration{Standard::Cxx20, models::LibraryFamily::Libstdcxx, 16}));
    CPPL_CHECK_EQ(models::describe(*gnu), std::string("c++20, libstdc++ 16"));

    const auto llvm = models::read_configuration(libcxx("201703L", "220108"));
    CPPL_CHECK(llvm.has_value());
    CPPL_CHECK((*llvm == models::Configuration{Standard::Cxx17, models::LibraryFamily::Libcxx, 22}));
    CPPL_CHECK_EQ(models::describe(*llvm), std::string("c++17, libc++ 22"));

    const auto latest = models::read_configuration(libstdcxx("202302L", "11"));
    CPPL_CHECK(latest.has_value());
    CPPL_CHECK(latest->standard == Standard::Cxx23);
    CPPL_CHECK_EQ(latest->release, 11U);

    const auto draft = models::read_configuration(libstdcxx("202400L", "16"));
    CPPL_CHECK(draft.has_value());
    CPPL_CHECK(draft->standard == Standard::Cxx26);
    CPPL_CHECK_EQ(models::describe(*draft), std::string("c++26, libstdc++ 16"));
    const auto clang = models::read_configuration(libcxx("202400L", "220108"));
    CPPL_CHECK(clang.has_value());
    CPPL_CHECK_EQ(models::describe(*clang), std::string("c++26, libc++ 22"));
}

// SPEC: STDOBL-044
CPPL_TEST(StandardsTheModelsAreNotStatedForAreRefused) {
    CPPL_CHECK(refused_with(models::read_configuration(libstdcxx("201402L", "16")), "__cplusplus '201402L'"));
    CPPL_CHECK(refused_with(models::read_configuration(libstdcxx("202399L", "16")), "__cplusplus '202399L'"));
    CPPL_CHECK(refused_with(models::read_configuration(libstdcxx("202401L", "16")), "__cplusplus '202401L'"));
    CPPL_CHECK(refused_with(models::read_configuration(libstdcxx("2020", "16")), "__cplusplus '2020'"));
    models::LibraryMacros none = libstdcxx("", "16");
    none.cplusplus.reset();
    CPPL_CHECK(refused_with(models::read_configuration(none), "__cplusplus undefined"));
}

// SPEC: STDOBL-044
CPPL_TEST(LibrariesAndReleasesNoModelIsBoundToAreRefused) {
    CPPL_CHECK(refused_with(models::read_configuration(libstdcxx("202002L", "10")), "_GLIBCXX_RELEASE 10"));
    CPPL_CHECK(refused_with(models::read_configuration(libstdcxx("202002L", "17")), "_GLIBCXX_RELEASE 17"));
    CPPL_CHECK(refused_with(models::read_configuration(libstdcxx("202002L", "16x")), "_GLIBCXX_RELEASE 16x"));
    CPPL_CHECK(refused_with(models::read_configuration(libcxx("202002L", "150007")), "_LIBCPP_VERSION 150007"));
    CPPL_CHECK(refused_with(models::read_configuration(libcxx("202002L", "15007")), "_LIBCPP_VERSION 15007"));
    CPPL_CHECK(refused_with(models::read_configuration(libcxx("202002L", "230000")), "_LIBCPP_VERSION 230000"));

    models::LibraryMacros debug = libstdcxx("202002L", "16");
    debug.glibcxx_debug = "1";
    CPPL_CHECK(refused_with(models::read_configuration(debug), "_GLIBCXX_DEBUG"));

    // The old string ABI's strings share their characters between copies.
    models::LibraryMacros shared = libstdcxx("202002L", "16");
    shared.glibcxx_cxx11_abi = "0";
    CPPL_CHECK(refused_with(models::read_configuration(shared), "_GLIBCXX_USE_CXX11_ABI '0'"));
    shared.glibcxx_cxx11_abi.reset();
    CPPL_CHECK(refused_with(models::read_configuration(shared), "_GLIBCXX_USE_CXX11_ABI undefined"));

    models::LibraryMacros unstable = libcxx("202002L", "220108");
    unstable.libcpp_abi_version = "2";
    CPPL_CHECK(refused_with(models::read_configuration(unstable), "_LIBCPP_ABI_VERSION '2'"));
    unstable.libcpp_abi_version.reset();
    CPPL_CHECK(refused_with(models::read_configuration(unstable), "_LIBCPP_ABI_VERSION undefined"));

    models::LibraryMacros both = libstdcxx("202002L", "16");
    both.libcpp_version = "220108";
    both.libcpp_abi_version = "1";
    CPPL_CHECK(refused_with(models::read_configuration(both), "both _GLIBCXX_RELEASE and _LIBCPP_VERSION"));

    models::LibraryMacros microsoft;
    microsoft.cplusplus = "202002L";
    microsoft.msvc_stl_version = "143";
    CPPL_CHECK(refused_with(models::read_configuration(microsoft), "Microsoft STL"));

    models::LibraryMacros nothing;
    nothing.cplusplus = "202002L";
    CPPL_CHECK(refused_with(models::read_configuration(nothing), "identify no standard library"));
}

// SPEC: STDOBL-044
CPPL_TEST(ImplementationIdentityNamesTheStatementAndConfiguration) {
    const models::Statement clear = found(Standard::Cxx20, Family::Vector, Operation::Clear);
    const std::string gnu = models::implementation_identity(clear, configuration(Standard::Cxx20));
    CPPL_CHECK_EQ(gnu, std::string("cppl-model:std::vector::clear@") + std::string(models::kCatalogVersion) +
                           "/c++20/libstdc++-16");
    CPPL_CHECK(gnu != models::implementation_identity(clear, configuration(Standard::Cxx23)));
    CPPL_CHECK(models::implementation_identity(clear, configuration(Standard::Cxx23)) !=
               models::implementation_identity(clear, configuration(Standard::Cxx26)));
    CPPL_CHECK(gnu != models::implementation_identity(
                          clear, models::Configuration{Standard::Cxx20, models::LibraryFamily::Libstdcxx, 15}));
    CPPL_CHECK(gnu != models::implementation_identity(
                          clear, models::Configuration{Standard::Cxx20, models::LibraryFamily::Libcxx, 16}));
}

// SPEC: STDOBL-045
CPPL_TEST(SpanIsRefusedByNameInCxx17AndStatedFromCxx20) {
    const auto in17 = models::find_statement(configuration(Standard::Cxx17), scalar(Family::Span), Operation::Begin);
    CPPL_CHECK(refused(in17, "std::span is declared from C++20, and the unit is compiled as c++17", "STDOBL-045"));
    for (const Standard standard : {Standard::Cxx20, Standard::Cxx23, Standard::Cxx26}) {
        CPPL_CHECK(found(standard, Family::Span, Operation::Subscript).precondition == Precondition::IndexInBounds);
        CPPL_CHECK(found(standard, Family::Span, Operation::FromContainer).object == Effect::Views);
    }
}

// SPEC: STDOBL-045
CPPL_TEST(OperationsWithoutAStatementAreRefusedByName) {
    for (const Standard standard : kStandards) {
        CPPL_CHECK(refused(models::find_statement(configuration(standard), scalar(Family::Vector), Operation::Fill),
                           "'fill' of std::vector is not modeled", "STDOBL-045"));
        CPPL_CHECK(refused(
            models::find_statement(configuration(standard), scalar(Family::UniquePtr), Operation::CopyConstruct),
            "'copy construction' of std::unique_ptr is not modeled", "STDOBL-045"));
        CPPL_CHECK(refused(models::find_statement(configuration(standard), scalar(Family::Array), Operation::PushBack),
                           "'push_back' of std::array is not modeled", "STDOBL-045"));
    }
}

// SPEC: STDOBL-046
CPPL_TEST(SpecializationsOutsideTheDomainAreRefusedByName) {
    const models::Configuration in20 = configuration(Standard::Cxx20);
    models::Specialization booleans = scalar(Family::Vector);
    booleans.boolean_vector = true;
    CPPL_CHECK(refused(models::find_statement(in20, booleans, Operation::Size), "std::vector<bool>", "STDOBL-046"));
    models::Specialization allocated = scalar(Family::Vector);
    allocated.default_policy = false;
    CPPL_CHECK(refused(models::find_statement(in20, allocated, Operation::Size), "allocator other than", "STDOBL-046"));
    models::Specialization objects = scalar(Family::Vector);
    objects.scalar_element = false;
    CPPL_CHECK(refused(models::find_statement(in20, objects, Operation::Size), "not a scalar", "STDOBL-046"));
    models::Specialization arrays = scalar(Family::UniquePtr);
    arrays.array_object = true;
    CPPL_CHECK(refused(models::find_statement(in20, arrays, Operation::Get), "unique_ptr<T[]>", "STDOBL-046"));
    models::Specialization deleted = scalar(Family::UniquePtr);
    deleted.default_policy = false;
    CPPL_CHECK(refused(models::find_statement(in20, deleted, Operation::Get), "deleter other than", "STDOBL-046"));
    models::Specialization wide = scalar(Family::String);
    wide.character_string = false;
    CPPL_CHECK(refused(models::find_statement(in20, wide, Operation::Size), "other than std::string", "STDOBL-046"));
    models::Specialization fixed = scalar(Family::Span);
    fixed.dynamic_extent = false;
    CPPL_CHECK(refused(models::find_statement(in20, fixed, Operation::Size), "static extent", "STDOBL-046"));
}

// SPEC: STDOBL-047
CPPL_TEST(EveryOperationThatInvalidatesAVectorsElementsSaysSo) {
    for (const Standard standard : kStandards) {
        for (const Operation operation : {Operation::PushBack, Operation::Clear, Operation::Reserve, Operation::Resize,
                                          Operation::Insert, Operation::CopyAssign, Operation::MoveAssign}) {
            CPPL_CHECK(found(standard, Family::Vector, operation).object == Effect::Replaces);
        }
        CPPL_CHECK(found(standard, Family::Vector, Operation::PopBack).object == Effect::EndsLast);
        CPPL_CHECK(found(standard, Family::Vector, Operation::Erase).object == Effect::EndsFrom);
        CPPL_CHECK(found(standard, Family::Vector, Operation::Destroy).object == Effect::Destroys);
        CPPL_CHECK(found(standard, Family::Vector, Operation::MoveConstruct).operand == Effect::Replaces);
        CPPL_CHECK(found(standard, Family::Vector, Operation::MoveAssign).operand == Effect::Replaces);
        const models::Statement swap = found(standard, Family::Vector, Operation::Swap);
        CPPL_CHECK(swap.object == Effect::Transfers);
        CPPL_CHECK(swap.operand == Effect::Transfers);
        for (const Operation operation : {Operation::Size, Operation::Data, Operation::Begin, Operation::End,
                                          Operation::Subscript, Operation::Front, Operation::Back}) {
            CPPL_CHECK(found(standard, Family::Vector, operation).object == Effect::Keeps);
        }
    }
}

// SPEC: STDOBL-052
CPPL_TEST(AStringsMovesSwapsAndErasuresReplaceUnlikeAVectors) {
    for (const Standard standard : kStandards) {
        for (const Operation operation :
             {Operation::Swap, Operation::PopBack, Operation::Erase, Operation::MoveAssign, Operation::Append}) {
            CPPL_CHECK(found(standard, Family::String, operation).object == Effect::Replaces);
        }
        CPPL_CHECK(found(standard, Family::String, Operation::Swap).operand == Effect::Replaces);
        CPPL_CHECK(found(standard, Family::String, Operation::MoveConstruct).operand == Effect::Replaces);
        CPPL_CHECK(found(standard, Family::String, Operation::Subscript).object == Effect::Keeps);
    }
}

// SPEC: STDOBL-050
CPPL_TEST(UniquePtrOwnershipTransitionsAreStated) {
    for (const Standard standard : kStandards) {
        for (const Operation operation :
             {Operation::Reset, Operation::Destroy, Operation::NullAssign, Operation::MoveAssign, Operation::ResetTo}) {
            CPPL_CHECK(found(standard, Family::UniquePtr, operation).object == Effect::Destroys);
        }
        CPPL_CHECK(found(standard, Family::UniquePtr, Operation::Release).object == Effect::Relinquishes);
        CPPL_CHECK(found(standard, Family::UniquePtr, Operation::MoveConstruct).operand == Effect::Transfers);
        const models::Statement made = found(standard, Family::UniquePtr, Operation::MakeUnique);
        CPPL_CHECK(made.object == Effect::Acquires);
        CPPL_CHECK(made.on_exception == models::OnException::Unchanged);
        CPPL_CHECK(found(standard, Family::UniquePtr, Operation::Dereference).precondition == Precondition::Engaged);
        CPPL_CHECK(found(standard, Family::UniquePtr, Operation::ResetTo).precondition == Precondition::OwnedOrNull);
    }
}

// SPEC: STDOBL-055
CPPL_TEST(IteratorOperationsOweTheirRangePreconditions) {
    for (const Standard standard : kStandards) {
        CPPL_CHECK(found(standard, Family::Iterator, Operation::Dereference).precondition ==
                   Precondition::Dereferenceable);
        CPPL_CHECK(found(standard, Family::Iterator, Operation::Increment).precondition ==
                   Precondition::Dereferenceable);
        CPPL_CHECK(found(standard, Family::Iterator, Operation::Advance).precondition == Precondition::InRange);
        CPPL_CHECK(found(standard, Family::Iterator, Operation::Compare).precondition == Precondition::SameRange);
        CPPL_CHECK(found(standard, Family::Array, Operation::Swap).object == Effect::Keeps);
    }
}

// SPEC: STDOBL-049
CPPL_TEST(AnOperationThatMayAllocateIsStatedForItsExceptionalExit) {
    // Whether a call may throw is its declaration's to say; what holds if it
    // does is the table's, and an allocating operation is never NotThrowing.
    for (const models::Statement& statement : models::statements()) {
        if (statement.object == Effect::Acquires && statement.operation != Operation::MoveConstruct) {
            CPPL_CHECK(statement.on_exception == models::OnException::Unchanged);
        }
        if (statement.operation == Operation::PushBack || statement.operation == Operation::Reserve ||
            statement.operation == Operation::Insert || statement.operation == Operation::At) {
            CPPL_CHECK(statement.on_exception != models::OnException::NotThrowing);
        }
    }
}

// SPEC: STDOBL-045
CPPL_TEST(TheTableStatesEachOperationOnceInEachStandard) {
    const auto statements = models::statements();
    for (std::size_t index = 0; index < statements.size(); ++index) {
        const models::Statement& one = statements[index];
        CPPL_CHECK(!one.name.empty());
        CPPL_CHECK(!one.source.empty());
        CPPL_CHECK(one.rule.starts_with("STDOBL-05"));
        for (std::size_t other = index + 1; other < statements.size(); ++other) {
            const bool same_name = statements[other].name == one.name;
            CPPL_CHECK(!same_name);
            if (statements[other].family != one.family || statements[other].operation != one.operation) {
                continue;
            }
            // Two statements of one operation hold in disjoint standards.
            for (const Standard standard : kStandards) {
                const auto holds = [&](const models::Statement& statement) {
                    const auto rank = [](Standard value) {
                        return static_cast<int>(value);
                    };
                    return rank(statement.since) <= rank(standard) &&
                           (!statement.until.has_value() || rank(standard) <= rank(*statement.until));
                };
                const bool both = holds(one) && holds(statements[other]);
                CPPL_CHECK(!both);
            }
        }
    }
}
