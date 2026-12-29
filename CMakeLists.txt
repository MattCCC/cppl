cmake_minimum_required(VERSION 3.25)

# Apple's linker warns on every repeated static library; CMake 3.29+ drops repeats only where the linker allows it.
if(POLICY CMP0156)
    cmake_policy(SET CMP0156 NEW)
endif()

project(
    cppl
    VERSION 1.2.0
    DESCRIPTION "CPPL: formal verification through mathematics, proofs and laws"
    LANGUAGES CXX
)

# -----------------------------------------------------------------------------
# CMake modules
# -----------------------------------------------------------------------------

list(
    APPEND CMAKE_MODULE_PATH
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake"
)

# -----------------------------------------------------------------------------
# C++ configuration
# -----------------------------------------------------------------------------

set(CMAKE_CXX_STANDARD 23)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

set(CMAKE_EXPORT_COMPILE_COMMANDS ON)

# Compile through ccache wherever it is installed, so a rebuild of an unchanged
# translation unit is a cache hit. A launcher the configuration names already
# is kept, and CPPL_USE_CCACHE=OFF compiles directly. ccache changes no output.
option(CPPL_USE_CCACHE "Compile through ccache when it is installed" ON)
if(CPPL_USE_CCACHE AND NOT CMAKE_CXX_COMPILER_LAUNCHER)
    find_program(CPPL_CCACHE_PROGRAM ccache)
    if(CPPL_CCACHE_PROGRAM)
        set(CMAKE_CXX_COMPILER_LAUNCHER "${CPPL_CCACHE_PROGRAM}")
        message(STATUS "Compiling through ccache: ${CPPL_CCACHE_PROGRAM}")
    endif()
endif()

set(
    CMAKE_RUNTIME_OUTPUT_DIRECTORY
    "${CMAKE_BINARY_DIR}/bin"
)

set(
    CMAKE_LIBRARY_OUTPUT_DIRECTORY
    "${CMAKE_BINARY_DIR}/lib"
)

set(
    CMAKE_ARCHIVE_OUTPUT_DIRECTORY
    "${CMAKE_BINARY_DIR}/lib"
)

if(
    NOT CMAKE_BUILD_TYPE
    AND NOT CMAKE_CONFIGURATION_TYPES
)
    set(
        CMAKE_BUILD_TYPE
        RelWithDebInfo
        CACHE STRING
        "Build type"
        FORCE
    )
endif()

# -----------------------------------------------------------------------------
# Project options
# -----------------------------------------------------------------------------

option(
    CPPL_BUILD_TESTS
    "Build the CPPL test suites"
    ON
)

# Opt-in reference checker and observation of verification test judgments.
option(CPPL_BUILD_COQ_REPLAY "Build the independently extracted Coq reference checker and differential tests" OFF)

# Set by every ci-* preset. It enables the configure-time environment banner
# that makes a local run and a GitHub run directly comparable. It must never
# change what gets built.
option(
    CPPL_CI
    "Report the full toolchain environment at configure time"
    OFF
)

option(
    CPPL_WARNINGS_AS_ERRORS
    "Treat compiler warnings as errors"
    OFF
)

option(
    CPPL_ENABLE_ASAN
    "Enable AddressSanitizer"
    OFF
)

option(
    CPPL_ENABLE_UBSAN
    "Enable UndefinedBehaviorSanitizer"
    OFF
)

option(
    CPPL_ENABLE_TSAN
    "Enable ThreadSanitizer"
    OFF
)

option(
    CPPL_ENABLE_HARDENING
    "Build with the platform's exploit mitigations (cmake/Hardening.cmake)"
    OFF
)

option(
    CPPL_BUILD_FUZZERS
    "Link the fuzz targets in tests/fuzz with libFuzzer (LLVM Clang only)"
    OFF
)

option(
    CPPL_LINK_WITH_LLD
    "Link with LLVM's lld where the toolchain provides it (cmake/Linker.cmake)"
    ON
)

option(
    CPPL_SPLIT_DEBUG_INFO
    "Keep ELF debug information beside the objects (cmake/DebugInformation.cmake)"
    ON
)

# -----------------------------------------------------------------------------
# CI host-environment isolation
# -----------------------------------------------------------------------------

include(ci/HostEnvironment)
cppl_ci_check_host_environment()

# -----------------------------------------------------------------------------
# Common project compile options
# -----------------------------------------------------------------------------

add_library(cppl_project_options INTERFACE)

if(MSVC)
    target_compile_options(
        cppl_project_options
        INTERFACE
            /W4
            /permissive-
    )

    if(CPPL_WARNINGS_AS_ERRORS)
        target_compile_options(
            cppl_project_options
            INTERFACE
                /WX
        )
    endif()
else()
    target_compile_options(
        cppl_project_options
        INTERFACE
            -Wall
            -Wextra
            -Wpedantic
            -Wshadow
            -Wconversion
            -Wsign-conversion
    )

    if(CPPL_WARNINGS_AS_ERRORS)
        target_compile_options(
            cppl_project_options
            INTERFACE
                -Werror
        )
    endif()
endif()

if(NOT MSVC OR CMAKE_CXX_COMPILER_ID STREQUAL "Clang")
    # Clang 22 added -Wmissing-designated-field-initializers to -Wextra, which
    # clang-cl's /W4 turns on as well. It fires on a designated initializer
    # that omits a trailing field, which is how this codebase says "this field
    # keeps its in-class default". Spelling
    # every defaulted field out at each site would make adding a struct member
    # break unrelated call sites, so the warning is declined rather than the
    # idiom abandoned. Every other warning, and -Werror, stay in force.
    #
    # The positive form is what gets probed. A compiler that does not know a
    # -Wno-<x> accepts it silently and only mentions it if some other
    # diagnostic fires ("unrecognized command-line option ... may have been
    # intended to silence earlier diagnostics"), so probing -Wno- directly
    # succeeds everywhere and proves nothing.
    include(CheckCXXCompilerFlag)

    check_cxx_compiler_flag(
        -Wmissing-designated-field-initializers
        CPPL_HAVE_MISSING_DESIGNATED_FIELD_INITIALIZERS
    )

    if(CPPL_HAVE_MISSING_DESIGNATED_FIELD_INITIALIZERS)
        target_compile_options(
            cppl_project_options
            INTERFACE
                -Wno-missing-designated-field-initializers
        )
    endif()
endif()

# -----------------------------------------------------------------------------
# Sanitizers
# -----------------------------------------------------------------------------

if(
    CPPL_ENABLE_TSAN
    AND (CPPL_ENABLE_ASAN OR CPPL_ENABLE_UBSAN)
)
    message(
        FATAL_ERROR
        "ThreadSanitizer cannot be combined with ASan or UBSan."
    )
endif()

if(CPPL_ENABLE_ASAN)
    if(MSVC)
        message(
            FATAL_ERROR
            "CPPL_ENABLE_ASAN is not configured for MSVC."
        )
    endif()

    target_compile_options(
        cppl_project_options
        INTERFACE
            -fsanitize=address
            -fno-omit-frame-pointer
            -fno-optimize-sibling-calls
    )

    target_link_options(
        cppl_project_options
        INTERFACE
            -fsanitize=address
    )
endif()

if(CPPL_ENABLE_UBSAN)
    if(MSVC)
        message(
            FATAL_ERROR
            "CPPL_ENABLE_UBSAN is not configured for MSVC."
        )
    endif()

    # A UBSan finding otherwise prints a report and lets the program carry on,
    # so a test that hits undefined behavior still passes. Every check aborts
    # instead, the way ASan does.
    target_compile_options(
        cppl_project_options
        INTERFACE
            -fsanitize=undefined
            -fno-sanitize-recover=undefined
            -fno-omit-frame-pointer
            -fno-optimize-sibling-calls
    )

    target_link_options(
        cppl_project_options
        INTERFACE
            -fsanitize=undefined
    )
endif()

if(CPPL_ENABLE_TSAN)
    if(MSVC)
        message(
            FATAL_ERROR
            "CPPL_ENABLE_TSAN is not configured for MSVC."
        )
    endif()

    target_compile_options(
        cppl_project_options
        INTERFACE
            -fsanitize=thread
            -fno-omit-frame-pointer
            -fno-optimize-sibling-calls
    )

    target_link_options(
        cppl_project_options
        INTERFACE
            -fsanitize=thread
    )
endif()

# -----------------------------------------------------------------------------
# Hardening
# -----------------------------------------------------------------------------
#
# The shipped configuration. A sanitizer build is a diagnostic build instead,
# and fortified libc calls bypass the functions ASan intercepts, so the two
# are never combined.

if(
    CPPL_ENABLE_HARDENING
    AND (CPPL_ENABLE_ASAN OR CPPL_ENABLE_UBSAN OR CPPL_ENABLE_TSAN)
)
    message(
        FATAL_ERROR
        "CPPL_ENABLE_HARDENING cannot be combined with a sanitizer."
    )
endif()

if(CPPL_ENABLE_HARDENING)
    include(Hardening)
    cppl_enable_hardening(cppl_project_options)
endif()

# -----------------------------------------------------------------------------
# Linker
# -----------------------------------------------------------------------------
#
# Every executable, not only those linking cppl_project_options: an
# incremental build is mostly relinking, and the linker is the same program
# for all of them.

include(Linker)
cppl_select_linker()

message(
    STATUS
    "CPPL: linker       ${CPPL_LINKER}"
)

# -----------------------------------------------------------------------------
# Debug information
# -----------------------------------------------------------------------------
#
# Every executable, as for the linker: each of them that writes an interface
# reads itself.

include(DebugInformation)
cppl_split_debug_information()

message(
    STATUS
    "CPPL: debug info   ${CPPL_DEBUG_INFORMATION}"
)

# -----------------------------------------------------------------------------
# Stack
# -----------------------------------------------------------------------------
#
# Every executable has the stack the compiler's limits on a body are set for.

include(StackSize)
cppl_set_executable_stack()

message(
    STATUS
    "CPPL: stack        ${CPPL_EXECUTABLE_STACK}"
)

# -----------------------------------------------------------------------------
# Fuzzing
# -----------------------------------------------------------------------------
#
# Every component is compiled with libFuzzer's coverage instrumentation, and
# only the fuzz targets link libFuzzer itself (tests/fuzz/CMakeLists.txt).
# Other executables still link: the sanitizer runtimes define the coverage
# callbacks.

if(CPPL_BUILD_FUZZERS)
    if(
        NOT CMAKE_CXX_COMPILER_ID STREQUAL "Clang"
        OR CMAKE_CXX_COMPILER_FRONTEND_VARIANT STREQUAL "MSVC"
    )
        message(
            FATAL_ERROR
            "CPPL_BUILD_FUZZERS needs LLVM Clang with its compiler-rt; "
            "${CMAKE_CXX_COMPILER_ID} does not provide libFuzzer "
            "(AppleClang ships without it)."
        )
    endif()

    if(NOT CPPL_BUILD_TESTS)
        message(
            FATAL_ERROR
            "CPPL_BUILD_FUZZERS registers the fuzz targets with the tests; "
            "it needs CPPL_BUILD_TESTS."
        )
    endif()

    if(CPPL_ENABLE_TSAN)
        message(
            FATAL_ERROR
            "libFuzzer does not support ThreadSanitizer."
        )
    endif()

    target_compile_options(
        cppl_project_options
        INTERFACE
            -fsanitize=fuzzer-no-link
    )
endif()

include(PublicFiles)
option(CPPL_VIR_ONLY "Build the VIR verifier and rechecker without source adapters or LibClang" OFF)
if(CPPL_VIR_ONLY)
    if(CPPL_BUILD_FUZZERS OR CPPL_BUILD_COQ_REPLAY)
        message(FATAL_ERROR "The compiler fuzz and replay targets require a separate compiler build")
    endif()
    include(HeaderChecks)
    add_subdirectory(compiler/source)
    add_subdirectory(kernel)
    add_subdirectory(resource)
    add_subdirectory(vir)
    add_subdirectory(compiler/diagnostics)
    add_subdirectory(compiler/artifact)
    add_subdirectory(compiler/decomposition)
    add_subdirectory(compiler/refutation)
    add_subdirectory(compiler/obligations)
    add_subdirectory(compiler/automation)
    add_subdirectory(compiler/driver)
    add_subdirectory(src/json)
    add_subdirectory(tools/cppl-recheck)
    if(CPPL_BUILD_TESTS)
        enable_testing()
    endif()
    add_subdirectory(tools/cppl-vir)
    include(GNUInstallDirs)
    cppl_public_files("${PROJECT_SOURCE_DIR}" "${CMAKE_INSTALL_DOCDIR}" LICENSE.md NOTICE.md)
    install(TARGETS cppl-recheck RUNTIME DESTINATION "${CMAKE_INSTALL_BINDIR}")
    return()
endif()

# -----------------------------------------------------------------------------
# Clang / LLVM
# -----------------------------------------------------------------------------
#
# LibClang is the semantic bridge used by CPPL.
#
# The Clang driver resolved by FindLibClang.cmake is also made the authoritative
# LLVM installation for auxiliary tooling such as clang-format and clang-tidy.
#
# This preserves the single-toolchain invariant:
#
#   libclang
#   clang++
#   clang-format
#   clang-tidy
#
# should all belong to the same LLVM major version.

find_package(LibClang REQUIRED)

if(
    NOT DEFINED LibClang_CLANG_EXECUTABLE
    OR LibClang_CLANG_EXECUTABLE STREQUAL ""
)
    message(
        FATAL_ERROR
        "LibClang was found, but FindLibClang.cmake did not provide "
        "LibClang_CLANG_EXECUTABLE."
    )
endif()

if(NOT EXISTS "${LibClang_CLANG_EXECUTABLE}")
    message(
        FATAL_ERROR
        "The Clang driver resolved by FindLibClang.cmake does not exist:\n"
        "  ${LibClang_CLANG_EXECUTABLE}"
    )
endif()

set(
    CPPL_DEFAULT_CLANG
    "${LibClang_CLANG_EXECUTABLE}"
    CACHE FILEPATH
    "Clang driver used for preprocessing and native code generation"
    FORCE
)

set(
    CPPL_CLANG_DRIVER
    "${CPPL_DEFAULT_CLANG}"
    CACHE INTERNAL
    "Authoritative Clang driver selected by CPPL"
    FORCE
)

message(
    STATUS
    "CPPL: libclang     ${LibClang_LIBRARY}"
)

message(
    STATUS
    "CPPL: clang driver ${CPPL_CLANG_DRIVER}"
)

# IMPORTANT:
# LLVMToolchain must be included only after CPPL_CLANG_DRIVER has been set.
#
# Formatting and linting depend on LLVMToolchain.

include(LLVMToolchain)
include(Formatting)
include(Linting)
include(HeaderChecks)

# Reported after Formatting/Linting so that clang-format and clang-tidy have
# been resolved and can be named in the banner.
include(ci/Environment)
cppl_ci_report_environment()

# -----------------------------------------------------------------------------
# CPPL components
# -----------------------------------------------------------------------------

# Source identity is a leaf used by both the VIR and Clang bridge.

add_subdirectory(compiler/source)
add_subdirectory(kernel)
# The resource calculus and its checker: above the kernel, below every
# producer of resource certificates (resource/CMakeLists.txt).
add_subdirectory(resource)
add_subdirectory(vir)
add_subdirectory(clang)
add_subdirectory(compiler)
add_subdirectory(tools/cppl-lsp)
add_subdirectory(tools/cppl-format)
add_subdirectory(tools/cppl-recheck)
add_subdirectory(tools/cppl-dev)
add_subdirectory(tools/cppl-mcp)
add_subdirectory(tools/cppl-bench)
add_subdirectory(tools/cppl-coq-replay)
add_subdirectory(tools/cppl-spec-rules)
add_subdirectory(src/json)
add_subdirectory(tools/math)
add_subdirectory(tools/cppl-vir)
add_subdirectory(src/devtools)
add_subdirectory(src/lsp)

# CpplFormatting depends on the cppl-format target above, so it is included
# here rather than alongside Formatting/Linting.

include(CpplFormatting)

# -----------------------------------------------------------------------------
# Tests
# -----------------------------------------------------------------------------

if(CPPL_BUILD_TESTS)
    enable_testing()
    add_subdirectory(tests)
endif()

# Every header belongs to exactly one component and is analyzed on its own.
if(CPPL_BUILD_TESTS)
    cppl_add_header_checks(compiler kernel resource vir clang src tools tests/support)
else()
    cppl_add_header_checks(compiler kernel resource vir clang src tools)
endif()

# -----------------------------------------------------------------------------
# Installation
# -----------------------------------------------------------------------------
#
# The tools a user runs: the compiler, the language server, the formatter, the
# rechecker, which checks a compilation's proof evidence again with the kernel
# alone, and the developer utilities and the agents' server, which are not built on
# Windows. Internal libraries, tests, VIR components and build-system
# artifacts remain inside the build tree.
#
# An installed CPPL is a client of the LLVM installation it was built against,
# as the build tree is (docs/INSTALL.md). It does not ship LLVM:
#
#   - the Clang driver `cppl` preprocesses and compiles with, and the
#     `clang-format` the formatter runs, are recorded by absolute path, and can
#     be named instead with `cppl --cppl-clang=`, `cppl-lsp --clang` and
#     `cppl-format --clang-format=`;
#   - libclang, the Clang that resolves C++ semantics, is found through the
#     runtime search path recorded below, the directory the build linked it
#     from, and otherwise through the dynamic loader's own search path.
#
# `cppl --cppl-version` names both Clangs and warns when they are not one
# release. Nothing the tools read at run time comes from the source or build
# tree (tests/integration/installed_package.sh).

include(GNUInstallDirs)

get_filename_component(
    CPPL_LIBCLANG_DIR
    "${LibClang_LIBRARY}"
    DIRECTORY
)

set_target_properties(
    cppl
    cppl-lsp
    cppl-format
    PROPERTIES
        INSTALL_RPATH "${CPPL_LIBCLANG_DIR}"
)

# The others link neither libclang nor LLVM, so they record no search path.
install(
    TARGETS cppl cppl-lsp cppl-format cppl-recheck
    RUNTIME DESTINATION "${CMAKE_INSTALL_BINDIR}"
)
if(NOT WIN32)
    install(
        TARGETS cppl-dev cppl-mcp
        RUNTIME DESTINATION "${CMAKE_INSTALL_BINDIR}"
    )
endif()

cppl_public_files("${PROJECT_SOURCE_DIR}" "${CMAKE_INSTALL_DOCDIR}" README.md LICENSE.md NOTICE.md)
cppl_public_files("${PROJECT_SOURCE_DIR}/docs" "${CMAKE_INSTALL_DOCDIR}" INSTALL.md)
cppl_public_files("${PROJECT_SOURCE_DIR}/cmake" "${CMAKE_INSTALL_DATADIR}/cppl/cmake" CpplVerification.cmake)
set(math_headers
    math/LEAN-NOTICES.md
    math/NOTICE.md
    math/algebra.hpp
    math/algebra_order.hpp
    math/binary.hpp
    math/bits.hpp
    math/boolean.hpp
    math/boolean_2.hpp
    math/collections.hpp
    math/conversions.hpp
    math/finite_sets.hpp
    math/finite_sets_2.hpp
    math/fixed_integers.hpp
    math/indices.hpp
    math/integers.hpp
    math/intervals.hpp
    math/intervals_2.hpp
    math/maps.hpp
    math/multisets.hpp
    math/natural_algebra.hpp
    math/natural_algebra_order.hpp
    math/naturals.hpp
    math/naturals_2.hpp
    math/order.hpp
    math/ranks.hpp
    math/sequences.hpp
    math/sequences_2.hpp
    math/third_party/Apache-2.0.txt
    math/third_party/CeCILL-B.txt
    math/third_party/LGPL-2.1.txt
    math/unsigned.hpp
    math/vectors.hpp
)
cppl_public_files("${PROJECT_SOURCE_DIR}/stdlib/include/cppl" "${CMAKE_INSTALL_INCLUDEDIR}/cppl"
    integer.hpp integer_operations.hpp wrapping.hpp checked.hpp saturating.hpp algebra.hpp collection_algebra.hpp
    vector_algebra.hpp multiset_algebra.hpp
    sequence_algebra.hpp
    matrix_algebra.hpp
    set_algebra.hpp map_algebra.hpp
    rational.hpp
    ${math_headers})

# -----------------------------------------------------------------------------
# Packaging
# -----------------------------------------------------------------------------
#
# `cmake --build --preset release --target package` writes the archive and,
# beside it, `<archive>.sha256`, its SHA-256 in the form `sha256sum -c` reads.
# The archive is stripped: debug information names the build machine's paths,
# and a user runs the tools, not a debugger over them. Its file name names the
# version and the platform it was built on, which is the only platform it is
# claimed for (docs/STATUS.md, "V1 closure: delivery").

set(
    CPACK_PACKAGE_NAME
    "cppl"
)

set(
    CPACK_PACKAGE_VENDOR
    "CPPL"
)

set(
    CPACK_PACKAGE_VERSION
    "${PROJECT_VERSION}"
)

set(
    CPACK_PACKAGE_DIRECTORY
    "${CMAKE_BINARY_DIR}/packages"
)

set(
    CPACK_PACKAGE_FILE_NAME
    "cppl-${PROJECT_VERSION}-${CMAKE_SYSTEM_NAME}-${CMAKE_SYSTEM_PROCESSOR}"
)

set(
    CPACK_PACKAGE_CHECKSUM
    "SHA256"
)

set(
    CPACK_STRIP_FILES
    ON
)

set(
    CPACK_RESOURCE_FILE_LICENSE
    "${PROJECT_SOURCE_DIR}/LICENSE.md"
)

if(WIN32)
    set(
        CPACK_GENERATOR
        "ZIP"
    )
else()
    set(
        CPACK_GENERATOR
        "TGZ"
    )
endif()
set(CPACK_PROJECT_CONFIG_FILE "${CMAKE_CURRENT_SOURCE_DIR}/cmake/ReleaseArchive.cmake")

include(CPack)
