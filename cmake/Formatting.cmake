# cmake/Formatting.cmake
#
# Repository-wide C/C++ formatting targets.
#
# Provides:
#
#   format
#       Reformat all project C/C++ source and header files in-place.
#
#   format-check
#       Verify formatting without modifying files.
#
# clang-format is resolved by LLVMToolchain.cmake and must come from the same
# LLVM installation as the Clang driver selected by CPPL.

include_guard(GLOBAL)

if(NOT COMMAND cppl_find_llvm_tool)
    message(
        FATAL_ERROR
        "Formatting.cmake requires LLVMToolchain.cmake to be included first."
    )
endif()

cppl_find_llvm_tool(
    CPPL_CLANG_FORMAT
    clang-format
)

# -----------------------------------------------------------------------------
# Configuration
# -----------------------------------------------------------------------------

set(
    CPPL_CLANG_FORMAT_CONFIG
    "${PROJECT_SOURCE_DIR}/.clang-format"
)

if(NOT EXISTS "${CPPL_CLANG_FORMAT_CONFIG}")
    message(
        FATAL_ERROR
        "CPPL requires a repository .clang-format file:\n"
        "  ${CPPL_CLANG_FORMAT_CONFIG}"
    )
endif()

# -----------------------------------------------------------------------------
# Source discovery
# -----------------------------------------------------------------------------

# Globbing is rooted at each top-level source directory rather than at
# PROJECT_SOURCE_DIR so that build trees are never walked at all. Globbing
# the whole project and filtering "/build/" out afterward still made
# CONFIGURE_DEPENDS watch that directory: test runs continuously write and
# remove scratch .cpp files under build/, so every build/lint/format-check
# invocation re-triggered a noisy CMake reconfigure.
set(
    CPPL_FORMAT_ROOTS
    clang
    compiler
    kernel
    src
    stdlib
    tests
    tools
    vir
)

set(CPPL_FORMAT_FILES)

foreach(CPPL_FORMAT_ROOT IN LISTS CPPL_FORMAT_ROOTS)
    file(
        GLOB_RECURSE CPPL_FORMAT_ROOT_FILES
        CONFIGURE_DEPENDS
        LIST_DIRECTORIES false

        "${PROJECT_SOURCE_DIR}/${CPPL_FORMAT_ROOT}/*.c"
        "${PROJECT_SOURCE_DIR}/${CPPL_FORMAT_ROOT}/*.cc"
        "${PROJECT_SOURCE_DIR}/${CPPL_FORMAT_ROOT}/*.cpp"
        "${PROJECT_SOURCE_DIR}/${CPPL_FORMAT_ROOT}/*.cxx"

        "${PROJECT_SOURCE_DIR}/${CPPL_FORMAT_ROOT}/*.h"
        "${PROJECT_SOURCE_DIR}/${CPPL_FORMAT_ROOT}/*.hh"
        "${PROJECT_SOURCE_DIR}/${CPPL_FORMAT_ROOT}/*.hpp"
        "${PROJECT_SOURCE_DIR}/${CPPL_FORMAT_ROOT}/*.hxx"

        "${PROJECT_SOURCE_DIR}/${CPPL_FORMAT_ROOT}/*.inc"
        "${PROJECT_SOURCE_DIR}/${CPPL_FORMAT_ROOT}/*.ipp"
        "${PROJECT_SOURCE_DIR}/${CPPL_FORMAT_ROOT}/*.tpp"
    )

    list(APPEND CPPL_FORMAT_FILES ${CPPL_FORMAT_ROOT_FILES})
endforeach()

# The exclusions below name directories inside the project, so they are matched
# against paths relative to it. Matched against absolute paths, they would also
# match wherever the checkout itself lives: a clone under a directory named
# `tmp` or `vendor` would silently format and check nothing at all.
set(CPPL_FORMAT_RELATIVE_FILES)
foreach(CPPL_FORMAT_FILE IN LISTS CPPL_FORMAT_FILES)
    cmake_path(
        RELATIVE_PATH CPPL_FORMAT_FILE
        BASE_DIRECTORY "${PROJECT_SOURCE_DIR}"
        OUTPUT_VARIABLE CPPL_FORMAT_RELATIVE_FILE
    )
    list(APPEND CPPL_FORMAT_RELATIVE_FILES "${CPPL_FORMAT_RELATIVE_FILE}")
endforeach()

list(
    FILTER CPPL_FORMAT_RELATIVE_FILES
    EXCLUDE REGEX
    "(^|/)(third_party|external|vendor|generated)/"
)

# `tmp/` is ignored scratch. It holds C++L sources and emitted runtime text,
# neither of which is C++ this project's style applies to.
list(
    FILTER CPPL_FORMAT_RELATIVE_FILES
    EXCLUDE REGEX
    "(^|/)tmp/"
)

# Test fixtures are C++L, not C++, and they carry the `.cpp` extension because
# that is what the driver compiles. clang-format parses them as C++: it reads
# `proves (P)` as a call and deletes the space, joins the clause lines of a
# `law` declaration into one, and rewrites `forall (T x) { ... }` as
# `forall(T x){...}`. The result is a different program, and for the negative
# fixtures it is no longer the diagnostic they pin. Formatting the corpus this
# project exists to parse is left to the project's own formatter.
list(
    FILTER CPPL_FORMAT_RELATIVE_FILES
    EXCLUDE REGEX
    "^tests/fixtures/"
)

# The library headers are C++L for the same reason: they state Laws and
# definitions, and clang-format rewrites `P ==> Q` in them as `P == > Q`.
list(
    FILTER CPPL_FORMAT_RELATIVE_FILES
    EXCLUDE REGEX
    "^stdlib/include/cppl/"
)

list(
    TRANSFORM CPPL_FORMAT_RELATIVE_FILES
    PREPEND "${PROJECT_SOURCE_DIR}/"
    OUTPUT_VARIABLE CPPL_FORMAT_FILES
)

list(
    SORT CPPL_FORMAT_FILES
)

# -----------------------------------------------------------------------------
# Targets
# -----------------------------------------------------------------------------

if(CPPL_FORMAT_FILES)

    add_custom_target(
        format

        COMMAND
            "${CPPL_CLANG_FORMAT}"
            -i
            -style=file
            ${CPPL_FORMAT_FILES}

        COMMAND
            "${CMAKE_COMMAND}" -E echo "success"

        WORKING_DIRECTORY
            "${PROJECT_SOURCE_DIR}"

        COMMENT
            "Formatting CPPL C/C++ sources"

        VERBATIM
        COMMAND_EXPAND_LISTS
    )

    add_custom_target(
        format-check

        COMMAND
            "${CPPL_CLANG_FORMAT}"
            --dry-run
            --Werror
            -style=file
            ${CPPL_FORMAT_FILES}

        COMMAND
            "${CMAKE_COMMAND}" -E echo "success"

        WORKING_DIRECTORY
            "${PROJECT_SOURCE_DIR}"

        COMMENT
            "Checking CPPL C/C++ source formatting"

        VERBATIM
        COMMAND_EXPAND_LISTS
    )

else()

    add_custom_target(
        format
        COMMAND
            "${CMAKE_COMMAND}" -E echo
            "No C/C++ files found to format."
        VERBATIM
    )

    add_custom_target(
        format-check
        COMMAND
            "${CMAKE_COMMAND}" -E echo
            "No C/C++ files found to check."
        VERBATIM
    )

endif()