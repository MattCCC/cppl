# cmake/CpplFormatting.cmake
#
# C++L-specific formatting: canonical placement of `expects`/`ensures`/
# `invariant`/`proves` clauses (Formatting.cmake's clang-format pass handles
# ordinary C/C++ layout but knows nothing about C++L syntax).
#
# This runs over the C++L source fixtures under tests/fixtures, using the
# `cppl-format` tool built from compiler/formatter (the same engine cppl-lsp
# uses for textDocument/formatting), and is folded into the repository's
# existing `format`/`format-check` targets so CI exercises exactly one
# command for both layers.

include_guard(GLOBAL)

if(NOT TARGET format OR NOT TARGET format-check)
    message(
        FATAL_ERROR
        "CpplFormatting.cmake requires Formatting.cmake to be included first."
    )
endif()

file(
    GLOB_RECURSE CPPL_L_FORMAT_FILES
    CONFIGURE_DEPENDS
    LIST_DIRECTORIES false

    "${PROJECT_SOURCE_DIR}/tests/fixtures/*.cpp"
    "${PROJECT_SOURCE_DIR}/tests/fixtures/*.hpp"
)

# `negative/` fixtures are deliberately malformed and pin the diagnostics the
# compiler must produce for them: a law carrying `decreases`, an unterminated
# construct, a clause written out of grammar order. Canonicalizing one would
# rewrite the very defect under test -- the formatter moves a law's `decreases`
# after its `proves`, which is the error `refused_declarations.sh` asserts on.
# They are held exactly as written.
list(
    FILTER CPPL_L_FORMAT_FILES
    EXCLUDE REGEX
    "/tests/fixtures/negative/"
)

# `directives/` fixtures write preprocessor directives inside C++L
# declarations, which erasure keeps where they stand (SPEC.md ERASE-017).
# cppl-format leaves a declaration with a directive in it as written, but one
# fixture puts a `_Pragma` macro between clauses, whose line canonical layout
# would join to the clause before it; and the hand-erased reference keeps every
# line where it was, which canonical blank lines would not.
list(
    FILTER CPPL_L_FORMAT_FILES
    EXCLUDE REGEX
    "/tests/fixtures/directives/"
)

# `positions/` fixtures write ordinary C++ after a C++L construct on the same
# line, and observe its column (SPEC.md ERASE-018); canonical layout would move
# it to a line of its own, and the hand-erased reference keeps every column
# where it was.
list(
    FILTER CPPL_L_FORMAT_FILES
    EXCLUDE REGEX
    "/tests/fixtures/positions/"
)

# `erasure_lines.cpp` breaks each construct over several lines to observe that
# erasure keeps them all (SPEC.md ERASE-005), its refinements too, which fit on
# one and which canonical layout would join.
list(
    FILTER CPPL_L_FORMAT_FILES
    EXCLUDE REGEX
    "/tests/fixtures/erasure_lines\\.cpp$"
)

list(
    SORT CPPL_L_FORMAT_FILES
)

if(CPPL_L_FORMAT_FILES)

    add_custom_target(
        cppl-format-apply

        COMMAND
            "$<TARGET_FILE:cppl-format>"
            -i
            ${CPPL_L_FORMAT_FILES}

        WORKING_DIRECTORY
            "${PROJECT_SOURCE_DIR}"

        COMMENT
            "Formatting C++L sources"

        VERBATIM
        COMMAND_EXPAND_LISTS
    )

    add_dependencies(cppl-format-apply cppl-format)
    add_dependencies(format cppl-format-apply)

    add_custom_target(
        cppl-format-check

        COMMAND
            "$<TARGET_FILE:cppl-format>"
            --check
            ${CPPL_L_FORMAT_FILES}

        COMMAND
            "${CMAKE_COMMAND}" -E echo "success"

        WORKING_DIRECTORY
            "${PROJECT_SOURCE_DIR}"

        COMMENT
            "Checking C++L source formatting"

        VERBATIM
        COMMAND_EXPAND_LISTS
    )

    add_dependencies(cppl-format-check cppl-format)
    add_dependencies(format-check cppl-format-check)

endif()
