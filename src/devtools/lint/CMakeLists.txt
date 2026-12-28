# The lint rules of `cppl-dev lint`, `cppl-mcp` and `cppl-lsp`, and what they
# read: the compiler's documents, the trust report among them, and files under
# limits. Portable C++ that starts no process and makes no POSIX call, so the
# editor reports the same findings on every platform it ships on, from the one
# implementation the command-line tools use. Like the rest of the developer
# tools, it links nothing of the compiler but the digest
# (tests/architecture/devtools_boundary.sh).
add_library(cppl_lint STATIC
    src/files.cpp
    src/lint.cpp
    src/lint_findings.cpp
    src/lint_render.cpp
    src/lint_rules.cpp
    src/lint_source.cpp
    src/report.cpp)

target_include_directories(cppl_lint PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)

target_link_libraries(cppl_lint
    PUBLIC cppl_json
    PRIVATE cppl_source cppl_project_options)

# Each header is analyzed on its own (cmake/HeaderChecks.cmake).
cppl_check_headers(cppl_lint)
