# What the developer tools share: running the compiler and reading
# files under limits, and the reports it writes. A client of the compiler's command line and its
# documents, which links nothing of the compiler
# but the digest (tests/architecture/devtools_boundary.sh).
add_library(cppl_devtools STATIC
    src/benchmark.cpp
    src/compiler.cpp
    src/doctor.cpp
    src/files.cpp
    src/lint.cpp
    src/lint_check.cpp
    src/lint_findings.cpp
    src/lint_render.cpp
    src/lint_rules.cpp
    src/lint_source.cpp
    src/mcp.cpp
    src/process.cpp
    src/report.cpp
    src/reproduce.cpp
    src/skills.cpp
    src/snapshot.cpp
    src/temporary_directory.cpp)

target_include_directories(cppl_devtools PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)

target_link_libraries(cppl_devtools
    PUBLIC cppl_json
    PRIVATE cppl_source cppl_project_options)

# The developer tools are written to POSIX and are not built on Windows; the target stays for its headers' checks.
if(WIN32)
    set_target_properties(cppl_devtools PROPERTIES EXCLUDE_FROM_ALL TRUE)
endif()

# Each header is analyzed on its own (cmake/HeaderChecks.cmake).
cppl_check_headers(cppl_devtools)
