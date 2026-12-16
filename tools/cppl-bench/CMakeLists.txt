# cppl-bench: compares coding agents with and without the skills
# (ai/benchmark/README.md). A tool of this repository, not installed.
add_executable(cppl-bench main.cpp)

target_link_libraries(cppl-bench PRIVATE cppl_devtools cppl_project_options)

target_compile_definitions(cppl-bench PRIVATE CPPL_VERSION="${PROJECT_VERSION}")

# POSIX only, as the library it stands on (src/devtools/CMakeLists.txt).
if(WIN32)
    set_target_properties(cppl-bench PROPERTIES EXCLUDE_FROM_ALL TRUE)
endif()
