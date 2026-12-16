# cppl-mcp: the compiler as tools for coding agents (tools/cppl-mcp/README.md).
add_executable(cppl-mcp main.cpp)

target_link_libraries(cppl-mcp PRIVATE cppl_devtools cppl_project_options)

target_compile_definitions(cppl-mcp PRIVATE CPPL_VERSION="${PROJECT_VERSION}")

# POSIX only, as the library it stands on (src/devtools/CMakeLists.txt).
if(WIN32)
    set_target_properties(cppl-mcp PROPERTIES EXCLUDE_FROM_ALL TRUE)
endif()
