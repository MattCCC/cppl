# cppl-dev: CPPL utilities for projects that use C++L (tools/cppl-dev/README.md).
add_executable(cppl-dev main.cpp)

target_link_libraries(cppl-dev PRIVATE cppl_devtools cppl_project_options)

target_compile_definitions(cppl-dev PRIVATE CPPL_VERSION="${PROJECT_VERSION}")

# POSIX only, as the library it stands on (src/devtools/CMakeLists.txt).
if(WIN32)
    set_target_properties(cppl-dev PROPERTIES EXCLUDE_FROM_ALL TRUE)
endif()
