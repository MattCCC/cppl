# The standard-library models of the memory safety profile (SPEC.md STDOBL-044
# to STDOBL-061; RFC 0031 4.6, MSP-028, MSP-053): the configuration a model is
# bound to, the table of what each modeled operation does to memory, and the
# asserted summaries built from it.
#
# It depends on the resource calculus and the kernel's terms and nothing else
# of the compiler, like the checker it may be linked into.
add_library(cppl_resource_models STATIC
    src/build.cpp
    src/catalog.cpp
    src/configuration.cpp
    src/container.cpp
    src/owning.cpp
    src/summaries.cpp
    src/view.cpp)

target_include_directories(cppl_resource_models PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)

target_link_libraries(cppl_resource_models
    PUBLIC cppl_resource
    PRIVATE cppl_project_options)

add_library(cppl::resource_models ALIAS cppl_resource_models)

# Each header is analyzed on its own (cmake/HeaderChecks.cmake).
cppl_check_headers(cppl_resource_models)
