add_library(cppl_elaboration STATIC
    src/body_walks.cpp
    src/elaborate.cpp
    src/elaborate_cases.cpp
    src/elaborate_contracts.cpp
    src/elaborate_elements.cpp
    src/elaborate_expressions.cpp
    src/elaborate_proofs.cpp
    src/elaborate_statements.cpp
    src/inferred_bindings.cpp
    src/throwing.cpp)

target_include_directories(cppl_elaboration PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)

target_link_libraries(cppl_elaboration
    PUBLIC cppl_vir cppl_decomposition cppl_clang cppl_frontend cppl_diagnostics
    PRIVATE cppl_project_options)

add_library(cppl::elaboration ALIAS cppl_elaboration)

# Each header is analyzed on its own (cmake/HeaderChecks.cmake).
cppl_check_headers(cppl_elaboration)
