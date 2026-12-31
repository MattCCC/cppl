# The trusted proof kernel.
#
# This target deliberately links nothing. It must not gain dependencies on the
# frontend, the Clang bridge, VIR, solvers, diagnostics rendering or editor
# tooling (ARCHITECTURE.md 56, 95; TRUST.md 5.4). tests/architecture enforces this.
add_library(cppl_kernel STATIC
    src/arithmetic.cpp
    src/certificate.cpp
    src/check.cpp
    src/context.cpp
    src/float_facts.cpp
    src/int_facts.cpp
    src/float_terms.cpp
    src/floating.cpp
    src/linear.cpp
    src/proof.cpp
    src/proposition.cpp
    src/substitution.cpp
    src/term.cpp
    src/types.cpp)

target_include_directories(cppl_kernel PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)

target_link_libraries(cppl_kernel PRIVATE cppl_project_options)

add_library(cppl::kernel ALIAS cppl_kernel)

# Each header is analyzed on its own (cmake/HeaderChecks.cmake).
cppl_check_headers(cppl_kernel include src)

# Derived operations produce ordinary definitions and propositions and
# resume arithmetic queries for proof search. The checker and independent
# rechecker have no dependency on this target.
add_library(cppl_kernel_derived STATIC derived/arithmetic_prefix.cpp derived/family.cpp derived/recursion.cpp)
target_include_directories(cppl_kernel_derived PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/derived/include>)
target_link_libraries(cppl_kernel_derived PUBLIC cppl_kernel PRIVATE cppl_project_options)
cppl_check_headers(cppl_kernel_derived derived)
