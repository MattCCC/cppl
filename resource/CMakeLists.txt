# The resource calculus of the memory safety profile (SPEC.md 32.7, RFC 0031):
# the resource state, the modeled program, the certificate and, with the
# checker, the small trusted component that decides whether a certificate is
# accepted (RFC 0031 MSP-048; TRUST.md 15).
#
# It depends on the kernel's terms and propositions, in which its logical side
# conditions are stated, and on nothing else of the compiler: the checker must
# be separate from every producer of certificates (front end, Clang bridge,
# elaboration, obligations, automation). tests/architecture enforces this.
add_library(cppl_resource STATIC
    src/check.cpp
    src/check_call.cpp
    src/check_contents.cpp
    src/check_erasure.cpp
    src/check_joins.cpp
    src/check_lapse.cpp
    src/check_rules.cpp
    src/check_state.cpp
    src/check_steps.cpp
    src/check_stored.cpp
    src/check_summary.cpp
    src/check_terms.cpp
    src/state.cpp
    src/terms.cpp)

target_include_directories(cppl_resource PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)

target_link_libraries(cppl_resource
    PUBLIC cppl_kernel
    PRIVATE cppl_project_options)

add_library(cppl::resource ALIAS cppl_resource)

# Each header is analyzed on its own (cmake/HeaderChecks.cmake).
cppl_check_headers(cppl_resource include src)

# The standard-library models of the memory safety profile (SPEC.md STDOBL-044
# to STDOBL-055): asserted summaries a certificate's imports may carry, built
# from one reviewed table over the resource state and nothing else, so the
# checker can link it to compare what a certificate asserts with what the
# table states.
add_subdirectory(models)
