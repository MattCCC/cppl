# Evidence production.
#
# Automation is untrusted by construction: it can only hand a proof term to the
# kernel, and the kernel decides. Solvers, tactics and search would be added
# here, behind the same boundary (ARCHITECTURE.md 54).
add_library(cppl_automation STATIC
    src/arithmetic.cpp
    src/arithmetic_rewriting.cpp
    src/arithmetic_premises.cpp
    src/ground_instances.cpp
    src/finite_support.cpp
    src/operand_cases.cpp
    src/refuted_premises.cpp
    src/boolean_cases.cpp
    src/converted_booleans.cpp
    src/selections.cpp
    src/decided_cases.cpp
    src/decidable_sides.cpp
    src/evidence.cpp
    src/evidence_size.cpp
    src/bit_bounds.cpp
    src/bitvectors.cpp
    src/smt.cpp
    src/bit_lemmas.cpp
    src/float_rows.cpp
    src/float_bounds.cpp
    src/float_lemmas.cpp
    src/float_order.cpp
    src/nonlinear.cpp
    src/nonlinear_lemmas.cpp
    src/quotients.cpp
    src/tables.cpp
    src/composition.cpp
    src/refuter.cpp
    src/relevance.cpp
    src/disjunctions.cpp
    src/scope.cpp
    src/witnesses.cpp
    src/candidates.cpp
    src/model.cpp
    src/model_values.cpp
    src/model_objects.cpp
    src/counterexample.cpp)

target_include_directories(cppl_automation PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)

target_link_libraries(cppl_automation
    PUBLIC cppl_kernel cppl_obligations cppl_diagnostics
    PRIVATE cppl_kernel_derived cppl_refutation cppl_project_options)

if(CPPL_BUILD_COQ_REPLAY)
    target_compile_definitions(cppl_automation PRIVATE CPPL_CAPTURE_REPLAY=1)
endif()

add_library(cppl::automation ALIAS cppl_automation)

# Each header is analyzed on its own (cmake/HeaderChecks.cmake).
cppl_check_headers(cppl_automation)
