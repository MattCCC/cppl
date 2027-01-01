# Test suites, divided by responsibility (ARCHITECTURE.md 82).
#
#   unit          isolated implementation behaviour
#   kernel        the proof rules themselves, without the rest of the compiler
#   negative      programs and proofs that must be rejected
#   conformance   valid supported C++ stays valid C++L, in every target standard
#   integration   the driver, arguments, headers, reproducibility
#   e2e           source in, verified native executable out
#   architecture  dependency direction
#   ci            the repository checks (cmake/ci) over trees built for them

# The harness, and the parallel loop exhaustive cases share (support/include).
add_library(cppl_testing STATIC support/src/test.cpp support/src/parallel.cpp)
target_include_directories(cppl_testing PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/support/include>)
target_link_libraries(cppl_testing PRIVATE cppl_project_options)
# Only the harness's own headers: the fixtures are programs under test.
cppl_check_headers(cppl_testing support/include)

# An independent finite model of the kernel's core, a generator of mostly valid
# derivations with deliberate defects, and the oracle relating the two
# (docs/KERNEL.md, "Testing"). Shared by the kernel property tests and the
# kernel fuzz targets. It reaches the untrusted producers, refutation and
# automation, only to have candidate evidence to put to the kernel.
add_library(cppl_kernel_testing STATIC
    support/kernel/src/kernel_generator.cpp
    support/kernel/src/kernel_generator_arithmetic.cpp
    support/kernel/src/kernel_generator_eliminations.cpp
    support/kernel/src/kernel_generator_existentials.cpp
    support/kernel/src/kernel_generator_rules.cpp
    support/kernel/src/kernel_generator_terms.cpp
    support/kernel/src/kernel_model.cpp
    support/kernel/src/kernel_oracle.cpp)
target_include_directories(cppl_kernel_testing PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/support/kernel/include>)
target_link_libraries(cppl_kernel_testing
    PUBLIC cppl_kernel
    PRIVATE cppl_refutation cppl_automation cppl_kernel_derived cppl_project_options)
cppl_check_headers(cppl_kernel_testing support/kernel)

# Labels are what CTest selects a tier with (`ctest -L unit`). They are applied
# at registration so no list of tests is maintained anywhere else -- not in the
# Makefile, and not in a CI workflow.
#
# The tier is derived from the test name's prefix, which already encodes the
# responsibility split documented above. `kernel_*` is a compiled in-process
# suite, so it carries both its own tier and `unit`.
function(cppl_test_tier name out_var)
    if(${name} MATCHES "^kernel_")
        set(${out_var} "kernel;unit" PARENT_SCOPE)
    elseif(${name} MATCHES "^negative_")
        set(${out_var} "negative" PARENT_SCOPE)
    elseif(${name} MATCHES "^conformance_")
        set(${out_var} "conformance" PARENT_SCOPE)
    elseif(${name} MATCHES "^integration_")
        set(${out_var} "integration" PARENT_SCOPE)
    elseif(${name} MATCHES "^e2e_")
        set(${out_var} "e2e" PARENT_SCOPE)
    elseif(${name} MATCHES "^architecture_")
        set(${out_var} "architecture" PARENT_SCOPE)
    else()
        set(${out_var} "unit" PARENT_SCOPE)
    endif()
endfunction()

# Every test runs under hard resource limits (support/bounded.sh): a file it
# writes is capped and every process it starts has a CPU budget, so a test that
# goes wrong fails instead of filling the disk or outliving an interrupted run.
# The wall-clock bound is CTest's own timeout, set on every test.
set(CPPL_BOUNDED "${CMAKE_CURRENT_SOURCE_DIR}/support/bounded.sh")
# A script test works in a directory of its own under the build's work
# directory, emptied before it runs and removed once it passes
# (support/scratch.sh), so no run's files accumulate.
set(CPPL_SCRATCH "${CMAKE_CURRENT_SOURCE_DIR}/support/scratch.sh")
# A sanitizer slows every process it instruments several times over, so its
# bound grows with it: a test fails for running away, never for running
# instrumented. On a hosted runner the slowest test is projected at about 1400
# seconds under AddressSanitizer, three cases at a time, and 3200 to 4300 under
# ThreadSanitizer, one at a time.
if(CPPL_ENABLE_TSAN)
    set(CPPL_TEST_TIMEOUT 7200)
elseif(CPPL_ENABLE_ASAN OR CPPL_ENABLE_UBSAN)
    set(CPPL_TEST_TIMEOUT 2400)
else()
    set(CPPL_TEST_TIMEOUT 600)
endif()

# A script that runs its cases side by side (support/parallel.sh) runs
# CPPL_TEST_JOBS of them at once, and CTest counts as many of its slots for it:
# `ctest -j N` keeps N processes busy and no more, and a runner that runs one
# test at a time still runs that test's cases side by side. Four, one per
# processor of a hosted runner, which has 16 GB: no compile of a fixture takes
# 2 GB. A sanitizer multiplies what a compile takes. Under AddressSanitizer the
# largest takes 3.2 GB, so three run at once; under ThreadSanitizer 7 to 9 GB,
# so one. -DCPPL_TEST_JOBS=<n> sets it.
if(NOT DEFINED CPPL_TEST_JOBS)
    if(CPPL_ENABLE_TSAN)
        set(CPPL_TEST_JOBS 1)
    elseif(CPPL_ENABLE_ASAN)
        set(CPPL_TEST_JOBS 3)
    else()
        set(CPPL_TEST_JOBS 4)
    endif()
endif()

# CTest resource allocation (ctest --resource-spec-file): under ThreadSanitizer
# each test claims the 9 GB one compile of the largest fixtures may take, of the
# memory the spec file offers, and ctest runs as many at once as it holds. The
# spec offers three quarters of the machine's memory and leaves the rest to the
# system; -DCPPL_TEST_MEMORY_GB=<n> sets it.
cmake_host_system_information(RESULT cppl_physical_mib QUERY TOTAL_PHYSICAL_MEMORY)
math(EXPR cppl_test_memory_default "${cppl_physical_mib} * 3 / 4 / 1024")
set(CPPL_TEST_MEMORY_GB "${cppl_test_memory_default}" CACHE STRING "GB of memory the tests may use at once")
file(WRITE "${CMAKE_BINARY_DIR}/test-resources.json"
    "{\"version\": {\"major\": 1, \"minor\": 0}, \"local\": [{\"memory\": [{\"id\": \"0\", \"slots\": ${CPPL_TEST_MEMORY_GB}}]}]}\n")

# cppl_claim_test_memory(): every test of the calling directory claims its memory.
function(cppl_claim_test_memory)
    if(CPPL_ENABLE_TSAN)
        get_property(tests DIRECTORY PROPERTY TESTS)
        foreach(test IN LISTS tests)
            set_property(TEST ${test} PROPERTY RESOURCE_GROUPS "memory:9")
        endforeach()
    endif()
endfunction()

# cppl_shorten_allocation_stacks(): under AddressSanitizer every allocation
# records the stack it was made from, 30 frames unless told otherwise, and the
# compiler allocates so often that this is a third of a compile. The tests of the
# calling directory record four. Nothing is detected less: the faulting access is
# still reported with its whole stack.
function(cppl_shorten_allocation_stacks)
    if(CPPL_ENABLE_ASAN)
        get_property(tests DIRECTORY PROPERTY TESTS)
        foreach(test IN LISTS tests)
            set_property(TEST ${test} APPEND PROPERTY ENVIRONMENT "ASAN_OPTIONS=malloc_context_size=4")
            set_property(TEST ${test} APPEND PROPERTY ENVIRONMENT "CPPL_SANITIZER_STACK=1")
        endforeach()
    endif()
endfunction()

# cppl_test_cases(<test> <script>): the test runs CPPL_TEST_JOBS cases at once
# if its script runs cases side by side.
function(cppl_test_cases name script)
    file(READ "${script}" text)
    string(FIND "${text}" "support/parallel.sh" sourced)
    if(sourced GREATER -1)
        set_property(TEST ${name} PROPERTY PROCESSORS ${CPPL_TEST_JOBS})
        set_property(TEST ${name} APPEND PROPERTY ENVIRONMENT "CPPL_TEST_JOBS=${CPPL_TEST_JOBS}")
    endif()
endfunction()

# The prefix a test command that is not itself a bash script runs under. Windows
# has no limit the wrapper could set, so such a test runs there directly; a bash
# script test is wrapped everywhere, since bash is already required for it.
if(WIN32)
    set(CPPL_BOUNDED_PREFIX)
else()
    set(CPPL_BOUNDED_PREFIX bash "${CPPL_BOUNDED}")
endif()

# ThreadSanitizer can find a race only where threads run, so `make tsan` runs
# the tests labelled `threads`: those whose sources start threads or use the
# language server, whose transport and workspace index start them. The label is
# read when CMake configures; a source that comes to start threads needs one.
function(cppl_label_threaded test)
    foreach(source IN LISTS ARGN)
        cmake_path(ABSOLUTE_PATH source BASE_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}" OUTPUT_VARIABLE path)
        file(READ "${path}" text)
        if(text MATCHES "std::(j?thread|async)|condition_variable|for_each_index|cppl/lsp/")
            set_property(TEST ${test} APPEND PROPERTY LABELS threads)
            return()
        endif()
    endforeach()
endfunction()

option(CPPL_BUILD_GPU_TESTS "Build supplementary developer GPU differential tests" OFF)
if(CPPL_BUILD_GPU_TESTS)
    add_subdirectory(gpu)
endif()

function(cppl_add_unit_test name)
    add_executable(${name} ${ARGN})
    target_link_libraries(${name} PRIVATE cppl_testing cppl_project_options)
    add_test(NAME ${name} COMMAND ${CPPL_BOUNDED_PREFIX} $<TARGET_FILE:${name}>)

    cppl_test_tier(${name} tier)
    set_tests_properties(${name} PROPERTIES
        LABELS "${tier}"
        TIMEOUT ${CPPL_TEST_TIMEOUT})
    cppl_label_threaded(${name} ${ARGN})
endfunction()

cppl_add_unit_test(kernel_value_model_test kernel/value_model_test.cpp)
target_link_libraries(kernel_value_model_test PRIVATE cppl_kernel)

cppl_add_unit_test(kernel_platform_premises_test kernel/platform_premises_test.cpp)
target_link_libraries(kernel_platform_premises_test PRIVATE cppl_kernel)

cppl_add_unit_test(kernel_check_test kernel/check_test.cpp kernel/check_test_quantifiers.cpp
                   kernel/check_test_implication.cpp kernel/check_test_transport.cpp kernel/check_test_connectives.cpp)
target_link_libraries(kernel_check_test PRIVATE cppl_kernel)

cppl_add_unit_test(kernel_malformed_test kernel/malformed_test.cpp)
target_link_libraries(kernel_malformed_test PRIVATE cppl_kernel)

cppl_add_unit_test(kernel_substitution_property_test kernel/substitution_property_test.cpp)
target_link_libraries(kernel_substitution_property_test PRIVATE cppl_kernel)

cppl_add_unit_test(kernel_definitions_test kernel/definitions_test.cpp)
target_link_libraries(kernel_definitions_test PRIVATE cppl_kernel_derived)
cppl_add_unit_test(kernel_definition_allocation_test kernel/definition_allocation_test.cpp)
target_link_libraries(kernel_definition_allocation_test PRIVATE cppl_kernel_derived)

cppl_add_unit_test(kernel_evidence_regression_test kernel/evidence_regression_test.cpp)
target_link_libraries(kernel_evidence_regression_test PRIVATE cppl_kernel)

cppl_add_unit_test(kernel_proof_fuzz_test kernel/proof_fuzz_test.cpp)
target_link_libraries(kernel_proof_fuzz_test PRIVATE cppl_kernel)

cppl_add_unit_test(kernel_paths_test kernel/paths_test.cpp)
target_link_libraries(kernel_paths_test PRIVATE cppl_kernel)

cppl_add_unit_test(kernel_arithmetic_test kernel/arithmetic_test.cpp)
target_link_libraries(kernel_arithmetic_test PRIVATE cppl_kernel)
cppl_add_unit_test(kernel_arithmetic_prefix_test kernel/arithmetic_prefix_test.cpp)
target_link_libraries(kernel_arithmetic_prefix_test PRIVATE cppl_kernel_derived cppl_kernel_testing)
target_include_directories(kernel_arithmetic_prefix_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../kernel/derived)

# The edge table of the kernel's normalization, which tools/formal/check.sh
# also proves of the Coq model (docs/KERNEL.md 17).
cppl_add_unit_test(kernel_normalization_edges_test kernel/normalization_edges_test.cpp)
target_link_libraries(kernel_normalization_edges_test PRIVATE cppl_kernel)
target_compile_definitions(kernel_normalization_edges_test PRIVATE
    CPPL_NORMALIZATION_EDGES="${CMAKE_CURRENT_SOURCE_DIR}/kernel/normalization_edges.tsv")
cppl_add_unit_test(kernel_translation_edges_test kernel/translation_edges_test.cpp)
target_link_libraries(kernel_translation_edges_test PRIVATE cppl_kernel)
target_compile_definitions(kernel_translation_edges_test PRIVATE
    CPPL_TRANSLATION_EDGES="${CMAKE_CURRENT_SOURCE_DIR}/kernel/translation_edges.tsv")
cppl_add_unit_test(kernel_check_edges_test kernel/check_edges_test.cpp)
target_link_libraries(kernel_check_edges_test PRIVATE cppl_kernel)
target_compile_definitions(kernel_check_edges_test PRIVATE
    CPPL_CHECK_EDGES="${CMAKE_CURRENT_SOURCE_DIR}/kernel/check_edges.tsv")

# The float vectors of formal/rocq/FloatExamples.v, and the evaluation against
# the host's IEEE 754 hardware (RFC 0030).
cppl_add_unit_test(kernel_float_edges_test kernel/float_edges_test.cpp)
target_link_libraries(kernel_float_edges_test PRIVATE cppl_kernel)
target_compile_definitions(kernel_float_edges_test PRIVATE
    CPPL_FLOAT_EDGES="${CMAKE_CURRENT_SOURCE_DIR}/kernel/float_edges.tsv")
cppl_add_unit_test(kernel_float_differential_test kernel/float_differential_test.cpp)
# host_float.hpp is self-contained. Linking the generator here would rebuild
# the automation, elaboration and Clang libraries for this kernel-only test.
target_include_directories(kernel_float_differential_test PRIVATE support/kernel/include)
target_link_libraries(kernel_float_differential_test PRIVATE cppl_kernel)
cppl_add_unit_test(kernel_float_test kernel/float_test.cpp)
target_link_libraries(kernel_float_test PRIVATE cppl_kernel)
cppl_add_unit_test(kernel_int_facts_test kernel/int_facts_test.cpp)
target_link_libraries(kernel_int_facts_test PRIVATE cppl_kernel)

cppl_add_unit_test(kernel_definedness_test kernel/definedness_test.cpp)
target_link_libraries(kernel_definedness_test PRIVATE cppl_kernel)

# One selection drives both the incremental build and CTest. Retain the
# original registrations, labels and full case counts in every tier.
set(arithmetic_tests
    kernel_arithmetic_test kernel_definedness_test kernel_int_facts_test
    kernel_float_test kernel_float_edges_test kernel_float_differential_test
    kernel_normalization_edges_test kernel_translation_edges_test
    kernel_substitution_property_test)
add_custom_target(cppl_arithmetic_tests DEPENDS ${arithmetic_tests})
set_property(TEST ${arithmetic_tests} APPEND PROPERTY LABELS arithmetic)

cppl_add_unit_test(kernel_adversarial_test kernel/adversarial_kernel_test.cpp kernel/adversarial_kernel_test_structure.cpp
                   kernel/adversarial_kernel_test_falsity.cpp)
target_link_libraries(kernel_adversarial_test PRIVATE cppl_kernel)

cppl_add_unit_test(kernel_induction_test kernel/induction_test.cpp)
target_link_libraries(kernel_induction_test PRIVATE cppl_kernel)
cppl_add_unit_test(kernel_existential_test kernel/existential_test.cpp)
target_link_libraries(kernel_existential_test PRIVATE cppl_kernel)
cppl_add_unit_test(kernel_integer_domain_test kernel/integer_domain_test.cpp)
target_link_libraries(kernel_integer_domain_test PRIVATE cppl_kernel)

# check and Context::define visit their arguments before they read them (RFC
# 0069): an object with a gap is refused; one nested deeper than a stack holds
# calls is visited from vectors, on threads whose stacks the test chooses; and
# a refused request of those vectors leaves nothing behind.
cppl_add_unit_test(kernel_incomplete_values_test kernel/incomplete_values_test.cpp)
target_link_libraries(kernel_incomplete_values_test PRIVATE cppl_kernel)
find_package(Threads REQUIRED)
cppl_add_unit_test(kernel_nested_values_test kernel/nested_values_test.cpp)
target_link_libraries(kernel_nested_values_test PRIVATE cppl_kernel Threads::Threads)
# The objects of that test are nested 300000 deep. Under AddressSanitizer a
# build that looks for uses of a frame after its function returned (the default
# on Linux) pays for every call, and objects of that nesting take millions of
# calls to build and to end: 232 s where 2 s do, 94 parts in 100 of them spent
# building and destroying the test's own input and the rest in the visit of
# the kernel, which is slowed alike and recurses nowhere. That one search is
# switched off for this test alone; every other check of the sanitizer stays.
if(CPPL_ENABLE_ASAN)
    set_property(TEST kernel_nested_values_test APPEND PROPERTY ENVIRONMENT_MODIFICATION
                 "ASAN_OPTIONS=string_append::detect_stack_use_after_return=0")
endif()
# ThreadSanitizer does not carry a recursion that deep: the destructors of the
# test's own input, one call inside the other for each level, kill the run from
# a nesting between 30000 and 60000 on, after the visit of the kernel returned.
# The test shares nothing between its threads, so it is not run under it.
if(CPPL_ENABLE_TSAN)
    set_property(TEST kernel_nested_values_test PROPERTY DISABLED TRUE)
endif()
cppl_add_unit_test(kernel_guard_allocation_test kernel/guard_allocation_test.cpp)
target_link_libraries(kernel_guard_allocation_test PRIVATE cppl_kernel)

# Whatever the kernel accepts is true in an independent finite model.
cppl_add_unit_test(kernel_model_oracle_test kernel/model_oracle_test.cpp)
target_link_libraries(kernel_model_oracle_test PRIVATE cppl_kernel cppl_kernel_testing)

# The compositions proof statements elaborate to, accepted exactly when their
# parts are (formal/rocq/Derived.v), over the same generated derivations.
cppl_add_unit_test(kernel_derived_rules_test kernel/derived_rules_test.cpp)
target_link_libraries(kernel_derived_rules_test PRIVATE cppl_kernel cppl_kernel_testing)

# Each limit of docs/KERNEL.md 14 at its amount and one past it, and none of them
# ever a reason to accept.
cppl_add_unit_test(kernel_limits_test kernel/limits_test.cpp)
target_link_libraries(kernel_limits_test PRIVATE cppl_kernel cppl_kernel_testing)
if(CPPL_ENABLE_ASAN AND CMAKE_SYSTEM_NAME STREQUAL "Linux" AND CMAKE_SYSTEM_PROCESSOR MATCHES "^(aarch64|arm64)$")
    # With ASan on Linux arm64, the recursive checker needs more than
    # 8 MiB for the 512-level internal limit. The public document boundary
    # (unit_evidence_test) still runs with the default process stack.
    set_property(TEST kernel_limits_test APPEND PROPERTY ENVIRONMENT "CPPL_ASAN_DEPTH_TEST=1")
endif()

cppl_add_unit_test(unit_digest_test unit/digest_test.cpp)
target_link_libraries(unit_digest_test PRIVATE cppl_source)

cppl_add_unit_test(unit_interface_test unit/interface_test.cpp)
target_link_libraries(unit_interface_test PRIVATE cppl_artifact)
cppl_add_unit_test(unit_interface_safety_test unit/interface_safety_test.cpp)
target_link_libraries(unit_interface_safety_test PRIVATE cppl_artifact)
# Which laws an interface records, and what is said of those that it leaves out
# (SPEC.md SCHEMA-100).
cppl_add_unit_test(unit_law_exchange_test unit/law_exchange_test.cpp)
target_include_directories(unit_law_exchange_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/driver/src)
target_link_libraries(unit_law_exchange_test PRIVATE cppl_driver cppl_obligations cppl_artifact cppl_diagnostics)

# Proof evidence: the format, its strict reader, and the recheck that puts every
# proof to the kernel (TRUST.md "Independent rechecking").
cppl_add_unit_test(unit_evidence_test unit/evidence_test.cpp)
target_sources(unit_evidence_test PRIVATE unit/evidence_test_typed.cpp unit/evidence_test_symbolic.cpp
                                           unit/evidence_test_proofs.cpp unit/evidence_test_laws.cpp
                                           unit/evidence_test_terminal.cpp unit/evidence_test_witnesses.cpp
                                           unit/evidence_test_reads.cpp unit/evidence_test_equations.cpp)
target_link_libraries(unit_evidence_test PRIVATE cppl_artifact cppl_kernel_derived)

# Collection terms: what the reader of typed Laws computes from one and what it
# refuses (SPEC.md COLLTERM-001 to COLLTERM-012, RFC 0068).
cppl_add_unit_test(unit_collection_terms_test unit/evidence_test_collection_terms.cpp
                   unit/evidence_test_collection_terms_adversarial.cpp)
target_link_libraries(unit_collection_terms_test PRIVATE cppl_artifact)

# The resource certificate's text, and its check against the evidence it binds
# as cppl-recheck checks it (SPEC.md MEM-021, TRUST.md 15.1).
cppl_add_unit_test(unit_certificate_text_test unit/certificate_text_test.cpp)
target_link_libraries(unit_certificate_text_test PRIVATE cppl_artifact cppl_resource cppl_resource_models)

cppl_add_unit_test(unit_resource_state_test unit/resource_state_test.cpp)
target_link_libraries(unit_resource_state_test PRIVATE cppl_resource)

cppl_add_unit_test(unit_resource_contract_test unit/resource_contract_test.cpp)
target_link_libraries(unit_resource_contract_test PRIVATE cppl_resource)

cppl_add_unit_test(unit_resource_program_test unit/resource_program_test.cpp
    unit/resource_program_test_refusals.cpp)
target_link_libraries(unit_resource_program_test PRIVATE cppl_analysis cppl_resource cppl_diagnostics)

cppl_add_unit_test(unit_resource_certificate_test unit/resource_certificate_test.cpp)
target_link_libraries(unit_resource_certificate_test PRIVATE cppl_analysis cppl_obligations cppl_resource
    cppl_diagnostics)

# Local arrays, subscripts and pointer arithmetic, certified with every cited
# bound put to the kernel (SPEC.md MEM-057).
cppl_add_unit_test(unit_resource_arrays_test unit/resource_arrays_test.cpp)
target_link_libraries(unit_resource_arrays_test PRIVATE cppl_analysis cppl_automation cppl_obligations
    cppl_resource cppl_kernel cppl_diagnostics)

# Dynamic storage: `new` and `delete` of scalars, null tests and the exits by
# an exception they add, certified and refused (SPEC.md MEM-056).
cppl_add_unit_test(unit_resource_dynamic_test unit/resource_dynamic_test.cpp)
target_link_libraries(unit_resource_dynamic_test PRIVATE cppl_analysis cppl_obligations cppl_resource
    cppl_diagnostics)

# Arrays of dynamic storage duration: `new T[N]` and `delete[]`, certified and
# refused (SPEC.md MEM-064).
cppl_add_unit_test(unit_resource_dynamic_arrays_test unit/resource_dynamic_arrays_test.cpp)
target_link_libraries(unit_resource_dynamic_arrays_test PRIVATE cppl_analysis cppl_automation cppl_obligations
    cppl_resource cppl_kernel cppl_diagnostics)

# Calls between functions of one unit, certified in one document, and the
# compile's gate over them (SPEC.md MEM-019, MEM-058).
cppl_add_unit_test(unit_resource_calls_test unit/resource_calls_test.cpp)
target_include_directories(unit_resource_calls_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/driver/src)
target_link_libraries(unit_resource_calls_test PRIVATE cppl_driver cppl_analysis cppl_obligations cppl_resource
    cppl_diagnostics)

# What the lowering and the gate must not step over: `&` of an indirection,
# allocation functions a header defines, functions reserved to the
# implementation, and the isolation of the function at fault (SPEC.md MEM-052,
# MEM-055 to MEM-058).
cppl_add_unit_test(unit_resource_hardening_test unit/resource_hardening_test.cpp)
target_include_directories(unit_resource_hardening_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/driver/src)
target_link_libraries(unit_resource_hardening_test PRIVATE cppl_driver cppl_analysis cppl_obligations cppl_resource
    cppl_diagnostics)
target_compile_definitions(unit_resource_hardening_test PRIVATE
    CPPL_TEST_SYSTEM_HEADERS="${CMAKE_CURRENT_SOURCE_DIR}/fixtures/memory_safety/system")

# These tests parse <new> directly with libclang, without running the
# driver that supplies the SDK and the matching Clang builtin headers.
if(APPLE)
    execute_process(COMMAND "${CPPL_DEFAULT_CLANG}" -print-resource-dir
        OUTPUT_VARIABLE cppl_test_resource_dir OUTPUT_STRIP_TRAILING_WHITESPACE
        COMMAND_ERROR_IS_FATAL ANY)
    foreach(target IN ITEMS unit_resource_dynamic_test unit_resource_dynamic_arrays_test
                            unit_resource_hardening_test)
        target_compile_definitions(${target} PRIVATE
            CPPL_TEST_SYSROOT="${CPPL_CLANG_TIDY_SYSROOT}"
            CPPL_TEST_RESOURCE_DIR="${cppl_test_resource_dir}")
    endforeach()
endif()

# Functions declared noreturn, defined or called: functions, member functions,
# constructors and destructors, by the lowering and by the admission of the
# erased runtime unit (SPEC.md MEM-052, MEM-058).
cppl_add_unit_test(unit_resource_noreturn_test unit/resource_noreturn_test.cpp)
target_include_directories(unit_resource_noreturn_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../clang/src)
target_link_libraries(unit_resource_noreturn_test PRIVATE cppl_clang cppl_obligations cppl_automation cppl_resource
    cppl_kernel LibClang::LibClang)

# The operands the bridge reads of a construct beside which libclang lists what
# its type, its qualifier or its template arguments hold (SPEC.md EXPR-031).
cppl_add_unit_test(unit_written_operands_test unit/written_operands_test.cpp)
target_include_directories(unit_written_operands_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../clang/src)
target_link_libraries(unit_written_operands_test PRIVATE cppl_clang cppl_obligations cppl_automation cppl_resource
    cppl_kernel LibClang::LibClang)

# What the bridge reads of a type through the spelling it is written with
# (SPEC.md REFINE-004, REFINE-064).
cppl_add_unit_test(unit_written_types_test unit/written_types_test.cpp)
target_include_directories(unit_written_types_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../clang/src)
target_link_libraries(unit_written_types_test PRIVATE cppl_clang cppl_obligations cppl_automation cppl_resource
    cppl_kernel LibClang::LibClang)

# Pointer parameters and resource contracts: the lowering given each
# function's summary by USR, certified in one document (SPEC.md MEM-059).
cppl_add_unit_test(unit_resource_contract_calls_test unit/resource_contract_calls_test.cpp)
target_include_directories(unit_resource_contract_calls_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../clang/src
    ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/driver/src)
target_link_libraries(unit_resource_contract_calls_test PRIVATE cppl_driver cppl_clang cppl_obligations cppl_automation
    cppl_resource LibClang::LibClang)

# The summary a compile derives of a function's resource contract, where the
# function is declared verified before it is defined or more than once
# (SPEC.md MEM-059, TU-003).
cppl_add_unit_test(unit_resource_contracts_derive_test unit/resource_contracts_derive_test.cpp)
target_include_directories(unit_resource_contracts_derive_test PRIVATE
    ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/driver/src)
target_link_libraries(unit_resource_contracts_derive_test PRIVATE cppl_driver cppl_clang cppl_resource cppl_kernel)

# Loops: the head's state each back edge must reach, certified and refused
# (SPEC.md MEM-060, MEM-061).
cppl_add_unit_test(unit_resource_loops_test unit/resource_loops_test.cpp)
target_link_libraries(unit_resource_loops_test PRIVATE cppl_analysis cppl_automation cppl_obligations cppl_resource
    cppl_kernel cppl_diagnostics)

# A loop that may begin another iteration, admitted only where the ordinary
# verification proved that each loop statement of the definition ends, and
# what that verification establishes (SPEC.md MEM-060).
cppl_add_unit_test(unit_resource_termination_test unit/resource_termination_test.cpp)
target_include_directories(unit_resource_termination_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../clang/src)
target_link_libraries(unit_resource_termination_test PRIVATE cppl_clang cppl_obligations cppl_automation cppl_resource
    cppl_kernel LibClang::LibClang)
cppl_add_unit_test(unit_termination_evidence_test unit/termination_evidence_test.cpp)
target_include_directories(unit_termination_evidence_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/driver/src)
target_link_libraries(unit_termination_evidence_test PRIVATE cppl_driver cppl_clang cppl_obligations cppl_kernel)

# The contents of a version: reads of one unchanged object are equal and a
# value written is the value read, certified and refused (SPEC.md MEM-062).
cppl_add_unit_test(unit_resource_contents_test unit/resource_contents_test.cpp)
target_link_libraries(unit_resource_contents_test PRIVATE cppl_analysis cppl_artifact cppl_automation
    cppl_obligations cppl_resource cppl_kernel cppl_diagnostics)

# The definedness of the values a body computes: each condition C++ places on
# an operation required by the program and proven by the kernel, covered by the
# gate and refused by name (SPEC.md MEM-063).
cppl_add_unit_test(unit_resource_definedness_test unit/resource_definedness_test.cpp)
target_include_directories(unit_resource_definedness_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/driver/src)
target_link_libraries(unit_resource_definedness_test PRIVATE cppl_driver cppl_analysis cppl_automation
    cppl_obligations cppl_resource cppl_kernel cppl_diagnostics)

# Loop value invariants: the contents where routes meet named, the facts every
# route entails kept at a loop's head, counted loops over arrays checked and
# their twins refused naming the loop (SPEC.md MEM-061, MEM-062).
cppl_add_unit_test(unit_resource_invariants_test unit/resource_invariants_test.cpp)
target_include_directories(unit_resource_invariants_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/driver/src)
target_link_libraries(unit_resource_invariants_test PRIVATE cppl_driver cppl_analysis cppl_automation
    cppl_obligations cppl_resource cppl_kernel cppl_diagnostics)

# Arrays a counted loop initializes as its counter advances: the head's runs
# bounded by the counter, every element below the bound initialized after the
# loop, and the twins refused by the checker (SPEC.md MEM-057, MEM-061).
cppl_add_unit_test(unit_resource_advances_test unit/resource_advances_test.cpp)
target_include_directories(unit_resource_advances_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/driver/src)
target_link_libraries(unit_resource_advances_test PRIVATE cppl_driver cppl_analysis cppl_automation
    cppl_obligations cppl_resource cppl_kernel cppl_diagnostics)

# Loop heads keep the preconditions a contract grants, certified and refused
# (SPEC.md MEM-020, MEM-059, MEM-061, MEM-065, MEM-069).
cppl_add_unit_test(unit_resource_loop_heads_test unit/resource_loop_heads_test.cpp)
target_include_directories(unit_resource_loop_heads_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../clang/src
    ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/driver/src)
target_link_libraries(unit_resource_loop_heads_test PRIVATE cppl_driver cppl_clang cppl_obligations
    cppl_automation cppl_resource cppl_kernel LibClang::LibClang)

# Scoped object lifetimes: destruction at every scope exit in reverse order,
# and what the lowering does not model refused by name (SPEC.md MEM-056,
# MEM-066, MEM-067, MEM-068).
cppl_add_unit_test(unit_resource_lifetimes_test unit/resource_lifetimes_test.cpp)
target_include_directories(unit_resource_lifetimes_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../clang/src)
target_link_libraries(unit_resource_lifetimes_test PRIVATE cppl_clang cppl_obligations cppl_automation cppl_resource
    cppl_kernel LibClang::LibClang)

# Objects of trivial class type: one region of their scalar members, certified
# and refused (SPEC.md MEM-066).
cppl_add_unit_test(unit_resource_objects_test unit/resource_objects_test.cpp)
target_include_directories(unit_resource_objects_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../clang/src)
target_link_libraries(unit_resource_objects_test PRIVATE cppl_clang cppl_obligations cppl_automation cppl_resource
    cppl_kernel LibClang::LibClang)

# Constructors and destructors: functions of their own whose summaries the
# lowering derives, certified and refused (SPEC.md MEM-067, MEM-068).
cppl_add_unit_test(unit_resource_destructors_test unit/resource_destructors_test.cpp)
target_include_directories(unit_resource_destructors_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../clang/src)
target_link_libraries(unit_resource_destructors_test PRIVATE cppl_clang cppl_obligations cppl_automation
    cppl_resource cppl_kernel LibClang::LibClang)

# Member functions, and the compile's gate over the summaries of a unit's
# constructors, destructors and member functions (SPEC.md MEM-065, MEM-067).
cppl_add_unit_test(unit_resource_member_functions_test unit/resource_member_functions_test.cpp)
target_include_directories(unit_resource_member_functions_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../clang/src
    ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/driver/src)
target_link_libraries(unit_resource_member_functions_test PRIVATE cppl_driver cppl_clang cppl_obligations
    cppl_automation cppl_resource cppl_kernel LibClang::LibClang)

# Reference parameters, their callers, and the compile's gate over their
# summaries (SPEC.md MEM-069).
cppl_add_unit_test(unit_resource_references_test unit/resource_references_test.cpp)
target_include_directories(unit_resource_references_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../clang/src
    ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/driver/src)
target_link_libraries(unit_resource_references_test PRIVATE cppl_driver cppl_clang cppl_obligations
    cppl_automation cppl_resource cppl_kernel LibClang::LibClang)

cppl_add_unit_test(unit_resource_terms_test unit/resource_terms_test.cpp)
target_link_libraries(unit_resource_terms_test PRIVATE cppl_resource)

# The independent resource certificate checker (TRUST.md 15.1, MSP-048).
cppl_add_unit_test(unit_resource_check_test unit/resource_check_test.cpp)
target_link_libraries(unit_resource_check_test PRIVATE cppl_resource)
cppl_add_unit_test(unit_resource_erasure_test unit/resource_erasure_test.cpp)
target_link_libraries(unit_resource_erasure_test PRIVATE cppl_resource)
cppl_add_unit_test(unit_resource_stored_test unit/resource_stored_test.cpp)
target_link_libraries(unit_resource_stored_test PRIVATE cppl_resource)
cppl_add_unit_test(unit_resource_stored_rules_test unit/resource_stored_rules_test.cpp)
target_link_libraries(unit_resource_stored_rules_test PRIVATE cppl_resource)
cppl_add_unit_test(unit_resource_stored_properties_test unit/resource_stored_properties_test.cpp)
target_link_libraries(unit_resource_stored_properties_test PRIVATE cppl_resource)

# Independent certificate mutation (RFC 0031 section 12, MSP-048): every
# single change to an accepted certificate is rejected.
cppl_add_unit_test(unit_certificate_mutation_test unit/certificate_mutation_test.cpp
    unit/certificate_mutation_cases.cpp unit/certificate_mutation_mutants.cpp unit/certificate_mutation_edges.cpp
    unit/certificate_mutation_text.cpp unit/certificate_mutation_contents.cpp
    unit/certificate_mutation_ghosts.cpp
    unit/certificate_mutation_definedness.cpp
    unit/certificate_mutation_invariants.cpp
    unit/certificate_mutation_advances.cpp
    unit/certificate_mutation_stored.cpp)
target_link_libraries(unit_certificate_mutation_test PRIVATE cppl_analysis cppl_artifact cppl_automation
    cppl_obligations cppl_resource cppl_resource_models cppl_kernel cppl_diagnostics)
# Split the exhaustive text sweep across bounded processes. Selecting the
# original test alone must still pull in every other part of the sweep.
set(certificate_parts 8)
if(CPPL_ENABLE_ASAN OR CPPL_ENABLE_UBSAN OR CPPL_ENABLE_TSAN)
    set(certificate_parts 32)
endif()
target_compile_definitions(unit_certificate_mutation_test PRIVATE CPPL_CERTIFICATE_PARTS=${certificate_parts})
math(EXPR certificate_mutation_limit "3 * ${CPPL_TEST_TIMEOUT}")
math(EXPR certificate_last "${certificate_parts} - 1")
foreach(part RANGE 0 ${certificate_last})
    set(test_name unit_certificate_mutation_test)
    if(part EQUAL 0)
        set_tests_properties(${test_name} PROPERTIES FIXTURES_REQUIRED certificate_text_parts)
    else()
        string(APPEND test_name "_part_${part}")
        add_test(NAME ${test_name} COMMAND ${CPPL_BOUNDED_PREFIX} $<TARGET_FILE:unit_certificate_mutation_test>)
        set_tests_properties(${test_name} PROPERTIES FIXTURES_SETUP certificate_text_parts LABELS unit)
    endif()
    set_tests_properties(${test_name} PROPERTIES TIMEOUT ${certificate_mutation_limit}
        ENVIRONMENT "CPPL_CERTIFICATE_PART=${part}")
endforeach()

# The standard-library models: the configuration each is bound to, and the
# table of what each operation does to memory (SPEC.md STDOBL-044 to 055).
cppl_add_unit_test(unit_resource_models_test unit/resource_models_test.cpp)
target_link_libraries(unit_resource_models_test PRIVATE cppl_resource_models)

# A resource contract's summary and a call's instantiation of it, as the
# obligations layer produces them (SPEC.md MEM-019, MEM-027 to MEM-033).
cppl_add_unit_test(unit_resource_lowering_test unit/resource_lowering_test.cpp)
target_link_libraries(unit_resource_lowering_test PRIVATE cppl_obligations cppl_resource)

# The asserted resource summaries built from the table, the identity that binds
# each, and the catalog the checker is given (SPEC.md STDOBL-056 to 062).
cppl_add_unit_test(unit_resource_summaries_test unit/resource_summaries_test.cpp)
target_link_libraries(unit_resource_summaries_test PRIVATE cppl_resource_models)

# RFC 0031 6.2 and 6.5, and each operation that invalidates what a model gives
# out, put to the resource checker through the models' summaries and catalog.
cppl_add_unit_test(unit_resource_library_check_test unit/resource_library_check_test.cpp)
target_link_libraries(unit_resource_library_check_test PRIVATE cppl_resource_models cppl_resource)

# The proof-search cache: keys, entries, invalidation, and that whatever a cache
# recalls is put to the kernel for the goal asked (TRUST.md 32.4).
cppl_add_unit_test(unit_proof_cache_test unit/proof_cache_test.cpp unit/proof_cache_invalidation_test.cpp)
target_link_libraries(unit_proof_cache_test PRIVATE cppl_automation cppl_artifact cppl_elaboration)

cppl_add_unit_test(unit_cross_unit_contracts_test unit/cross_unit_contracts_test.cpp)
target_link_libraries(unit_cross_unit_contracts_test PRIVATE cppl_automation cppl_artifact)

# The crash report has to survive the fault it reports, a stack overflow
# included, so it is exercised in a child process that really overflows.
cppl_add_unit_test(unit_crash_report_test unit/crash_report_test.cpp)
target_link_libraries(unit_crash_report_test PRIVATE cppl_driver)

cppl_add_unit_test(unit_lexer_test unit/lexer_test.cpp)
target_link_libraries(unit_lexer_test PRIVATE cppl_frontend)

cppl_add_unit_test(unit_words_test unit/words_test.cpp)
target_link_libraries(unit_words_test PRIVATE cppl_frontend)
target_compile_definitions(unit_words_test PRIVATE
    CPPL_TEST_SPEC="${PROJECT_SOURCE_DIR}/docs/SPEC.md")

cppl_add_unit_test(unit_recognizer_test unit/recognizer_test.cpp unit/recognizer_test_proofs.cpp
                   unit/recognizer_test_contracts.cpp unit/recognizer_test_declarators.cpp
                   unit/recognizer_test_claims.cpp unit/recognizer_test_unsafe.cpp)
target_link_libraries(unit_recognizer_test PRIVATE cppl_frontend cppl_diagnostics)

# Objective-C's own `@` and containers in an Objective-C++ unit, and C++
# units read as before (RFC 0032 CLI-004, CLI-007).
cppl_add_unit_test(unit_objective_cpp_recognition_test unit/objective_cpp_recognition_test.cpp)
target_link_libraries(unit_objective_cpp_recognition_test PRIVATE cppl_frontend cppl_diagnostics)

cppl_add_unit_test(unit_draft_recognition_test unit/draft_recognition_test.cpp)
target_link_libraries(unit_draft_recognition_test PRIVATE cppl_frontend cppl_diagnostics)

cppl_add_unit_test(unit_draft_authority_test unit/draft_authority_test.cpp)
target_link_libraries(unit_draft_authority_test PRIVATE cppl_frontend cppl_elaboration cppl_diagnostics)

# A verified function's probes restate its parameters without their default
# arguments, and a clause is read only from a probe that does (SPEC.md R.16).
cppl_add_unit_test(unit_default_arguments_test unit/default_arguments_test.cpp)
target_link_libraries(unit_default_arguments_test PRIVATE cppl_frontend cppl_elaboration cppl_diagnostics)

# A declaration of another file stands at an offset of that file, which names
# nothing the unit's own text has at the same offset (SPEC.md REFINEOBL-001,
# TEMPLATE-001).
cppl_add_unit_test(unit_imported_offsets_test unit/imported_offsets_test.cpp)
target_link_libraries(unit_imported_offsets_test PRIVATE cppl_clang)

# The bridge reads a call of `__builtin_expect` only where Clang finds its
# second argument a constant expression at its own place (SPEC.md ARITH-019).
cppl_add_unit_test(unit_expectations_test unit/expectations_test.cpp)
target_link_libraries(unit_expectations_test PRIVATE cppl_clang)

cppl_add_unit_test(unit_abi_snapshot_test unit/abi_snapshot_test.cpp)
target_link_libraries(unit_abi_snapshot_test PRIVATE cppl_clang)

# Two declarations Clang gives one USR are named apart by the bridge, and the
# scan of the erased runtime finds each by the symbol it is linked as (SPEC.md
# TEMPLATE-003, DECLCOVER-016, BIND-001).
cppl_add_unit_test(unit_declaration_names_test unit/declaration_names_test.cpp)
target_link_libraries(unit_declaration_names_test PRIVATE cppl_clang)

# The symbols the compiler takes for the library's or its own, compared with the
# tables of the LLVM the analysis links (SPEC.md DECLCOVER-031, MEM-052).
cppl_add_unit_test(unit_library_symbols_test unit/library_symbols_test.cpp)
target_link_libraries(unit_library_symbols_test PRIVATE cppl_clang)
get_target_property(cppl_llvm_include LibClang::LibClang INTERFACE_INCLUDE_DIRECTORIES)
target_compile_definitions(unit_library_symbols_test PRIVATE "CPPL_LLVM_INCLUDE=\"${cppl_llvm_include}\"")

# An explicit specialization is a function the program writes, verified where
# it is marked and ordinary where it is not, and never an instantiation of the
# template it specializes (SPEC.md TEMPLATE-003, DECLCOVER-027).
cppl_add_unit_test(unit_specialization_kinds_test unit/specialization_kinds_test.cpp)
target_link_libraries(unit_specialization_kinds_test PRIVATE cppl_clang)

cppl_add_unit_test(unit_projection_test unit/projection_test.cpp unit/projection_test_erasure.cpp)
target_link_libraries(unit_projection_test PRIVATE cppl_frontend cppl_erasure cppl_diagnostics)
target_compile_definitions(unit_projection_test PRIVATE
    CPPL_TEST_FIXTURES_DIR="${CMAKE_CURRENT_SOURCE_DIR}/fixtures")

# Shared-header erasure from readings written out by hand (SPEC.md TU-005 to
# TU-010); e2e/erased_headers.sh has Clang make them.
cppl_add_unit_test(unit_header_erasure_test unit/header_erasure_test.cpp)
target_link_libraries(unit_header_erasure_test PRIVATE cppl_erasure cppl_diagnostics)

# The resource specification intrinsics' recognition, in the memory safety
# profile and in contract clauses only (SPEC.md MEM-024 to MEM-031).
cppl_add_unit_test(unit_resource_intrinsics_projection_test unit/resource_intrinsics_projection_test.cpp)
target_link_libraries(unit_resource_intrinsics_projection_test PRIVATE cppl_frontend cppl_diagnostics)

cppl_add_unit_test(unit_frontend_property_test unit/frontend_property_test.cpp)
target_link_libraries(unit_frontend_property_test PRIVATE cppl_frontend cppl_erasure cppl_diagnostics)

cppl_add_unit_test(unit_vir_test unit/vir_test.cpp)
target_link_libraries(unit_vir_test PRIVATE cppl_vir)

cppl_add_unit_test(unit_vir_archive_test unit/vir_archive_test.cpp)
target_link_libraries(unit_vir_archive_test PRIVATE cppl_vir_archive)

cppl_add_unit_test(unit_verdict_test unit/verdict_test.cpp)
target_link_libraries(unit_verdict_test PRIVATE cppl_kernel cppl_obligations)

cppl_add_unit_test(unit_trust_closure_test unit/trust_closure_test.cpp)
target_link_libraries(unit_trust_closure_test PRIVATE cppl_kernel cppl_obligations)

# The JSON trust report, read back by the language server's independent JSON
# reader.
cppl_add_unit_test(unit_trust_report_test unit/trust_report_test.cpp)
target_link_libraries(unit_trust_report_test PRIVATE cppl_driver cppl_json)

cppl_add_unit_test(unit_dependencies_test unit/dependencies_test.cpp)
target_link_libraries(unit_dependencies_test PRIVATE cppl_driver)

# A static library read member by member, in each archive format a native
# toolchain writes (SPEC.md BIND-002).
cppl_add_unit_test(unit_archive_test unit/archive_test.cpp)
target_link_libraries(unit_archive_test PRIVATE cppl_driver)

# Which argument of a command line is an option's value, as Clang's driver
# reads it.
cppl_add_unit_test(unit_driver_options_test unit/driver_options_test.cpp)
target_link_libraries(unit_driver_options_test PRIVATE cppl_driver)
# Which options the compile of a runtime program is given, and the analysis
# with it (COMPATIBILITY.md COMPAT-ARGS-001).
cppl_add_unit_test(unit_driver_arguments_test unit/driver_arguments_test.cpp)
target_link_libraries(unit_driver_arguments_test PRIVATE cppl_driver)
target_include_directories(unit_driver_arguments_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/driver/src)

cppl_add_unit_test(unit_math_schema_test unit/math_schema_test.cpp)
target_link_libraries(unit_math_schema_test PRIVATE cppl_driver)
cppl_add_unit_test(unit_math_parser_test unit/math_parser_test.cpp)
target_link_libraries(unit_math_parser_test PRIVATE cppl_driver)
cppl_add_unit_test(unit_connective_test unit/connective_test.cpp)
target_link_libraries(unit_connective_test PRIVATE cppl_frontend cppl_diagnostics)
cppl_add_unit_test(unit_math_domain_test unit/math_domain_test.cpp)
target_link_libraries(unit_math_domain_test PRIVATE cppl_artifact cppl_kernel_derived)
cppl_add_unit_test(unit_quotient_reader_test unit/quotient_reader_test.cpp)
target_link_libraries(unit_quotient_reader_test PRIVATE cppl_artifact cppl_kernel_derived)
# RFC 0031 workstream A: the memory safety profile's policy, domain and claim.
cppl_add_unit_test(unit_memory_safety_test unit/memory_safety_test.cpp)
target_link_libraries(unit_memory_safety_test PRIVATE cppl_driver)

# The language each input is read in, as Clang's driver selects it (RFC 0032
# CLI-001).
cppl_add_unit_test(unit_driver_languages_test unit/driver_languages_test.cpp)
target_link_libraries(unit_driver_languages_test PRIVATE cppl_driver)

cppl_add_unit_test(unit_contracts_test unit/contracts_test.cpp unit/contracts_test_paths.cpp)
target_link_libraries(unit_contracts_test PRIVATE cppl_automation)
# Composition's search budget carries its own contract, so the test states it
# directly rather than only through the compiles that happen to exercise it.
target_include_directories(unit_contracts_test PRIVATE
    ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/automation/src)

# Automation's compositions of kernel rules, built by the functions that build
# them and put to the kernel (formal/rocq/Derived.v).
cppl_add_unit_test(unit_automation_compositions_test unit/automation_compositions_test.cpp)
target_link_libraries(unit_automation_compositions_test PRIVATE cppl_automation cppl_kernel_testing)

# The counterexample search is a diagnostic aid with its own contract: what it
# reports is a real counterexample, and a goal that holds gets none.
cppl_add_unit_test(unit_counterexample_test unit/counterexample_test.cpp)
target_link_libraries(unit_counterexample_test PRIVATE cppl_automation)
target_include_directories(unit_counterexample_test PRIVATE
    ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/automation/src)

cppl_add_unit_test(unit_arithmetic_test unit/arithmetic_test.cpp unit/arithmetic_test_reasoning.cpp
                   unit/arithmetic_test_authority.cpp unit/arithmetic_test_obligations.cpp
                   unit/arithmetic_test_booleans.cpp unit/arithmetic_test_bitvectors.cpp)
target_link_libraries(unit_arithmetic_test PRIVATE cppl_automation cppl_kernel_derived)
target_include_directories(unit_arithmetic_test PRIVATE
    ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/automation/src)

cppl_add_unit_test(unit_smt_test unit/smt_test.cpp)
target_link_libraries(unit_smt_test PRIVATE cppl_automation cppl_kernel_derived)
target_include_directories(unit_smt_test PRIVATE
    ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/automation/src)

# The nonlinear automation's lemmas and their uses, each put to the kernel. The
# test builds lemmas directly, so it reads the automation's own header.
cppl_add_unit_test(unit_refutation_test unit/refutation_test.cpp)
target_link_libraries(unit_refutation_test PRIVATE cppl_refutation)

# The answers one goal's search keeps, and the values it finds a goal to fail
# at, read from the automation's own header.
cppl_add_unit_test(unit_refuter_test unit/refuter_test.cpp)
target_link_libraries(unit_refuter_test PRIVATE cppl_automation cppl_kernel_derived)
target_include_directories(unit_refuter_test PRIVATE
    ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/automation/src)

cppl_add_unit_test(unit_nonlinear_arithmetic_test unit/nonlinear_arithmetic_test.cpp)
target_link_libraries(unit_nonlinear_arithmetic_test PRIVATE cppl_automation cppl_kernel_derived)
target_include_directories(unit_nonlinear_arithmetic_test PRIVATE
    ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/automation/src)

cppl_add_unit_test(unit_table_cases_test unit/table_cases_test.cpp)
target_link_libraries(unit_table_cases_test PRIVATE cppl_automation)
target_include_directories(unit_table_cases_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/automation/src)

cppl_add_unit_test(unit_definedness_arithmetic_test unit/definedness_arithmetic_test.cpp)
target_link_libraries(unit_definedness_arithmetic_test PRIVATE cppl_automation)

# The shift and bitwise lowering against the host's operators. Its terms are
# built by the obligation layer's own lowering, so the test reads that header.
cppl_add_unit_test(unit_bit_operations_test unit/bit_operations_test.cpp)
target_link_libraries(unit_bit_operations_test PRIVATE cppl_obligations)
target_include_directories(unit_bit_operations_test PRIVATE
    ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/obligations/src)

cppl_add_unit_test(unit_readable_goal_test unit/readable_goal_test.cpp)
target_link_libraries(unit_readable_goal_test PRIVATE cppl_obligations)

cppl_add_unit_test(unit_bit_bounds_test unit/bit_bounds_test.cpp)
target_link_libraries(unit_bit_bounds_test PRIVATE cppl_automation cppl_obligations cppl_kernel_derived)
target_include_directories(unit_bit_bounds_test PRIVATE
    ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/automation/src
    ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/obligations/src)

cppl_add_unit_test(unit_formal_equality_test unit/formal_equality_test.cpp)
target_link_libraries(unit_formal_equality_test PRIVATE cppl_automation)

cppl_add_unit_test(unit_pure_definitions_test unit/pure_definitions_test.cpp)
target_link_libraries(unit_pure_definitions_test PRIVATE cppl_elaboration)
target_include_directories(unit_pure_definitions_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/elaboration/src)

cppl_add_unit_test(unit_quantified_propositions_test unit/quantified_propositions_test.cpp)
target_link_libraries(unit_quantified_propositions_test PRIVATE cppl_automation)

cppl_add_unit_test(unit_collection_membership_test unit/collection_membership_test.cpp)
target_link_libraries(unit_collection_membership_test PRIVATE cppl_obligations)
target_include_directories(unit_collection_membership_test PRIVATE
    ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/obligations/src)

# The generic case engine, then one suite per provider for its state model.
cppl_add_unit_test(unit_decomposition_test unit/decomposition_test.cpp)
target_link_libraries(unit_decomposition_test PRIVATE cppl_obligations)

cppl_add_unit_test(unit_contradiction_test unit/contradiction_test.cpp)
target_link_libraries(unit_contradiction_test PRIVATE cppl_automation)

cppl_add_unit_test(unit_scoped_enum_provider_test unit/scoped_enum_provider_test.cpp)
target_link_libraries(unit_scoped_enum_provider_test PRIVATE cppl_decomposition)

# cppl-lsp: the language server library, exercised directly rather than
# through a real subprocess/stdio pipe (ARCHITECTURE.md 82's "unit" tier).
cppl_add_unit_test(lsp_document_test unit/lsp_document_test.cpp)
target_link_libraries(lsp_document_test PRIVATE cppl_lsp)

cppl_add_unit_test(lsp_decomposition_view_test unit/lsp_decomposition_view_test.cpp)
target_link_libraries(lsp_decomposition_view_test PRIVATE cppl_lsp)

cppl_add_unit_test(lsp_linter_test unit/lsp_linter_test.cpp)
target_link_libraries(lsp_linter_test PRIVATE cppl_lsp)

cppl_add_unit_test(lsp_position_test unit/lsp_position_test.cpp)
target_link_libraries(lsp_position_test PRIVATE cppl_lsp)

cppl_add_unit_test(lsp_server_test unit/lsp_server_test.cpp)
target_link_libraries(lsp_server_test PRIVATE cppl_lsp)
# Compiles documents that include fixture headers, as an editor would.
target_compile_definitions(lsp_server_test PRIVATE
    CPPL_TEST_FIXTURES_DIR="${CMAKE_CURRENT_SOURCE_DIR}/fixtures"
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

# Lint findings, from the compile the server runs: on every platform, as the
# shared lint library is.
cppl_add_unit_test(lsp_lint_test unit/lsp_lint_test.cpp)
target_link_libraries(lsp_lint_test PRIVATE cppl_lsp cppl_lint)
target_compile_definitions(lsp_lint_test PRIVATE
    CPPL_TEST_FIXTURES_DIR="${CMAKE_CURRENT_SOURCE_DIR}/fixtures"
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

cppl_add_unit_test(lsp_uri_test unit/lsp_uri_test.cpp)
target_link_libraries(lsp_uri_test PRIVATE cppl_lsp)

cppl_add_unit_test(json_test unit/json_test.cpp)
target_link_libraries(json_test PRIVATE cppl_json)

# The developer tools, which are POSIX only (src/devtools/CMakeLists.txt).
set(CPPL_DEVELOPER_TOOLS)
if(NOT WIN32)
    set(CPPL_DEVELOPER_TOOLS $<TARGET_FILE:cppl-dev> $<TARGET_FILE:cppl-mcp>
        $<TARGET_FILE:cppl-bench>)
    cppl_add_unit_test(devtools_benchmark_test unit/devtools_benchmark_test.cpp)
    target_link_libraries(devtools_benchmark_test PRIVATE cppl_devtools)
    cppl_add_unit_test(devtools_files_test unit/devtools_files_test.cpp)
    target_link_libraries(devtools_files_test PRIVATE cppl_devtools)
    cppl_add_unit_test(devtools_lint_test unit/devtools_lint_test.cpp)
    target_link_libraries(devtools_lint_test PRIVATE cppl_lint)
    cppl_add_unit_test(devtools_lint_runs_test unit/devtools_lint_runs_test.cpp)
    target_link_libraries(devtools_lint_runs_test PRIVATE cppl_lint)
    cppl_add_unit_test(devtools_mcp_test unit/devtools_mcp_test.cpp)
    target_link_libraries(devtools_mcp_test PRIVATE cppl_devtools)
    cppl_add_unit_test(devtools_process_test unit/devtools_process_test.cpp)
    target_link_libraries(devtools_process_test PRIVATE cppl_devtools)
    cppl_add_unit_test(devtools_compiler_test unit/devtools_compiler_test.cpp)
    target_link_libraries(devtools_compiler_test PRIVATE cppl_devtools)
    cppl_add_unit_test(devtools_report_test unit/devtools_report_test.cpp)
    target_link_libraries(devtools_report_test PRIVATE cppl_lint)
    cppl_add_unit_test(devtools_reproduce_test unit/devtools_reproduce_test.cpp)
    target_link_libraries(devtools_reproduce_test PRIVATE cppl_devtools)
    cppl_add_unit_test(devtools_skills_test unit/devtools_skills_test.cpp)
    target_link_libraries(devtools_skills_test PRIVATE cppl_devtools)
    target_compile_definitions(devtools_skills_test PRIVATE CPPL_TEST_SKILLS="${CMAKE_SOURCE_DIR}/skills")
    cppl_add_unit_test(devtools_snapshot_test unit/devtools_snapshot_test.cpp)
    target_link_libraries(devtools_snapshot_test PRIVATE cppl_devtools)
endif()

cppl_add_unit_test(lsp_transport_test unit/lsp_transport_test.cpp)
target_link_libraries(lsp_transport_test PRIVATE cppl_lsp)

cppl_add_unit_test(lsp_framing_test unit/lsp_framing_test.cpp)
target_link_libraries(lsp_framing_test PRIVATE cppl_lsp)

# Proves the LSP formatting handlers and the shared cppl::formatter engine
# they wrap produce byte-identical output (ARCHITECTURE.md: one engine, not
# a parallel implementation per surface).
cppl_add_unit_test(lsp_formatting_test unit/lsp_formatting_test.cpp)
target_link_libraries(lsp_formatting_test PRIVATE cppl_lsp cppl_formatter)

# Driver-level suites. They exercise the installed command exactly as a
# developer or CI would.
set(CPPL_TEST_FIXTURES "${CMAKE_CURRENT_SOURCE_DIR}/fixtures")
set(CPPL_TEST_WORK "${CMAKE_CURRENT_BINARY_DIR}/work")

# compiler/formatter: the one canonical-formatting engine shared by cppl-lsp
# and the cppl-format CLI. Exercised directly against inline C++L snippets
# and, for the idempotency property, against the real fixture corpus above.
cppl_add_unit_test(formatter_test unit/formatter_test.cpp unit/formatter_test_clauses.cpp unit/formatter_test_macros.cpp
                   unit/formatter_test_proofs.cpp unit/formatter_test_ranges.cpp unit/formatter_test_style.cpp
                   unit/formatter_test_connectives.cpp unit/formatter_test_bindings.cpp
                   unit/formatter_test_comments.cpp unit/formatter_test_lines.cpp unit/formatter_test_productions.cpp
                   unit/formatter_test_refinements.cpp unit/formatter_test_configuration.cpp)
target_link_libraries(formatter_test PRIVATE cppl_formatter cppl_driver)
target_compile_definitions(formatter_test PRIVATE
    CPPL_TEST_FIXTURES_DIR="${CPPL_TEST_FIXTURES}")

# The primary acceptance invariant (task spec): the LSP pipeline must not
# introduce a diagnostic that the CLI itself would not, over the same real
# fixtures the driver-level suites above already exercise.
cppl_add_unit_test(lsp_fixtures_test unit/lsp_fixtures_test.cpp)
target_link_libraries(lsp_fixtures_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_fixtures_test PRIVATE
    CPPL_TEST_FIXTURES_DIR="${CPPL_TEST_FIXTURES}"
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

# An editor's compile written as `cppl check --json` writes it, compared
# with the command run in the same process over the same fixtures.
cppl_add_unit_test(unit_driver_check_json_test unit/driver_check_json_test.cpp)
target_link_libraries(unit_driver_check_json_test PRIVATE cppl_driver cppl_json)
target_compile_definitions(unit_driver_check_json_test PRIVATE
    CPPL_TEST_FIXTURES_DIR="${CPPL_TEST_FIXTURES}"
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

# Semantic tokens, including the server's use of the real compile to decide
# which `contradiction` statements the translation unit reads as claims.
cppl_add_unit_test(lsp_semantic_tokens_test unit/lsp_semantic_tokens_test.cpp)
target_link_libraries(lsp_semantic_tokens_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_semantic_tokens_test PRIVATE
    CPPL_TEST_FIXTURES_DIR="${CPPL_TEST_FIXTURES}"
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

# Navigation, answered by Clang over each document's projection, including
# headers under the fixtures' include directory.
cppl_add_unit_test(lsp_navigation_test unit/lsp_navigation_test.cpp)
target_link_libraries(lsp_navigation_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_navigation_test PRIVATE
    CPPL_TEST_FIXTURES_DIR="${CPPL_TEST_FIXTURES}"
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

cppl_add_unit_test(lsp_references_test unit/lsp_references_test.cpp)
target_link_libraries(lsp_references_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_references_test PRIVATE
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

# Navigation by the names proof statements use, from what the compiler resolved.
cppl_add_unit_test(lsp_proof_names_test unit/lsp_proof_names_test.cpp)
target_link_libraries(lsp_proof_names_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_proof_names_test PRIVATE
    CPPL_TEST_FIXTURES_DIR="${CPPL_TEST_FIXTURES}"
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

cppl_add_unit_test(lsp_hover_test unit/lsp_hover_test.cpp)
target_link_libraries(lsp_hover_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_hover_test PRIVATE
    CPPL_TEST_FIXTURES_DIR="${CPPL_TEST_FIXTURES}"
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

# The goal a proof statement was given, shown on its keyword.
cppl_add_unit_test(lsp_proof_state_test unit/lsp_proof_state_test.cpp)
target_link_libraries(lsp_proof_state_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_proof_state_test PRIVATE
    CPPL_TEST_FIXTURES_DIR="${CPPL_TEST_FIXTURES}"
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

# Verification status, copied from the kernel's verdicts into lenses and hover.
cppl_add_unit_test(lsp_verification_test unit/lsp_verification_test.cpp)
target_link_libraries(lsp_verification_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_verification_test PRIVATE
    CPPL_TEST_FIXTURES_DIR="${CPPL_TEST_FIXTURES}"
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

cppl_add_unit_test(lsp_completion_test unit/lsp_completion_test.cpp)
target_link_libraries(lsp_completion_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_completion_test PRIVATE
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

# Law coverage read off a real compile through compile_buffer, the model
# `cppl check --coverage` prints and an editor reads.
cppl_add_unit_test(unit_law_coverage_test unit/law_coverage_test.cpp)
target_link_libraries(unit_law_coverage_test PRIVATE cppl_driver)
target_compile_definitions(unit_law_coverage_test PRIVATE
    CPPL_TEST_FIXTURES_DIR="${CPPL_TEST_FIXTURES}"
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

cppl_add_unit_test(lsp_signature_help_test unit/lsp_signature_help_test.cpp)
target_link_libraries(lsp_signature_help_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_signature_help_test PRIVATE
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

cppl_add_unit_test(lsp_symbols_test unit/lsp_symbols_test.cpp)
target_link_libraries(lsp_symbols_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_symbols_test PRIVATE
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

cppl_add_unit_test(lsp_compile_commands_test unit/lsp_compile_commands_test.cpp)
target_link_libraries(lsp_compile_commands_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_compile_commands_test PRIVATE
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

# Writes each unit's interface with the compiler itself, as a build does.
cppl_add_unit_test(lsp_interfaces_test unit/lsp_interfaces_test.cpp)
target_link_libraries(lsp_interfaces_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_interfaces_test PRIVATE
    CPPL_TEST_FIXTURES_DIR="${CPPL_TEST_FIXTURES}"
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}"
    CPPL_TEST_COMPILER="$<TARGET_FILE:cppl>")
add_dependencies(lsp_interfaces_test cppl)

cppl_add_unit_test(lsp_background_test unit/lsp_background_test.cpp)
target_link_libraries(lsp_background_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_background_test PRIVATE
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

cppl_add_unit_test(lsp_inlay_hints_test unit/lsp_inlay_hints_test.cpp)
target_link_libraries(lsp_inlay_hints_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_inlay_hints_test PRIVATE
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

cppl_add_unit_test(lsp_structure_test unit/lsp_structure_test.cpp)
target_link_libraries(lsp_structure_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_structure_test PRIVATE
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

cppl_add_unit_test(lsp_workspace_index_test unit/lsp_workspace_index_test.cpp)
target_link_libraries(lsp_workspace_index_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_workspace_index_test PRIVATE
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

cppl_add_unit_test(lsp_rename_test unit/lsp_rename_test.cpp)
target_link_libraries(lsp_rename_test PRIVATE cppl_lsp)
target_compile_definitions(lsp_rename_test PRIVATE
    CPPL_TEST_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

# Driver-level suites invoke the real compiler on real fixtures and write what
# it produces into the work tree, so each one runs under the same limits.
function(cppl_add_script_test name script)
    add_test(NAME ${name}
             COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/${name}"
                     bash "${CMAKE_CURRENT_SOURCE_DIR}/${script}"
                     $<TARGET_FILE:cppl> "${CPPL_TEST_FIXTURES}" "${CPPL_TEST_WORK}/${name}"
                     "${CPPL_DEFAULT_CLANG}" ${ARGN})

    cppl_test_tier(${name} tier)
    set_tests_properties(${name} PROPERTIES
        LABELS "${tier};script"
        TIMEOUT ${CPPL_TEST_TIMEOUT})
    cppl_test_cases(${name} "${CMAKE_CURRENT_SOURCE_DIR}/${script}")
endfunction()

# cppl-format: the CLI surface of compiler/formatter (--check/-i), exercised
# as an installed command exactly as a developer or CI would invoke it.
add_test(NAME format_check
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/format_check"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/format/format_check.sh"
                 $<TARGET_FILE:cppl-format> "${CPPL_TEST_FIXTURES}" "${CPPL_TEST_WORK}/format_check")
set_tests_properties(format_check PROPERTIES
    LABELS "format;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT}
    PROCESSORS ${CPPL_TEST_JOBS}
    ENVIRONMENT "CPPL_TEST_JOBS=${CPPL_TEST_JOBS}")

cppl_add_script_test(conformance_ordinary_cpp conformance/ordinary_cpp.sh)
cppl_add_script_test(conformance_standard_modes conformance/standard_modes.sh)
cppl_add_script_test(conformance_contextual_identifiers conformance/contextual_identifiers.sh)
cppl_add_script_test(conformance_words_as_cpp conformance/words_as_cpp.sh)
cppl_add_script_test(conformance_target_standard_isolation conformance/target_standard_isolation.sh)
cppl_add_script_test(conformance_grammar_productions conformance/grammar_productions.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(conformance_format_roundtrip conformance/format_roundtrip.sh
                     $<TARGET_FILE:cppl-recheck> $<TARGET_FILE:cppl-format>)
cppl_add_script_test(conformance_format_bindings format/format_bindings.sh
                     $<TARGET_FILE:cppl-recheck> $<TARGET_FILE:cppl-format>)
cppl_add_script_test(conformance_format_meaning format/format_meaning.sh
                     $<TARGET_FILE:cppl-recheck> $<TARGET_FILE:cppl-format>)

# The documented examples are compiled by the compiler they document.
add_test(NAME conformance_spec_examples
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/conformance_spec_examples"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/conformance/spec_examples.sh"
                 "$<TARGET_FILE:cppl>" "${CMAKE_SOURCE_DIR}/docs/SPEC.md" "${CPPL_TEST_WORK}/conformance_spec_examples")
set_tests_properties(conformance_spec_examples PROPERTIES
    LABELS "conformance;script;grammar"
    TIMEOUT ${CPPL_TEST_TIMEOUT})
add_test(NAME conformance_readme_examples
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/conformance_readme_examples"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/conformance/readme_examples.sh"
                 $<TARGET_FILE:cppl> "${CMAKE_SOURCE_DIR}/README.md" "${CPPL_TEST_WORK}/conformance_readme_examples")
set_tests_properties(conformance_readme_examples PROPERTIES
    LABELS "conformance;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})
add_test(NAME conformance_guide_examples
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/conformance_guide_examples"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/conformance/guide_examples.sh"
                 $<TARGET_FILE:cppl> "${CMAKE_SOURCE_DIR}/docs/DEVELOPER_GUIDE.md" "${CPPL_TEST_WORK}/conformance_guide_examples")
set_tests_properties(conformance_guide_examples PROPERTIES
    LABELS "conformance;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

add_test(NAME conformance_quickstart_example
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/conformance_quickstart_example"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/conformance/guide_examples.sh"
                 $<TARGET_FILE:cppl> "${CMAKE_SOURCE_DIR}/docs/QUICKSTART.md" "${CPPL_TEST_WORK}/conformance_quickstart_example")
set_tests_properties(conformance_quickstart_example PROPERTIES
    LABELS "conformance;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

cppl_add_script_test(e2e_valid_law e2e/valid_law.sh)

# Every unit the compiler verifies leaves proof evidence that cppl-recheck puts
# to the kernel again, and tampered evidence is rejected (TRUST.md "Independent
# rechecking").
add_test(NAME e2e_proof_evidence
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/e2e_proof_evidence"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/e2e/proof_evidence.sh"
                 $<TARGET_FILE:cppl> "${CPPL_TEST_FIXTURES}" "${CPPL_TEST_WORK}/e2e_proof_evidence" $<TARGET_FILE:cppl-recheck>)
cppl_test_tier(e2e_proof_evidence proof_evidence_tier)
set_tests_properties(e2e_proof_evidence PROPERTIES
    LABELS "${proof_evidence_tier};script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})
cppl_test_cases(e2e_proof_evidence "${CMAKE_CURRENT_SOURCE_DIR}/e2e/proof_evidence.sh")

# cppl-recheck --resource puts a resource certificate to the independent
# resource checker against the evidence it binds, and refuses one bound to
# other evidence, malformed or not canonical (SPEC.md MEM-021, TRUST.md 15.1).
add_test(NAME e2e_resource_recheck
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/e2e_resource_recheck"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/e2e/resource_recheck.sh"
                 $<TARGET_FILE:cppl-recheck> "${CMAKE_SOURCE_DIR}" "${CPPL_TEST_WORK}/e2e_resource_recheck")
cppl_test_tier(e2e_resource_recheck resource_recheck_tier)
set_tests_properties(e2e_resource_recheck PROPERTIES
    LABELS "${resource_recheck_tier};script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})
# The proof-search cache: hits, misses, invalidation, corrupt, rejected and
# concurrently written entries (TRUST.md 32.4).
add_test(NAME e2e_proof_cache
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/e2e_proof_cache"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/e2e/proof_cache.sh"
                 $<TARGET_FILE:cppl> "${CPPL_TEST_FIXTURES}" "${CPPL_TEST_WORK}/e2e_proof_cache" $<TARGET_FILE:cppl-recheck>)
cppl_test_tier(e2e_proof_cache proof_cache_tier)
set_tests_properties(e2e_proof_cache PROPERTIES
    LABELS "${proof_cache_tier};script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})
# Every fixture compiles to the same bytes without the cache, filling it and
# from it, in three groups so each fits a test's time.
foreach(group IN ITEMS root subset negative)
    add_test(NAME e2e_proof_cache_corpus_${group}
             COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/e2e_proof_cache_corpus_${group}"
                     bash "${CMAKE_CURRENT_SOURCE_DIR}/e2e/proof_cache_corpus.sh"
                     $<TARGET_FILE:cppl> "${CPPL_TEST_FIXTURES}" "${CPPL_TEST_WORK}/e2e_proof_cache_corpus_${group}" ${group})
    set_tests_properties(e2e_proof_cache_corpus_${group} PROPERTIES
        LABELS "${proof_cache_tier};script"
        TIMEOUT ${CPPL_TEST_TIMEOUT})
    cppl_test_cases(e2e_proof_cache_corpus_${group} "${CMAKE_CURRENT_SOURCE_DIR}/e2e/proof_cache_corpus.sh")
endforeach()
cppl_add_script_test(e2e_invalid_law e2e/invalid_law.sh)
# `cppl build`, `check`, `prove` and `explain`, and the counterexamples a
# refused claim's diagnostics name (SPEC.md CEX-001, CEX-002).
cppl_add_script_test(e2e_cli_commands e2e/cli_commands.sh)
cppl_add_script_test(e2e_law_coverage e2e/law_coverage.sh)
cppl_add_script_test(e2e_explain_proofs e2e/explain_proofs.sh)
# `--help`, `-h` and `--version` of every installed tool.
add_test(NAME e2e_cli_help
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/e2e_cli_help"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/e2e/cli_help.sh"
                 $<TARGET_FILE:cppl> $<TARGET_FILE:cppl-format> $<TARGET_FILE:cppl-lsp> $<TARGET_FILE:cppl-recheck>
                 "${PROJECT_VERSION}" "${CPPL_TEST_WORK}/e2e_cli_help"
                 ${CPPL_DEVELOPER_TOOLS})
cppl_test_tier(e2e_cli_help cli_help_tier)
set_tests_properties(e2e_cli_help PROPERTIES
    LABELS "${cli_help_tier};script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})
# The developer utilities over what the real compiler writes and says.
function(cppl_add_tool_test name script target)
    cppl_add_script_test(${name} ${script})
    set_property(TEST ${name} PROPERTY ENVIRONMENT "CPPL_TOOL=$<TARGET_FILE:${target}>")
endfunction()
cppl_add_tool_test(e2e_vir_interchange e2e/vir_interchange.sh cppl-vir)
if(NOT WIN32)
    cppl_add_tool_test(e2e_dev_reports e2e/dev_reports.sh cppl-dev)
    cppl_add_tool_test(e2e_dev_doctor e2e/dev_doctor.sh cppl-dev)
    cppl_add_tool_test(e2e_dev_reproduce e2e/dev_reproduce.sh cppl-dev)
    cppl_add_tool_test(e2e_dev_lint e2e/dev_lint.sh cppl-dev)
    cppl_add_tool_test(e2e_mcp e2e/mcp.sh cppl-mcp)
    cppl_add_tool_test(e2e_agent_benchmark e2e/agent_benchmark.sh cppl-bench)
endif()
cppl_add_script_test(e2e_counterexamples e2e/counterexamples.sh)
cppl_add_script_test(negative_counterexamples negative/counterexamples.sh)
cppl_add_script_test(e2e_written_proof e2e/written_proof.sh)
cppl_add_script_test(e2e_formal_equality e2e/formal_equality.sh)
cppl_add_script_test(negative_formal_equality negative/formal_equality.sh)
cppl_add_script_test(e2e_quantified_propositions e2e/quantified_propositions.sh)
cppl_add_script_test(e2e_logical_composition e2e/logical_composition.sh)
cppl_add_script_test(e2e_negated_propositions e2e/negated_propositions.sh)
cppl_add_script_test(e2e_converted_propositions e2e/converted_propositions.sh)
cppl_add_script_test(e2e_applied_proofs e2e/applied_proofs.sh)
cppl_add_script_test(e2e_applied_laws e2e/applied_laws.sh)
cppl_add_script_test(e2e_class_laws e2e/class_laws.sh)
cppl_add_script_test(e2e_disjunction e2e/disjunction.sh)
cppl_add_script_test(e2e_decided_selections e2e/decided_selections.sh)
cppl_add_script_test(e2e_settled_refutation e2e/settled_refutation.sh)
cppl_add_tool_test(e2e_smt e2e/smt.sh cppl-recheck)
cppl_add_tool_test(e2e_foundation_judgments e2e/foundation_judgments.sh cppl-recheck)
cppl_add_script_test(e2e_called_implications e2e/called_implications.sh)
cppl_add_script_test(negative_called_implications negative/called_implications.sh)
cppl_add_script_test(negative_quantified_propositions negative/quantified_propositions.sh)
cppl_add_script_test(e2e_refined_quantifiers e2e/refined_quantifiers.sh)
cppl_add_script_test(e2e_verified_storage e2e/verified_storage.sh)
cppl_add_script_test(negative_verified_storage negative/verified_storage.sh)
cppl_add_script_test(e2e_memory_capabilities e2e/memory_capabilities.sh)
cppl_add_script_test(negative_memory_capabilities negative/memory_capabilities.sh)
cppl_add_script_test(e2e_containers e2e/containers.sh)
cppl_add_script_test(negative_containers negative/containers.sh)
cppl_add_script_test(e2e_sequence_attacks e2e/sequence_attacks.sh)
cppl_add_script_test(negative_sequence_attacks negative/sequence_attacks.sh)
cppl_add_script_test(e2e_sequence_generations e2e/sequence_generations.sh)
cppl_add_script_test(negative_sequence_generations negative/sequence_generations.sh)
cppl_add_script_test(e2e_sequence_boundaries e2e/sequence_boundaries.sh)
cppl_add_script_test(negative_sequence_boundaries negative/sequence_boundaries.sh)
cppl_add_script_test(e2e_runtime_validation e2e/runtime_validation.sh)
cppl_add_script_test(negative_runtime_validation negative/runtime_validation.sh)
cppl_add_script_test(e2e_runtime_validation_matrix e2e/runtime_validation_matrix.sh)
cppl_add_script_test(negative_runtime_validation_matrix negative/runtime_validation_matrix.sh)
cppl_add_script_test(e2e_refinement_types e2e/refinement_types.sh)
cppl_add_script_test(e2e_dependent_signatures e2e/dependent_signatures.sh)
cppl_add_script_test(e2e_dependent_signature_scopes e2e/dependent_signature_scopes.sh)
cppl_add_script_test(e2e_passed_objects e2e/passed_objects.sh)
cppl_add_script_test(e2e_constructor_argument_calls e2e/constructor_argument_calls.sh)
cppl_add_script_test(negative_dependent_signatures negative/dependent_signatures.sh)
cppl_add_script_test(e2e_refinement_index_resolution e2e/refinement_index_resolution.sh)
cppl_add_script_test(e2e_refinement_defaults e2e/refinement_defaults.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(negative_refinement_defaults negative/refinement_defaults.sh)
cppl_add_script_test(e2e_refinement_flow e2e/refinement_flow.sh)
cppl_add_script_test(e2e_verified_templates e2e/verified_templates.sh)
cppl_add_script_test(negative_template_identity negative/template_identity.sh)
cppl_add_script_test(e2e_declaration_names e2e/declaration_names.sh)
cppl_add_script_test(negative_declaration_names negative/declaration_names.sh)
cppl_add_script_test(e2e_specialization_arguments e2e/specialization_arguments.sh)
cppl_add_script_test(negative_specialization_arguments negative/specialization_arguments.sh)
cppl_add_script_test(e2e_trusted_assumptions e2e/trusted_assumptions.sh)
cppl_add_script_test(negative_refinement_types negative/refinement_types.sh)
cppl_add_script_test(negative_refined_payloads negative/refined_payloads.sh)
cppl_add_script_test(e2e_formal_refinements e2e/formal_refinements.sh)
cppl_add_script_test(negative_formal_refinements negative/formal_refinements.sh)
# A refusal of C++ that Clang accepted is never reported as a C++ error.
cppl_add_script_test(negative_diagnostic_categories negative/diagnostic_categories.sh)
cppl_add_script_test(e2e_enum_cases e2e/enum_cases.sh)
cppl_add_script_test(negative_proof_cases negative/proof_cases.sh)
cppl_add_script_test(e2e_structural_cases e2e/structural_cases.sh)
cppl_add_script_test(negative_structural_cases negative/structural_cases.sh)
cppl_add_script_test(negative_case_providers negative/case_providers.sh)
cppl_add_script_test(e2e_case_split e2e/case_split.sh)
cppl_add_script_test(negative_case_splits negative/case_splits.sh)
cppl_add_script_test(e2e_instantiated_proof e2e/instantiated_proof.sh)
cppl_add_script_test(e2e_conditional_proof e2e/conditional_proof.sh)
cppl_add_script_test(e2e_contradiction e2e/contradiction.sh)
cppl_add_script_test(e2e_omitted_case e2e/omitted_case.sh)
cppl_add_script_test(e2e_trust_closure e2e/trust_closure.sh)
# Ordinary laws named as evidence (SPEC.md LAW-003), and what refuses one.
cppl_add_script_test(e2e_named_laws e2e/named_laws.sh)
cppl_add_script_test(negative_named_laws negative/named_laws.sh)
cppl_add_script_test(e2e_trust_report_json e2e/trust_report_json.sh)
cppl_add_script_test(e2e_incremental_verification e2e/incremental_verification.sh)
# RFC 0031: the memory safety profile, its policies, domain, closure and claim.
cppl_add_script_test(e2e_memory_safety_profile e2e/memory_safety_profile.sh)
cppl_add_script_test(negative_profile_definitions negative/profile_definitions.sh)
cppl_add_script_test(negative_profile_alignment negative/profile_alignment.sh)
cppl_add_script_test(negative_profile_initializers negative/profile_initializers.sh)
# RFC 0031 workstream D: the configuration each unit's library models are bound to.
cppl_add_script_test(e2e_library_model_configuration e2e/library_model_configuration.sh)
cppl_add_script_test(e2e_provenance_matrix e2e/provenance_matrix.sh)
# RFC 0022: the V1 verified C++ subset, one fixture for each construct of SPEC.md Annex X.
cppl_add_script_test(e2e_safety_subset e2e/safety_subset.sh)
cppl_add_script_test(negative_subset_boundaries negative/subset_boundaries.sh)
cppl_add_script_test(e2e_unsafe_boundary e2e/unsafe_boundary.sh)
cppl_add_script_test(e2e_unsafe_exits e2e/unsafe_exits.sh)
cppl_add_script_test(e2e_ghost_state e2e/ghost_state.sh)
cppl_add_script_test(e2e_termination e2e/termination.sh)
cppl_add_script_test(e2e_termination_definedness e2e/termination_definedness.sh)
# A contract proven for partial correctness only is warned about where it is
# compiled, with every reason it is partial.
cppl_add_script_test(e2e_partial_correctness e2e/partial_correctness.sh)
# A unit with a contract that a loop makes partial is compiled without assuming
# that the loop ends, and nothing that assumes it is accepted.
cppl_add_script_test(e2e_unending_loops e2e/unending_loops.sh)
cppl_add_script_test(negative_unending_loops negative/unending_loops.sh)
cppl_add_script_test(negative_termination negative/termination.sh)
cppl_add_script_test(negative_termination_definedness negative/termination_definedness.sh)
cppl_add_script_test(negative_ghost_state negative/ghost_state.sh)
cppl_add_script_test(negative_unsafe_boundary negative/unsafe_boundary.sh)
cppl_add_script_test(negative_unsafe_callees negative/unsafe_callees.sh)
cppl_add_script_test(e2e_computed_constants e2e/computed_constants.sh)
cppl_add_script_test(e2e_constant_indices e2e/constant_indices.sh)
cppl_add_script_test(negative_global_constants negative/global_constants.sh)
cppl_add_script_test(negative_boolean_conversions negative/boolean_conversions.sh)
cppl_add_script_test(negative_contradictions negative/contradictions.sh)
# Induction over unsigned machine integers (SPEC.md 21): kernel-checked proofs
# with their erasure, and the refused twin of each.
cppl_add_script_test(e2e_induction e2e/induction.sh)
cppl_add_script_test(negative_induction negative/induction.sh)
cppl_add_script_test(e2e_existential e2e/existential.sh)
cppl_add_script_test(negative_existential negative/existential.sh)
cppl_add_script_test(negative_existential_witnesses negative/existential_witnesses.sh)
cppl_add_script_test(e2e_impossible_path e2e/impossible_path.sh)
cppl_add_script_test(negative_impossible_paths negative/impossible_paths.sh)
cppl_add_script_test(negative_trusted_dependencies negative/trusted_dependencies.sh)
cppl_add_script_test(e2e_rewritten_proof e2e/rewritten_proof.sh)
cppl_add_script_test(e2e_verified_functions e2e/verified_functions.sh)
cppl_add_script_test(e2e_verified_calls e2e/verified_calls.sh)
# A call relying on a default argument, verified where it stands (SPEC.md R.16).
cppl_add_script_test(e2e_default_arguments e2e/default_arguments.sh)
cppl_add_script_test(negative_default_arguments negative/default_arguments.sh)
cppl_add_script_test(e2e_verified_paths e2e/verified_paths.sh)
cppl_add_script_test(e2e_verified_locals e2e/verified_locals.sh)
cppl_add_script_test(e2e_verified_arithmetic e2e/verified_arithmetic.sh)
cppl_add_script_test(e2e_signed_arithmetic e2e/signed_arithmetic.sh)
cppl_add_script_test(negative_signed_arithmetic negative/signed_arithmetic.sh)
cppl_add_script_test(e2e_compound_integer_types e2e/compound_integer_types.sh)
cppl_add_script_test(negative_compound_integer_types negative/compound_integer_types.sh)
cppl_add_script_test(e2e_pointer_updates e2e/pointer_updates.sh)
cppl_add_script_test(negative_pointer_updates negative/pointer_updates.sh)
cppl_add_script_test(e2e_integer_domains e2e/integer_domains.sh)
cppl_add_script_test(e2e_dependent_applications e2e/dependent_applications.sh)
cppl_add_script_test(negative_integer_domains negative/integer_domains.sh)
cppl_add_script_test(e2e_entry_values e2e/entry_values.sh)
cppl_add_script_test(e2e_repeated_clauses e2e/repeated_clauses.sh)
cppl_add_script_test(e2e_canonical_syntax e2e/canonical_syntax.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_repeated_clause_readers e2e/repeated_clause_readers.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_collection_member_calls e2e/collection_member_calls.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_finite_support e2e/finite_support.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_pointer_clauses e2e/pointer_clauses.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_builtin_expect e2e/builtin_expect.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(negative_builtin_expect negative/builtin_expect.sh)
cppl_add_script_test(e2e_clause_placement e2e/clause_placement.sh)
cppl_add_script_test(negative_bracketed_declarators negative/bracketed_declarators.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(negative_pointer_spellings negative/pointer_spellings.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(negative_element_spellings negative/element_spellings.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(negative_index_spellings negative/index_spellings.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(negative_assumed_storage negative/assumed_storage.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(negative_packed_members negative/packed_members.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(negative_openmp_variants negative/openmp_variants.sh)
cppl_add_script_test(negative_inserted_calls negative/inserted_calls.sh)
cppl_add_script_test(negative_own_specializations negative/own_specializations.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(negative_unsafe_reach negative/unsafe_reach.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(negative_container_refinements negative/container_refinements.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(negative_volatile_storage negative/volatile_storage.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(negative_entry_values negative/entry_values.sh)
cppl_add_script_test(e2e_bit_fields e2e/bit_fields.sh)
cppl_add_script_test(e2e_bit_field_bindings e2e/bit_field_bindings.sh)
cppl_add_script_test(negative_bit_field_bindings negative/bit_field_bindings.sh)
cppl_add_script_test(e2e_bool_call_conditions e2e/bool_call_conditions.sh)
cppl_add_script_test(negative_bool_call_conditions negative/bool_call_conditions.sh)
cppl_add_script_test(e2e_bool_integers e2e/bool_integers.sh)
cppl_add_script_test(negative_bool_integers negative/bool_integers.sh)
cppl_add_script_test(e2e_unscoped_enumerations e2e/unscoped_enumerations.sh)
cppl_add_script_test(negative_unscoped_enumerations negative/unscoped_enumerations.sh)
cppl_add_script_test(e2e_floating_values e2e/floating_values.sh)
cppl_add_script_test(negative_floating_values negative/floating_values.sh)
cppl_add_script_test(e2e_floating_forms e2e/floating_forms.sh)
cppl_add_script_test(negative_floating_forms negative/floating_forms.sh)
cppl_add_script_test(e2e_floating_selections e2e/floating_selections.sh)
cppl_add_script_test(negative_floating_selections negative/floating_selections.sh)
cppl_add_script_test(e2e_floating_equalities e2e/floating_equalities.sh)
cppl_add_script_test(negative_floating_equalities negative/floating_equalities.sh)
cppl_add_script_test(e2e_floating_comparisons e2e/floating_comparisons.sh)
cppl_add_script_test(negative_floating_comparisons negative/floating_comparisons.sh)
cppl_add_script_test(e2e_floating_orders e2e/floating_orders.sh)
cppl_add_script_test(negative_floating_orders negative/floating_orders.sh)
cppl_add_script_test(e2e_numeric_functions e2e/numeric_functions.sh)
cppl_add_script_test(negative_numeric_functions negative/numeric_functions.sh)
cppl_add_script_test(negative_bit_fields negative/bit_fields.sh)
cppl_add_script_test(e2e_bit_operations e2e/bit_operations.sh)
cppl_add_script_test(e2e_bitvectors e2e/bitvectors.sh)
cppl_add_script_test(negative_bitvectors negative/bitvectors.sh)
cppl_add_script_test(e2e_shift_modes e2e/shift_modes.sh)
cppl_add_script_test(e2e_character_types e2e/character_types.sh)
cppl_add_script_test(negative_character_types negative/character_types.sh)
cppl_add_script_test(e2e_enum_casts e2e/enum_casts.sh)
cppl_add_script_test(negative_enum_casts negative/enum_casts.sh)
cppl_add_script_test(e2e_written_types e2e/written_types.sh)
cppl_add_script_test(negative_written_types negative/written_types.sh)
cppl_add_script_test(negative_bit_operations negative/bit_operations.sh)
cppl_add_script_test(e2e_proof_let e2e/proof_let.sh)
cppl_add_script_test(negative_proof_let negative/proof_let.sh)
cppl_add_script_test(e2e_proof_bindings e2e/proof_bindings.sh)
cppl_add_script_test(negative_proof_bindings negative/proof_bindings.sh)
cppl_add_script_test(e2e_exact_premises e2e/exact_premises.sh)
cppl_add_script_test(negative_exact_premises negative/exact_premises.sh)
cppl_add_script_test(e2e_complementary_orders e2e/complementary_orders.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_bool_cases e2e/bool_cases.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_class_law_evidence e2e/class_law_evidence.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_exceptions e2e/exceptions.sh)
cppl_add_script_test(negative_exceptions negative/exceptions.sh)
# Objective-C++ units (RFC 0032). The programs need an Objective-C runtime;
# where none links one that runs, that test exits 77. The runtime policy
# below determines whether an unavailable dependency fails the run.
cppl_add_script_test(e2e_objective_cpp e2e/objective_cpp.sh)
cppl_add_script_test(e2e_objective_cpp_programs e2e/objective_cpp_programs.sh)
cppl_add_script_test(e2e_objective_cpp_libraries e2e/objective_cpp_libraries.sh)
cppl_add_script_test(negative_objective_cpp negative/objective_cpp.sh)
# Exceptional control flow: what may end a call by an exception, read from
# what C++ declares (RFC 0031 MSP-019, MSP-020, MSP-022, MSP-055).
cppl_add_script_test(e2e_exceptional_flow e2e/exceptional_flow.sh)
cppl_add_script_test(negative_exceptional_flow negative/exceptional_flow.sh)
# Exception handlers: a `try` block's handlers entered with what was written
# before the exception (SPEC.md Annex K.3; RFC 0031 MSP-020, MSP-022).
cppl_add_script_test(e2e_exception_handlers e2e/exception_handlers.sh)
cppl_add_script_test(negative_exception_handlers negative/exception_handlers.sh)
cppl_add_script_test(e2e_caught_objects e2e/caught_objects.sh)
cppl_add_script_test(negative_caught_objects negative/caught_objects.sh)
cppl_add_script_test(e2e_bound_members e2e/bound_members.sh)
cppl_add_script_test(negative_bound_members negative/bound_members.sh)
# Interfaces proven in an Objective-C++ unit, bound to its language mode and
# Objective-C semantics (RFC 0032 CLI-020).
cppl_add_script_test(negative_objective_cpp_interfaces negative/objective_cpp_interfaces.sh)
# Objective-C in checked code, refused by name, under ARC and without it
# (RFC 0032 CLI-012, CLI-016, CLI-017, CLI-018).
cppl_add_script_test(negative_objective_c_in_checked_code negative/objective_c_in_checked_code.sh)
# Verified functions with C linkage, given it by their header or by a linkage
# specification of their own: the native symbols, visibility and layout, called
# from C; and C++L that is erased refusing a linkage specification by name (RFC
# 0032 CLI-029).
cppl_add_script_test(e2e_objective_cpp_c_linkage e2e/objective_cpp_c_linkage.sh)
cppl_add_script_test(negative_linkage_specification negative/linkage_specification.sh)
# Definitions under a symbol the native compiler takes for the library's or its
# own, and claims that rest on one (SPEC.md DECLCOVER-031).
cppl_add_script_test(negative_taken_symbols negative/taken_symbols.sh)
cppl_add_script_test(e2e_own_symbols e2e/own_symbols.sh)
# RFC 0032 CLI-026 and CLI-033 require execution on Apple's runtimes.
# Only portable builds may skip these tests when the SDK or device is missing.
cppl_add_script_test(e2e_objective_cpp_swift_macos e2e/objective_cpp_swift_macos.sh)
cppl_add_script_test(e2e_objective_cpp_swift_ios_simulator e2e/objective_cpp_swift_ios_simulator.sh)
cppl_add_script_test(e2e_objective_cpp_arc e2e/objective_cpp_arc.sh)
cppl_add_script_test(e2e_objective_cpp_foundation_macos e2e/objective_cpp_foundation_macos.sh)
option(CPPL_REQUIRE_APPLE_INTEROP "Require Foundation, Swift and iOS simulator execution" OFF)
if(NOT CPPL_REQUIRE_APPLE_INTEROP)
    set_tests_properties(e2e_objective_cpp_foundation_macos e2e_objective_cpp_swift_macos
        e2e_objective_cpp_swift_ios_simulator PROPERTIES SKIP_RETURN_CODE 77)
endif()
cppl_add_script_test(e2e_concurrency e2e/concurrency.sh)
cppl_add_script_test(negative_concurrency negative/concurrency.sh)
cppl_add_script_test(negative_unmodeled_library negative/unmodeled_library.sh)
cppl_add_script_test(negative_casts negative/casts.sh)
cppl_add_script_test(e2e_reference_results e2e/reference_results.sh)
cppl_add_script_test(negative_reference_results negative/reference_results.sh)
cppl_add_script_test(negative_noexcept_bodies negative/noexcept_bodies.sh)
cppl_add_script_test(negative_purity negative/purity.sh)
cppl_add_script_test(negative_specification_admissibility negative/specification_admissibility.sh)
cppl_add_script_test(e2e_operator_calls e2e/operator_calls.sh)
cppl_add_script_test(negative_operator_calls negative/operator_calls.sh)
cppl_add_script_test(e2e_member_forms e2e/member_forms.sh)
cppl_add_script_test(negative_member_forms negative/member_forms.sh)
# Return types C++ deduces from the body; the accepted half is a refused_twins row
cppl_add_script_test(negative_deduced_results negative/deduced_results.sh)
cppl_add_script_test(e2e_verified_pure_applications e2e/verified_pure_applications.sh)
cppl_add_script_test(negative_verified_pure_applications negative/verified_pure_applications.sh)
cppl_add_script_test(e2e_bit_operations_adversarial e2e/bit_operations_adversarial.sh)
cppl_add_script_test(negative_bit_operations_adversarial negative/bit_operations_adversarial.sh)
cppl_add_script_test(negative_bit_term_bound negative/bit_term_bound.sh)
if(CPPL_ENABLE_ASAN OR CPPL_ENABLE_UBSAN OR CPPL_ENABLE_TSAN)
    set_property(TEST negative_bit_term_bound APPEND PROPERTY ENVIRONMENT "CPPL_TEST_COMPILE_SECONDS=600")
endif()
# Bounds of `&`, `|`, `^` of two unknowns and of shifts by an unknown count,
# from lemmas the kernel checks (KERNEL.md 12).
cppl_add_script_test(e2e_bit_bounds e2e/bit_bounds.sh)
cppl_add_script_test(negative_bit_bounds negative/bit_bounds.sh)
cppl_add_script_test(e2e_bit_ranges e2e/bit_ranges.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(negative_bit_ranges negative/bit_ranges.sh)
# `__builtin_add_overflow`, `__builtin_sub_overflow` and `__builtin_mul_overflow`
# storing the wrapped result and returning whether it wrapped (SPEC.md 29.8).
cppl_add_script_test(e2e_overflow_builtins e2e/overflow_builtins.sh)
cppl_add_script_test(negative_overflow_builtins negative/overflow_builtins.sh)
cppl_add_script_test(e2e_wrapping e2e/wrapping.sh)
cppl_add_script_test(negative_wrapping negative/wrapping.sh)
cppl_add_script_test(e2e_checked e2e/checked.sh)
cppl_add_script_test(negative_checked negative/checked.sh)
cppl_add_script_test(e2e_saturating e2e/saturating.sh)
cppl_add_script_test(negative_saturating negative/saturating.sh)
# A capability a precondition states only where its pointer is not null,
# held on the routes a null test selects (SPEC.md VERIFIED-046).
cppl_add_script_test(e2e_nullable_capabilities e2e/nullable_capabilities.sh)
cppl_add_script_test(negative_nullable_capabilities negative/nullable_capabilities.sh)
cppl_add_script_test(negative_resource_intrinsics negative/resource_intrinsics.sh)
# Claims that follow from several equalities, refuted by substituting each
# equality before combining every pair of rows (KERNEL.md 13).
cppl_add_script_test(e2e_linear_equalities e2e/linear_equalities.sh)
cppl_add_script_test(negative_linear_equalities negative/linear_equalities.sh)
# Claims that need the integers, refuted by rounding rows whose coefficients
# share a factor their constant does not, each rounding a split the kernel
# checks (KERNEL.md 13); and loop invariants guarded by where the loop stands.
cppl_add_script_test(e2e_integer_divisibility e2e/integer_divisibility.sh)
cppl_add_script_test(negative_integer_divisibility negative/integer_divisibility.sh)
cppl_add_script_test(e2e_exponent_tables e2e/exponent_tables.sh)
cppl_add_script_test(negative_exponent_tables negative/exponent_tables.sh)
cppl_add_script_test(e2e_allowance_verdicts e2e/allowance_verdicts.sh)
cppl_add_script_test(negative_allowance_verdicts negative/allowance_verdicts.sh)
cppl_add_script_test(negative_continued_macro_claims negative/continued_macro_claims.sh)
cppl_add_script_test(e2e_feature_interactions e2e/feature_interactions.sh)
cppl_add_script_test(negative_feature_interactions negative/feature_interactions.sh)
# Pins a known defect and fails until it is fixed: an undefined operand of a
# specification's `||` is hidden by the other disjunct (SPEC.md EXPR-016).
cppl_add_script_test(negative_specification_disjunct_definedness negative/specification_disjunct_definedness.sh)
# Long chains of a specification's connectives whose operands owe definedness,
# each operand's requirement stated once, and the bound on what a connective
# states (SPEC.md SPECEXPR-002, ARITH-010).
cppl_add_script_test(e2e_specification_chains e2e/specification_chains.sh)
cppl_add_script_test(negative_specification_chains negative/specification_chains.sh)
# `&&` and `||` as values in a specification's term, their second operand owing
# its definedness where the first selects it (SPEC.md SPECEXPR-002, ARITH-010).
cppl_add_script_test(e2e_term_short_circuits e2e/term_short_circuits.sh)
cppl_add_script_test(negative_term_short_circuits negative/term_short_circuits.sh)
# A comma expression that is the whole of a proposition, whose value is its
# right operand's alone (SPEC.md SPECEXPR-009).
cppl_add_script_test(negative_comma_propositions negative/comma_propositions.sh $<TARGET_FILE:cppl-recheck>)
# Verified pure functions that are no definition, applied in a contract clause
# as the value their checked contract characterizes (SPEC.md SPECEXPR-006).
cppl_add_script_test(e2e_characterized_applications e2e/characterized_applications.sh)
cppl_add_script_test(negative_characterized_applications negative/characterized_applications.sh)
cppl_add_script_test(negative_operand_orders negative/operand_orders.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_sum_type_operations e2e/sum_type_operations.sh)
cppl_add_script_test(negative_sum_type_operations negative/sum_type_operations.sh)
# Products of unknowns bounded by lemmas the kernel checks (KERNEL.md 12).
cppl_add_script_test(e2e_nonlinear_arithmetic e2e/nonlinear_arithmetic.sh)
cppl_add_script_test(negative_nonlinear_arithmetic negative/nonlinear_arithmetic.sh)
# Bounds through a quotient by an unknown divisor, by the kernel's integer
# lemma table, and values a loop invariant states as a table (RFC 0033).
cppl_add_script_test(e2e_unsigned_quotients e2e/unsigned_quotients.sh)
cppl_add_script_test(negative_unsigned_quotients negative/unsigned_quotients.sh)
cppl_add_script_test(e2e_quotient_bounds e2e/quotient_bounds.sh)
cppl_add_script_test(negative_quotient_bounds negative/quotient_bounds.sh)
# Folds and pack expansions, read as C++ expands them in each specialization
# (SPEC.md G.9, G.10 TEMPLATE-004).
cppl_add_script_test(e2e_fold_expressions e2e/fold_expressions.sh)
cppl_add_script_test(negative_fold_expressions negative/fold_expressions.sh)
# Lambdas, each call verified where it stands with the lambda's body as Clang
# resolved it (SPEC.md B.23 EXPR-029, X.78 CONSTRUCT-078).
cppl_add_script_test(e2e_lambdas e2e/lambdas.sh)
cppl_add_script_test(e2e_lambda_statements e2e/lambda_statements.sh)
cppl_add_script_test(e2e_lambda_objects e2e/lambda_objects.sh)
cppl_add_script_test(e2e_lambda_captures e2e/lambda_captures.sh)
cppl_add_script_test(e2e_optional_annotations e2e/optional_annotations.sh)
cppl_add_script_test(negative_lambdas negative/lambdas.sh)
cppl_add_script_test(e2e_static_storage e2e/static_storage.sh)
cppl_add_script_test(negative_static_storage negative/static_storage.sh)
cppl_add_script_test(e2e_condition_calls e2e/condition_calls.sh)
cppl_add_script_test(negative_condition_calls negative/condition_calls.sh)
cppl_add_script_test(e2e_include_orders e2e/include_orders.sh)
cppl_add_script_test(negative_include_orders negative/include_orders.sh)
cppl_add_script_test(e2e_guarded_cases e2e/guarded_cases.sh)
cppl_add_script_test(negative_guarded_cases negative/guarded_cases.sh)
cppl_add_script_test(e2e_ranged_cases e2e/ranged_cases.sh)
cppl_add_script_test(negative_ranged_cases negative/ranged_cases.sh)
cppl_add_script_test(e2e_clamped_values e2e/clamped_values.sh)
cppl_add_script_test(negative_clamped_values negative/clamped_values.sh)
cppl_add_script_test(e2e_library_values e2e/library_values.sh)
cppl_add_script_test(e2e_standard_library e2e/standard_library.sh)
cppl_add_script_test(negative_standard_library negative/standard_library.sh)
cppl_add_script_test(negative_library_members negative/library_members.sh)
cppl_add_script_test(e2e_trailing_zeros e2e/trailing_zeros.sh)
cppl_add_script_test(negative_trailing_zeros negative/trailing_zeros.sh)
# A unit is verified for the target its program is compiled for, whatever
# selects it: an option, the driver's name or a configuration file.
cppl_add_script_test(negative_analysis_target negative/analysis_target.sh)
# A unit is verified under exactly the options its program is compiled with,
# however the command line spells them.
cppl_add_script_test(negative_analysis_options negative/analysis_options.sh)

# The verifier's decision on each operation against an oracle built from the
# host compiler's own arithmetic (RFC 0019). The oracle shares nothing with the
# verifier; the script compares the two over a fixed, printed seed.
add_executable(arithmetic_oracle property/arithmetic_oracle.cpp)
target_link_libraries(arithmetic_oracle PRIVATE cppl_project_options)
add_test(NAME e2e_arithmetic_properties
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/e2e_arithmetic_properties"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/e2e/arithmetic_properties.sh"
                 $<TARGET_FILE:cppl> "${CPPL_TEST_FIXTURES}" "${CPPL_TEST_WORK}/e2e_arithmetic_properties" "${CPPL_DEFAULT_CLANG}"
                 $<TARGET_FILE:arithmetic_oracle>)
set_tests_properties(e2e_arithmetic_properties PROPERTIES
    LABELS "e2e;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})
cppl_test_cases(e2e_arithmetic_properties "${CMAKE_CURRENT_SOURCE_DIR}/e2e/arithmetic_properties.sh")
cppl_add_script_test(e2e_verified_loops e2e/verified_loops.sh)
# `switch` statements and statement-level commas (C++ [stmt.switch], [expr.comma]).
cppl_add_script_test(e2e_switch_statements e2e/switch_statements.sh)
# Statements and labels marked `[[likely]]` or `[[unlikely]]` (SPEC.md DECLCOVER-021).
cppl_add_script_test(e2e_likelihood_attributes e2e/likelihood_attributes.sh)
cppl_add_script_test(e2e_head_initializers e2e/head_initializers.sh)
# `if` with an init-statement, a condition variable or `if constexpr` (C++ [stmt.if]).
cppl_add_script_test(e2e_if_statements e2e/if_statements.sh)
# Conditions, logical values and invariants stating `&&` and `||` (C++
# [expr.log.and], [expr.log.or], SPEC.md EXPR-016).
cppl_add_script_test(e2e_conditions e2e/conditions.sh)
# Locals given a conditional, read in any order, on some paths, or never (SPEC.md VERIFIED-027).
cppl_add_script_test(e2e_conditional_locals e2e/conditional_locals.sh $<TARGET_FILE:cppl-recheck>)
# A range-based for, verified as C++ iterates it (SPEC.md LOOP-004, STMT-005).
cppl_add_script_test(e2e_range_for e2e/range_for.sh)
cppl_add_script_test(negative_range_for negative/range_for.sh)
cppl_add_script_test(e2e_verified_methods e2e/verified_methods.sh)
cppl_add_script_test(e2e_const_access_paths e2e/const_access_paths.sh)
# Virtual functions, their overrides' substitutability and calls through a base
# (SPEC.md CONTRACT-014, CLASS-016, CLASS-017, CLASS-018).
cppl_add_script_test(e2e_virtual_functions e2e/virtual_functions.sh)
# User-provided constructors, their initialization order and their summaries
# at construction sites (SPEC.md CONTRACT-011, CLASS-004, REFINEOBL-007).
cppl_add_script_test(e2e_constructors e2e/constructors.sh)
cppl_add_script_test(e2e_object_lifetimes e2e/object_lifetimes.sh)
# Verified destructors, run where each local's lifetime ends on every path
# (SPEC.md CONTRACT-012, CLASS-005).
cppl_add_script_test(e2e_destructors e2e/destructors.sh)
# Derived-to-base conversion to a base holding only data (SPEC.md CLASS-015).
cppl_add_script_test(e2e_base_conversion e2e/base_conversion.sh)
cppl_add_script_test(e2e_multiple_inheritance e2e/multiple_inheritance.sh)
cppl_add_script_test(e2e_base_objects e2e/base_objects.sh)
# Reference locals to objects (SPEC.md 12.9).
cppl_add_script_test(e2e_object_references e2e/object_references.sh)
cppl_add_script_test(e2e_selected_elements e2e/selected_elements.sh)
# The values of elements selected at a term (SPEC.md STORAGE-010).
cppl_add_script_test(e2e_element_values e2e/element_values.sh)
cppl_add_script_test(e2e_selected_references e2e/selected_references.sh)
cppl_add_script_test(e2e_range_elements e2e/range_elements.sh)
cppl_add_script_test(e2e_refined_references e2e/refined_references.sh)
cppl_add_script_test(e2e_downcasts e2e/downcasts.sh)
cppl_add_script_test(e2e_rtti e2e/rtti.sh)
cppl_add_script_test(e2e_verified_observations e2e/verified_observations.sh)
cppl_add_script_test(e2e_contract_boundaries e2e/contract_boundaries.sh)
# Whole struct values initialized, passed, returned and assigned
# (TRUST.md TCB-AGGREGATE-001).
cppl_add_script_test(e2e_struct_values e2e/struct_values.sh)
# Member arrays of the implicit object and objects a reference parameter
# designates, followed member by member (TRUST.md TCB-AGGREGATE-003).
cppl_add_script_test(e2e_member_storage e2e/member_storage.sh)

# Contracts across translation units, through verification interfaces
# (SPEC.md XTU-*, RFC 0017).
cppl_add_script_test(e2e_cross_tu e2e/cross_tu.sh)
cppl_add_script_test(negative_cross_tu negative/cross_tu.sh)
# Laws proven in one unit and stated in another, whose evidence the importing
# unit's kernel checks (SPEC.md TU-004, LAW-007).
cppl_add_script_test(e2e_law_exchange e2e/law_exchange.sh)
cppl_add_script_test(e2e_named_modules e2e/named_modules.sh)
cppl_add_script_test(negative_module_exports negative/module_exports.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_imported_offsets e2e/imported_offsets.sh)
cppl_add_script_test(negative_imported_offsets negative/imported_offsets.sh)
# A unit that imports a Clang module has Clang build that module on a thread of
# its own, where LLVM installs a signal stack it allocated. On Linux
# AddressSanitizer keeps a signal stack for every thread as well and, when the
# thread ends, unmaps the one installed: LLVM's, which was never mapped, so the
# run dies inside the sanitizer's runtime. Its signal stack is switched off for
# these two tests alone. It only serves the report of a stack overflow; every
# check of the sanitizer stays.
if(CPPL_ENABLE_ASAN)
    set_property(TEST e2e_imported_offsets negative_imported_offsets APPEND PROPERTY ENVIRONMENT_MODIFICATION
                 "ASAN_OPTIONS=string_append::use_sigaltstack=0")
endif()
add_test(NAME e2e_math_library
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/e2e_math_library"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/../tools/math/check.sh"
                 $<TARGET_FILE:cppl> $<TARGET_FILE:cppl-recheck> "${CPPL_TEST_WORK}/e2e_math_library")
set_tests_properties(e2e_math_library PROPERTIES LABELS "e2e;script" TIMEOUT ${CPPL_TEST_TIMEOUT}
                     PROCESSORS ${CPPL_TEST_JOBS} ENVIRONMENT "CPPL_MATH_JOBS=${CPPL_TEST_JOBS}")
# Under AddressSanitizer the unit that holds the whole library takes about 3950
# CPU seconds in one process and the test some 70 minutes, past both bounds
# every other test keeps. This one is given twice the CPU budget
# (support/bounded.sh) and the longest timeout; nothing else is.
if(CPPL_ENABLE_ASAN)
    set_tests_properties(e2e_math_library PROPERTIES TIMEOUT 7200)
    set_property(TEST e2e_math_library APPEND PROPERTY ENVIRONMENT "CPPL_ASAN_MATH_LIBRARY=1")
endif()
# Offline specialization is candidate discovery only. The driver accepts
# source Laws without selecting an alternate verification mode.
add_executable(cppl_math_test_expand e2e/math_expand.cpp)
target_link_libraries(cppl_math_test_expand PRIVATE cppl_driver)
cppl_add_script_test(e2e_math_schemas e2e/math_schemas.sh
                     $<TARGET_FILE:cppl-recheck> $<TARGET_FILE:cppl_math_test_expand>)
cppl_add_script_test(e2e_typed_laws e2e/typed_laws.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_math_domains e2e/math_domains.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_collection_notation e2e/collection_notation.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_collection_constructions e2e/collection_constructions.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_collection_literals e2e/collection_literals.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_collection_terms e2e/collection_terms.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_typed_conversions e2e/typed_conversions.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_math_types e2e/math_types.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_typed_quotients e2e/typed_quotients.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(negative_typed_quotients negative/typed_quotients.sh)
cppl_add_script_test(e2e_math_proof_bindings e2e/math_proof_bindings.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_math_value_bindings e2e/math_value_bindings.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_math_proof_statements e2e/math_proof_statements.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_math_proof_induction e2e/math_proof_induction.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_math_proof_bool_cases e2e/math_proof_bool_cases.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_math_selected_facts e2e/math_selected_facts.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_math_cited_laws e2e/math_cited_laws.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_math_sequence_equality e2e/math_sequence_equality.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_math_stated_equations e2e/math_stated_equations.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_math_law_reading e2e/math_law_reading.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_math_scopes e2e/math_scopes.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_typed_law_exchange e2e/typed_law_exchange.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(e2e_math_proof_grammar e2e/math_proof_grammar.sh $<TARGET_FILE:cppl-recheck>)
# The abstract algebra and orders of <cppl/algebra.hpp>, proven once and
# applied at concrete carriers (SPEC.md SCHEMA-067, SCHEMA-070).
cppl_add_script_test(e2e_math_algebra e2e/math_algebra.sh $<TARGET_FILE:cppl-recheck>)
# Set and sequence Laws of <cppl/collection_algebra.hpp> as instances of the
# abstract order Laws (SPEC.md CXXTYPE-016, SCHEMA-067).
cppl_add_script_test(e2e_math_collection_algebra e2e/math_collection_algebra.sh $<TARGET_FILE:cppl-recheck>)
# Vectors of <cppl/vector_algebra.hpp> inherit the algebra of their elements
# pointwise (SPEC.md SCHEMA-031, SCHEMA-070, CXXTYPE-016).
cppl_add_script_test(e2e_math_vector_algebra e2e/math_vector_algebra.sh $<TARGET_FILE:cppl-recheck>)
# Multisets of <cppl/multiset_algebra.hpp>: counts, the sub-multiset preorder
# and sums specified by their counts (SPEC.md SCHEMA-028, SCHEMA-070).
cppl_add_script_test(e2e_math_multiset_algebra e2e/math_multiset_algebra.sh $<TARGET_FILE:cppl-recheck>)
# Sequence constructions of <cppl/sequence_algebra.hpp>: sizes, reads, the
# involution of reverse and transform over the others (SPEC.md SCHEMA-085).
cppl_add_script_test(e2e_math_sequence_algebra e2e/math_sequence_algebra.sh $<TARGET_FILE:cppl-recheck>)
# Matrices of <cppl/matrix_algebra.hpp> as vectors of rows inherit the algebra
# of their elements (SPEC.md SCHEMA-031, SCHEMA-070).
cppl_add_script_test(e2e_math_matrix_algebra e2e/math_matrix_algebra.sh $<TARGET_FILE:cppl-recheck>)
# Finite set constructions of <cppl/set_algebra.hpp>: membership, the lattice
# equations of union and intersection, insert, erase and filter (SCHEMA-085).
cppl_add_script_test(e2e_math_set_algebra e2e/math_set_algebra.sh $<TARGET_FILE:cppl-recheck>)
# Finite map constructions of <cppl/map_algebra.hpp> over any key type with an
# equality decision: put, erase and keys (SPEC.md SCHEMA-028, SCHEMA-085).
cppl_add_script_test(e2e_math_map_algebra e2e/math_map_algebra.sh $<TARGET_FILE:cppl-recheck>)
# The rational numbers of <cppl/rational.hpp>, a quotient of fractions, as a
# dense Archimedean ordered field (SPEC.md SCHEMA-086 to SCHEMA-088, SCHEMA-096).
cppl_add_script_test(e2e_math_rational e2e/math_rational.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(negative_math_schemas negative/math_schemas.sh)
cppl_add_script_test(negative_connectives negative/connectives.sh)
cppl_add_script_test(negative_obsolete_connectives negative/obsolete_connectives.sh)
cppl_add_script_test(negative_single_syntax_errors negative/single_syntax_errors.sh)
cppl_add_script_test(negative_math_declaration_errors negative/math_declaration_errors.sh)
cppl_add_script_test(e2e_link_binding e2e/link_binding.sh)
cppl_add_script_test(negative_link_binding negative/link_binding.sh)
cppl_add_script_test(negative_link_binding_formats negative/link_binding_formats.sh)

if(TARGET cppl-lsp-bench)
    add_test(NAME e2e_lsp_bench
             COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/e2e_lsp_bench"
                     bash "${CMAKE_CURRENT_SOURCE_DIR}/e2e/lsp_bench.sh"
                     $<TARGET_FILE:cppl-lsp-bench> $<TARGET_FILE:cppl-lsp> "${CPPL_TEST_WORK}/e2e_lsp_bench")
    set_tests_properties(e2e_lsp_bench PROPERTIES LABELS "e2e;script" TIMEOUT ${CPPL_TEST_TIMEOUT})
endif()
# A command that compiles and links in one step validates the link it runs
# (SPEC.md BIND-004).
cppl_add_script_test(e2e_one_step_link e2e/one_step_link.sh)
cppl_add_script_test(negative_one_step_link negative/one_step_link.sh)
cppl_add_script_test(negative_shared_definitions negative/shared_definitions.sh $<TARGET_FILE:cppl-recheck>)
cppl_add_script_test(negative_linked_allocation negative/linked_allocation.sh $<TARGET_FILE:cppl-recheck>)
# Libraries bound to the records of the units they are built from (RFC 0032
# CLI-030): ELF static and shared libraries. On a host whose toolchain builds
# no ELF libraries these exit 77 and are reported skipped, never passed.
cppl_add_script_test(e2e_library_binding e2e/library_binding.sh)
cppl_add_script_test(negative_library_binding negative/library_binding.sh)
cppl_add_script_test(negative_interface_integrity negative/interface_integrity.sh)
cppl_add_script_test(negative_interface_fields negative/interface_fields.sh)

# Cross-TU contracts, member functions, signed arithmetic and the sequence
# models in one multi-unit parser-and-ledger program, with matched refused twins
# (fixtures/integration/, RFC 0017 to RFC 0020).
cppl_add_script_test(e2e_integration_ledger e2e/integration_ledger.sh)
cppl_add_script_test(negative_integration_ledger negative/integration_ledger.sh)
cppl_add_script_test(e2e_cross_feature e2e/cross_feature.sh)
cppl_add_script_test(negative_cross_feature negative/cross_feature.sh)
# The V1 cross-feature sweep: every mechanism of the release in one
# three-unit program, verified, run and erased in each standard, with a
# minimally mutated refused twin per mechanism (fixtures/v1_sweep/).
cppl_add_script_test(e2e_v1_sweep e2e/v1_sweep.sh)
cppl_add_script_test(negative_v1_sweep negative/v1_sweep.sh)

# One test for every scenario (fixtures/scenarios/), which states in itself what
# must be proven, what must not be and what must be refused (e2e/scenario.sh):
# `ctest -L scenario` runs them alone.
file(GLOB_RECURSE cppl_scenarios CONFIGURE_DEPENDS
     RELATIVE "${CMAKE_CURRENT_SOURCE_DIR}/fixtures/scenarios"
     "${CMAKE_CURRENT_SOURCE_DIR}/fixtures/scenarios/*.cpp")
list(FILTER cppl_scenarios EXCLUDE REGEX "\\.unit\\.cpp$")
foreach(scenario IN LISTS cppl_scenarios)
    string(REGEX REPLACE "\\.cpp$" "" test "scenario_${scenario}")
    string(REPLACE "/" "_" test "${test}")
    add_test(NAME ${test}
             COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/${test}"
                     bash "${CMAKE_CURRENT_SOURCE_DIR}/e2e/scenario.sh"
                     $<TARGET_FILE:cppl> "${CPPL_TEST_FIXTURES}/scenarios/${scenario}" "${CPPL_TEST_WORK}/${test}")
    set_tests_properties(${test} PROPERTIES
        LABELS "scenario;script"
        TIMEOUT ${CPPL_TEST_TIMEOUT})
endforeach()

# Erasure against programs written without C++L: runtime behaviour and code,
# native ABI across a translation-unit boundary, and source positions.
cppl_add_script_test(e2e_erasure_equivalence e2e/erasure_equivalence.sh)
foreach(group IN ITEMS providers programs)
    add_test(NAME e2e_erasure_equivalence_${group}
             COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/e2e_erasure_equivalence_${group}"
                     bash "${CMAKE_CURRENT_SOURCE_DIR}/e2e/erasure_equivalence.sh"
                     $<TARGET_FILE:cppl> "${CPPL_TEST_FIXTURES}" "${CPPL_TEST_WORK}/e2e_erasure_equivalence_${group}" "${CPPL_DEFAULT_CLANG}"
                     ${group})
    set_tests_properties(e2e_erasure_equivalence_${group} PROPERTIES
        LABELS "e2e;script"
        TIMEOUT ${CPPL_TEST_TIMEOUT})
    cppl_test_cases(e2e_erasure_equivalence_${group} "${CMAKE_CURRENT_SOURCE_DIR}/e2e/erasure_equivalence.sh")
endforeach()
cppl_add_script_test(e2e_abi_equivalence e2e/abi_equivalence.sh)
cppl_add_script_test(e2e_native_interop e2e/native_interop.sh)
cppl_add_script_test(e2e_c_interop e2e/c_interop.sh)
cppl_add_script_test(negative_c_interop negative/c_interop.sh)
cppl_add_tool_test(e2e_ffi_contracts e2e/ffi_contracts.sh cppl-vir)
cppl_add_script_test(e2e_ffi_platform e2e/ffi_platform.sh)
cppl_add_script_test(e2e_jni e2e/foreign_runtime.sh jni)
cppl_add_script_test(e2e_napi e2e/foreign_runtime.sh napi)
cppl_add_script_test(e2e_wasm e2e/wasm.sh object)
cppl_add_script_test(e2e_wasm_runtime e2e/wasm.sh runtime)

cppl_add_script_test(e2e_erasure_source_mapping e2e/erasure_source_mapping.sh)
cppl_add_script_test(e2e_erasure_directives e2e/erasure_directives.sh)
cppl_add_script_test(e2e_erasure_positions e2e/erasure_positions.sh)
cppl_add_script_test(negative_erasure negative/erasure.sh)
# Headers shared with native C, Objective-C, C++ and Objective-C++ consumers:
# the erased header, its native compiles and callers, and every header and
# command it refuses (SPEC.md TU-005 to TU-010, RFC 0032 CLI-032).
cppl_add_script_test(e2e_erased_headers e2e/erased_headers.sh)
cppl_add_script_test(negative_erased_headers negative/erased_headers.sh)
cppl_add_script_test(negative_proof_instantiation negative/proof_instantiation.sh)

cppl_add_script_test(negative_broken_implementation negative/broken_implementation.sh)
cppl_add_script_test(negative_unproven_dependencies negative/unproven_dependencies.sh)
cppl_add_script_test(negative_written_proofs negative/written_proofs.sh)
cppl_add_script_test(negative_refused_declarations negative/refused_declarations.sh)
# Every accepted fixture has a refused twin, the same program with one thing false.
cppl_add_script_test(negative_refused_twins negative/refused_twins.sh)
cppl_add_script_test(negative_verified_functions negative/verified_functions.sh)
cppl_add_script_test(negative_verified_calls negative/verified_calls.sh)
cppl_add_script_test(negative_verified_paths negative/verified_paths.sh)
cppl_add_script_test(negative_verified_locals negative/verified_locals.sh)
cppl_add_script_test(e2e_uninitialized_locals e2e/uninitialized_locals.sh)
cppl_add_script_test(negative_uninitialized_locals negative/uninitialized_locals.sh)
cppl_add_script_test(e2e_nested_effects e2e/nested_effects.sh)
cppl_add_script_test(negative_nested_effects negative/nested_effects.sh)
cppl_add_script_test(e2e_nested_effects_adversarial e2e/nested_effects_adversarial.sh)
cppl_add_script_test(negative_nested_effects_adversarial negative/nested_effects_adversarial.sh)
cppl_add_script_test(e2e_braced_arguments e2e/braced_arguments.sh)
cppl_add_script_test(negative_braced_arguments negative/braced_arguments.sh)
cppl_add_script_test(e2e_indexed_calls e2e/indexed_calls.sh)
cppl_add_script_test(negative_indexed_calls negative/indexed_calls.sh)
cppl_add_script_test(e2e_sequenced_calls e2e/sequenced_calls.sh)
cppl_add_script_test(negative_sequenced_calls negative/sequenced_calls.sh)
cppl_add_script_test(e2e_distinct_references e2e/distinct_references.sh)
cppl_add_script_test(negative_distinct_references negative/distinct_references.sh)
cppl_add_script_test(e2e_pointee_values e2e/pointee_values.sh)
cppl_add_script_test(negative_pointee_values negative/pointee_values.sh)
cppl_add_script_test(e2e_out_parameters e2e/out_parameters.sh)
cppl_add_script_test(negative_out_parameters negative/out_parameters.sh)
cppl_add_script_test(e2e_goto_statements e2e/goto_statements.sh)
cppl_add_script_test(negative_goto_statements negative/goto_statements.sh)
cppl_add_script_test(e2e_braced_values e2e/braced_values.sh)
cppl_add_script_test(negative_braced_values negative/braced_values.sh)
cppl_add_script_test(e2e_brace_elision e2e/brace_elision.sh)
cppl_add_script_test(negative_brace_elision negative/brace_elision.sh)
cppl_add_script_test(e2e_loop_variables e2e/loop_variables.sh)
cppl_add_script_test(negative_loop_variables negative/loop_variables.sh)
cppl_add_script_test(e2e_refined_objects e2e/refined_objects.sh)
cppl_add_script_test(negative_refined_objects negative/refined_objects.sh)
cppl_add_script_test(e2e_control_effects_adversarial e2e/control_effects_adversarial.sh)
cppl_add_script_test(negative_control_effects_adversarial negative/control_effects_adversarial.sh)
cppl_add_script_test(negative_entry_values_adversarial negative/entry_values_adversarial.sh)
cppl_add_script_test(negative_fail_closed_adversarial negative/fail_closed_adversarial.sh)
cppl_add_script_test(negative_assignment_order_adversarial negative/assignment_order_adversarial.sh)
cppl_add_script_test(negative_constructor_adversarial negative/constructor_adversarial.sh)
cppl_add_script_test(negative_labels_conditions_adversarial negative/labels_conditions_adversarial.sh)
cppl_add_script_test(negative_virtual_dispatch_adversarial negative/virtual_dispatch_adversarial.sh)
cppl_add_script_test(negative_integer_domains_adversarial negative/integer_domains_adversarial.sh)
cppl_add_script_test(e2e_objects_adversarial e2e/objects_adversarial.sh)
cppl_add_script_test(negative_objects_adversarial negative/objects_adversarial.sh)
cppl_add_script_test(e2e_unsafe_exits_adversarial e2e/unsafe_exits_adversarial.sh)
cppl_add_script_test(negative_unsafe_exits_adversarial negative/unsafe_exits_adversarial.sh)
cppl_add_script_test(e2e_nonlinear_adversarial e2e/nonlinear_adversarial.sh)
cppl_add_script_test(negative_nonlinear_adversarial negative/nonlinear_adversarial.sh)
cppl_add_script_test(e2e_conditions_adversarial e2e/conditions_adversarial.sh)
cppl_add_script_test(negative_conditions_adversarial negative/conditions_adversarial.sh)
cppl_add_script_test(e2e_member_forms_adversarial e2e/member_forms_adversarial.sh)
cppl_add_script_test(negative_member_forms_adversarial negative/member_forms_adversarial.sh)
cppl_add_script_test(e2e_destructor_casts_adversarial e2e/destructor_casts_adversarial.sh)
cppl_add_script_test(negative_destructor_casts_adversarial negative/destructor_casts_adversarial.sh)
cppl_add_script_test(e2e_brace_elision_adversarial e2e/brace_elision_adversarial.sh)
cppl_add_script_test(negative_brace_elision_adversarial negative/brace_elision_adversarial.sh)
cppl_add_script_test(e2e_unsafe_routes_adversarial e2e/unsafe_routes_adversarial.sh)
cppl_add_script_test(negative_unsafe_routes_adversarial negative/unsafe_routes_adversarial.sh)
cppl_add_script_test(e2e_hidden_routes_adversarial e2e/hidden_routes_adversarial.sh)
cppl_add_script_test(negative_hidden_routes_adversarial negative/hidden_routes_adversarial.sh)
cppl_add_script_test(e2e_fold_adversarial e2e/fold_adversarial.sh)
cppl_add_script_test(negative_fold_adversarial negative/fold_adversarial.sh)
cppl_add_script_test(e2e_out_parameter_adversarial e2e/out_parameter_adversarial.sh)
cppl_add_script_test(negative_out_parameter_adversarial negative/out_parameter_adversarial.sh)
cppl_add_script_test(e2e_closed_routes_adversarial e2e/closed_routes_adversarial.sh)
cppl_add_script_test(negative_closed_routes_adversarial negative/closed_routes_adversarial.sh)
cppl_add_script_test(e2e_instantiated_routes_adversarial e2e/instantiated_routes_adversarial.sh)
cppl_add_script_test(negative_instantiated_routes_adversarial negative/instantiated_routes_adversarial.sh)
cppl_add_script_test(e2e_three_way e2e/three_way.sh)
cppl_add_script_test(negative_three_way negative/three_way.sh)
cppl_add_script_test(e2e_structured_bindings e2e/structured_bindings.sh)
cppl_add_script_test(negative_structured_bindings negative/structured_bindings.sh)
cppl_add_script_test(negative_verified_loops negative/verified_loops.sh)
cppl_add_script_test(negative_switch_statements negative/switch_statements.sh)
cppl_add_script_test(negative_likelihood_attributes negative/likelihood_attributes.sh)
cppl_add_script_test(negative_head_initializers negative/head_initializers.sh)
cppl_add_script_test(negative_if_statements negative/if_statements.sh)
cppl_add_script_test(negative_conditions negative/conditions.sh)
cppl_add_script_test(negative_conditional_locals negative/conditional_locals.sh)
cppl_add_script_test(negative_verified_methods negative/verified_methods.sh)
cppl_add_script_test(negative_const_access_paths negative/const_access_paths.sh)
cppl_add_script_test(negative_virtual_functions negative/virtual_functions.sh)
# What the implementation declares, and what a third party's system header does.
cppl_add_script_test(negative_third_party_headers negative/third_party_headers.sh)
cppl_add_script_test(negative_constructors negative/constructors.sh)
cppl_add_script_test(negative_destructors negative/destructors.sh)
cppl_add_script_test(negative_base_conversion negative/base_conversion.sh)
cppl_add_script_test(negative_multiple_inheritance negative/multiple_inheritance.sh)
cppl_add_script_test(negative_base_objects negative/base_objects.sh)
cppl_add_script_test(negative_object_references negative/object_references.sh)
cppl_add_script_test(negative_selected_elements negative/selected_elements.sh)
cppl_add_script_test(negative_element_values negative/element_values.sh)
cppl_add_script_test(negative_selected_references negative/selected_references.sh)
cppl_add_script_test(negative_range_elements negative/range_elements.sh)
cppl_add_script_test(negative_refined_references negative/refined_references.sh)
cppl_add_script_test(negative_downcasts negative/downcasts.sh)
cppl_add_script_test(negative_contract_boundaries negative/contract_boundaries.sh)

cppl_add_script_test(negative_struct_values negative/struct_values.sh)
cppl_add_script_test(negative_member_storage negative/member_storage.sh)
# A signed index proven only below the extent, in every subscript form (TRUST.md 36.4).
cppl_add_script_test(negative_negative_indices negative/negative_indices.sh)

cppl_add_script_test(integration_header_law integration/header_law.sh)
cppl_add_script_test(integration_source_identity integration/source_identity.sh)
cppl_add_script_test(integration_determinism integration/determinism.sh)
cppl_add_script_test(integration_parallel_verification integration/parallel_verification.sh)
cppl_add_script_test(integration_signalled_compiler integration/signalled_compiler.sh)
cppl_add_script_test(integration_report_streams integration/report_streams.sh)
cppl_add_script_test(integration_driver_inputs integration/driver_inputs.sh)
cppl_add_script_test(integration_sdk_options integration/sdk_options.sh)
cppl_add_script_test(integration_handed_options integration/handed_options.sh)

# Linux x86-64 profile in STATUS.md. In the release preset every runtime
# must run. Portable builds report missing SDKs and backends as skips.
option(CPPL_REQUIRE_LINUX_INTEROP "Fail when a Linux integration runtime is unavailable" OFF)
set(cppl_runtime_tests e2e_c_interop e2e_objective_cpp_libraries e2e_library_binding negative_library_binding
    e2e_jni e2e_napi e2e_wasm e2e_wasm_runtime e2e_ffi_platform)
if(NOT CPPL_REQUIRE_LINUX_INTEROP)
    set_tests_properties(${cppl_runtime_tests} PROPERTIES SKIP_RETURN_CODE 77)
    if(NOT CPPL_REQUIRE_APPLE_INTEROP)
        set_tests_properties(e2e_objective_cpp_programs PROPERTIES SKIP_RETURN_CODE 77)
    endif()
endif()

# Select the compiled tests and their build dependencies together. Script
# tests in this profile all use the same driver.
set(cppl_interop_units
    unit_resource_models_test unit_resource_summaries_test
    lsp_compile_commands_test lsp_fixtures_test unit_header_erasure_test
    unit_abi_snapshot_test unit_arithmetic_test unit_driver_languages_test unit_driver_options_test
    unit_driver_arguments_test unit_lexer_test unit_words_test unit_objective_cpp_recognition_test
    unit_projection_test unit_trust_report_test
    unit_law_coverage_test)
add_custom_target(cppl_cpp_integration DEPENDS cppl cppl-vir cppl-recheck ${cppl_interop_units})
set_property(TEST ${cppl_interop_units} ${cppl_runtime_tests}
    e2e_objective_cpp_programs negative_interface_integrity negative_interface_fields
    conformance_ordinary_cpp conformance_contextual_identifiers conformance_standard_modes
    conformance_words_as_cpp conformance_target_standard_isolation
    e2e_library_model_configuration
    negative_analysis_target e2e_character_types e2e_verified_templates negative_template_identity
    e2e_operator_calls negative_operator_calls e2e_cross_tu negative_cross_tu
    e2e_exceptions negative_exceptions e2e_exceptional_flow negative_exceptional_flow
    e2e_exception_handlers negative_exception_handlers negative_noexcept_bodies
    e2e_caught_objects negative_caught_objects
    e2e_bound_members negative_bound_members
    e2e_disjunction e2e_rtti e2e_downcasts negative_downcasts
    e2e_verified_observations negative_lambdas e2e_safety_subset
    e2e_named_modules e2e_law_exchange e2e_typed_laws
    e2e_contract_boundaries negative_contract_boundaries e2e_native_interop e2e_abi_equivalence
    e2e_ffi_contracts negative_c_interop integration_driver_inputs integration_sdk_options
    integration_handed_options
    e2e_erased_headers negative_erased_headers e2e_erasure_source_mapping e2e_erasure_positions
    e2e_trust_report_json e2e_objective_cpp e2e_objective_cpp_arc e2e_objective_cpp_c_linkage
    negative_objective_cpp negative_objective_cpp_interfaces negative_objective_c_in_checked_code
    negative_linkage_specification
    APPEND PROPERTY LABELS cpp_integration)

# Check citations against enabled tests in this profile. A script on
# disk or a test registered only for another profile is insufficient.
get_property(cppl_registered_tests DIRECTORY PROPERTY TESTS)
set(cppl_profile_tests)
foreach(test IN LISTS cppl_registered_tests)
    get_test_property(${test} LABELS labels)
    if("cpp_integration" IN_LIST labels)
        get_test_property(${test} DISABLED disabled)
        if(NOT disabled)
            list(APPEND cppl_profile_tests "${test}")
        endif()
    endif()
endforeach()
list(JOIN cppl_profile_tests "," cppl_profile_names)
add_test(NAME architecture_cpp_coverage
         COMMAND bash "${CPPL_BOUNDED}" awk -v "selected=${cppl_profile_names}"
                 -f "${CMAKE_CURRENT_SOURCE_DIR}/architecture/cpp_coverage.awk" "${CMAKE_SOURCE_DIR}/docs/STATUS.md")
set_tests_properties(architecture_cpp_coverage PROPERTIES
    LABELS "architecture;script;cpp_integration"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

add_test(NAME architecture_spec_rules
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/architecture_spec_rules"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/architecture/spec_rules.sh"
                 "$<TARGET_FILE:cppl-spec-rules>" "${CMAKE_SOURCE_DIR}" "${CPPL_TEST_WORK}/architecture_spec_rules")
set_tests_properties(architecture_spec_rules PROPERTIES
    LABELS "architecture;script;grammar"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

add_test(NAME architecture_grammar_coverage
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/architecture_grammar_coverage"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/architecture/grammar_coverage.sh"
                 "$<TARGET_FILE:cppl-spec-rules>" "${CMAKE_SOURCE_DIR}" "${CPPL_TEST_WORK}/architecture_grammar_coverage")
set_tests_properties(architecture_grammar_coverage PROPERTIES
    LABELS "architecture;script;grammar"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

# Run the exact suites cited by the coverage table with ctest -L grammar.
# Verify registration in the active configuration as well as in the sources.
function(cppl_grammar_tests table)
    set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${table}")
    file(STRINGS "${table}" rows)
    set(suites)
    foreach(row IN LISTS rows)
        if(row MATCHES "^production\t")
            continue()
        endif()
        string(REPLACE "\t" ";" fields "${row}")
        list(GET fields 9 positive)
        list(GET fields 10 negative)
        list(GET fields 11 units)
        if(NOT units STREQUAL "-")
            string(REPLACE "," ";" units "${units}")
            list(APPEND suites ${units})
        endif()
        string(REPLACE "," ";" positive "${positive}")
        string(REPLACE "," ";" negative "${negative}")
        # `valid_law` names e2e_valid_law; any other registered test is named in full.
        foreach(suite IN LISTS positive)
            if(TEST "e2e_${suite}")
                list(APPEND suites "e2e_${suite}")
            else()
                list(APPEND suites "${suite}")
            endif()
        endforeach()
        foreach(suite IN LISTS negative)
            if(TEST "negative_${suite}")
                list(APPEND suites "negative_${suite}")
            else()
                list(APPEND suites "${suite}")
            endif()
        endforeach()
    endforeach()
    list(REMOVE_DUPLICATES suites)
    foreach(suite IN LISTS suites)
        if(NOT TEST "${suite}")
            message(FATAL_ERROR "Unregistered grammar regression ${suite}")
        endif()
        set_property(TEST "${suite}" APPEND PROPERTY LABELS grammar)
    endforeach()
endfunction()
cppl_grammar_tests("${CMAKE_SOURCE_DIR}/docs/agent/GRAMMAR_COVERAGE.tsv")

# The C++ safety table in STATUS.md. Keep the existing labels, limits,
# scratch directories and resource budgets of each suite.
foreach(suite IN ITEMS
        signed_arithmetic compound_integer_types quotient_bounds unsigned_quotients
        bit_bounds bit_operations bit_operations_adversarial
        uninitialized_locals out_parameters verified_calls verified_storage
        memory_capabilities nullable_capabilities pointer_updates containers
        member_storage object_references selected_elements element_values selected_references reference_results
        refined_references destructors
        destructor_casts_adversarial downcasts enum_casts standard_library
        sequence_attacks sequence_generations sequence_boundaries
        static_storage concurrency)
    set_property(TEST e2e_${suite} negative_${suite} APPEND PROPERTY LABELS cpp_safety)
endforeach()
set_property(TEST e2e_safety_subset negative_subset_boundaries negative_refused_twins
                  e2e_object_lifetimes e2e_shift_modes negative_casts APPEND PROPERTY LABELS cpp_safety)

# Entry requests supply access to verified bodies. Exercise them alongside
# ordinary grants, and expose the full reporting and persistence checks separately.
set_property(TEST e2e_trusted_assumptions e2e_trust_closure negative_trusted_dependencies
             APPEND PROPERTY LABELS cpp_safety trusted_memory)
set_property(TEST unit_contracts_test unit_vir_archive_test unit_trust_closure_test
                  unit_trust_report_test unit_cross_unit_contracts_test
                  unit_memory_safety_test unit_interface_safety_test
                  e2e_memory_safety_profile e2e_trust_report_json negative_nullable_capabilities
             APPEND PROPERTY LABELS trusted_memory)

# MSP-038 refuses configurations read by the Clang driver. Homebrew
# supplies the SDK through a default configuration. Give these profile
# tests the SDK directly, retaining the explicit --config refusal case.
# The refused-twins manifest also selects both memory profiles.
if(APPLE)
    set_property(TEST e2e_dev_reports e2e_memory_safety_profile e2e_library_model_configuration
                      e2e_trusted_assumptions negative_resource_intrinsics negative_taken_symbols negative_refused_twins
                 APPEND PROPERTY ENVIRONMENT "CLANG_NO_DEFAULT_CONFIG=1" "SDKROOT=${CPPL_CLANG_TIDY_SYSROOT}")
endif()

add_test(NAME architecture_dependency_boundaries
         COMMAND bash "${CPPL_BOUNDED}" bash "${CMAKE_CURRENT_SOURCE_DIR}/architecture/dependency_boundaries.sh"
                 "${CMAKE_SOURCE_DIR}/kernel" "$<TARGET_FILE:cppl_kernel>" "$<TARGET_FILE:cppl_kernel_derived>")
set_tests_properties(architecture_dependency_boundaries PROPERTIES
    LABELS "architecture;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

add_test(NAME architecture_kernel_boundary_fixtures
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/architecture_kernel_boundary_fixtures"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/architecture/kernel_boundary_fixtures.sh"
                 "${CMAKE_CURRENT_SOURCE_DIR}/architecture/dependency_boundaries.sh"
                 "${CPPL_TEST_WORK}/architecture_kernel_boundary_fixtures" "$<TARGET_FILE:cppl_kernel>")
set_tests_properties(architecture_kernel_boundary_fixtures PROPERTIES
    LABELS "architecture;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

# The rechecker trusts the kernel and nothing else of the compiler (TRUST.md
# "Independent rechecking").
add_test(NAME architecture_recheck_boundary
         COMMAND bash "${CPPL_BOUNDED}" bash "${CMAKE_CURRENT_SOURCE_DIR}/architecture/recheck_boundary.sh"
                 "${CMAKE_SOURCE_DIR}" "$<TARGET_FILE:cppl-recheck>")
set_tests_properties(architecture_recheck_boundary PROPERTIES
    LABELS "architecture;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

# The examples of the AI toolkit (ai/README.md), and that its check of them is one.
if(NOT WIN32)
    add_test(NAME e2e_ai_examples
             COMMAND bash "${CPPL_BOUNDED}" "${CMAKE_COMMAND}" -E env "CPPL=$<TARGET_FILE:cppl>"
                     sh "${CMAKE_SOURCE_DIR}/ai/check-examples.sh")
    add_test(NAME ci_ai_toolkit
             COMMAND bash "${CPPL_BOUNDED}" sh "${CMAKE_SOURCE_DIR}/ai/tests/self-test.sh")
    set_tests_properties(e2e_ai_examples PROPERTIES LABELS "e2e;script" TIMEOUT ${CPPL_TEST_TIMEOUT})
    cppl_add_script_test(e2e_starter_cmake e2e/starter_cmake.sh)
    set_property(TEST e2e_starter_cmake PROPERTY ENVIRONMENT 
        "CPPL_GENERATOR=${CMAKE_GENERATOR};CPPL_CMAKE=${CMAKE_COMMAND};CPPL_CTEST=${CMAKE_CTEST_COMMAND}")
    set_tests_properties(ci_ai_toolkit PROPERTIES LABELS "ci;script" TIMEOUT ${CPPL_TEST_TIMEOUT})
endif()

# The developer tools are clients of the compiler, not parts of it.
if(NOT WIN32)
    add_test(NAME architecture_devtools_boundary
             COMMAND bash "${CPPL_BOUNDED}" bash "${CMAKE_CURRENT_SOURCE_DIR}/architecture/devtools_boundary.sh"
                     ${CPPL_DEVELOPER_TOOLS})
    set_tests_properties(architecture_devtools_boundary PROPERTIES
        LABELS "architecture;script"
        TIMEOUT ${CPPL_TEST_TIMEOUT})
endif()

# The resource checker, and the library models it reviews asserted summaries
# against, depend on the kernel alone, never on a producer of certificates
# (TRUST.md 15.1, RFC 0031 MSP-048).
add_test(NAME architecture_resource_boundary
         COMMAND bash "${CPPL_BOUNDED}" bash "${CMAKE_CURRENT_SOURCE_DIR}/architecture/resource_boundary.sh"
                 "${CMAKE_SOURCE_DIR}" "$<TARGET_FILE:cppl_resource>" "$<TARGET_FILE:cppl_resource_models>")
set_tests_properties(architecture_resource_boundary PROPERTIES
    LABELS "architecture;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

# Trees built for that check show what it refuses: another component's header,
# by its path or by a bare name, and a private header from a directory other
# than the including file's own.
add_test(NAME architecture_resource_boundary_fixtures
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/architecture_resource_boundary_fixtures"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/architecture/resource_boundary_fixtures.sh"
                 "${CMAKE_CURRENT_SOURCE_DIR}/architecture/resource_boundary.sh"
                 "${CPPL_TEST_WORK}/architecture_resource_boundary_fixtures")
set_tests_properties(architecture_resource_boundary_fixtures PROPERTIES
    LABELS "architecture;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

# The verifier semantics digest follows every semantic source and nothing else,
# and every source is classified (cmake/VerifierSemanticsSources.cmake, TRUST.md
# TCB-XTU-008).
add_test(NAME architecture_verifier_semantics
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/architecture_verifier_semantics"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/architecture/verifier_semantics.sh"
                 "${CMAKE_SOURCE_DIR}" "${CPPL_TEST_WORK}/architecture_verifier_semantics" "${CMAKE_COMMAND}")
set_tests_properties(architecture_verifier_semantics PROPERTIES
    LABELS "architecture;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

# The mechanized model of the kernel states the core the kernel implements,
# with as many term, primitive and evidence formers (docs/KERNEL.md 17).
add_test(NAME architecture_formal_model
         COMMAND bash "${CPPL_BOUNDED}" bash "${CMAKE_CURRENT_SOURCE_DIR}/architecture/formal_model.sh"
                 "${CMAKE_SOURCE_DIR}")
set_tests_properties(architecture_formal_model PROPERTIES
    LABELS "architecture;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

add_test(NAME architecture_m7_readme_stats
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/architecture_m7_readme_stats"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/architecture/m7_readme_stats.sh"
                 "${CMAKE_SOURCE_DIR}" "${CPPL_TEST_WORK}/architecture_m7_readme_stats")
set_tests_properties(architecture_m7_readme_stats PROPERTIES
    LABELS "architecture;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

add_test(NAME formal_replay_build_snapshot
         COMMAND bash "${CPPL_BOUNDED}" bash
                 "${CMAKE_CURRENT_SOURCE_DIR}/formal/replay_build_snapshot.sh")
set_tests_properties(formal_replay_build_snapshot PROPERTIES
    LABELS "formal;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

cppl_add_unit_test(unit_evidence_authority_test unit/evidence_authority_test.cpp)
target_link_libraries(unit_evidence_authority_test PRIVATE cppl_driver)

cppl_add_unit_test(unit_code_meaning_test unit/code_meaning_test.cpp)
target_include_directories(unit_code_meaning_test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/../compiler/driver/src)
target_link_libraries(unit_code_meaning_test PRIVATE cppl_driver)

add_test(NAME formal_capture_ledgers
         COMMAND bash "${CPPL_BOUNDED}" bash
                 "${CMAKE_CURRENT_SOURCE_DIR}/formal/capture_ledgers.sh")
set_tests_properties(formal_capture_ledgers PROPERTIES
    LABELS "formal;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

# The model itself, compiled by Rocq, with every theorem resting on no axiom.
# CI's Formal model job installs Rocq and runs the same script.
find_program(CPPL_ROCQ_EXECUTABLE NAMES rocq)
if(CPPL_ROCQ_EXECUTABLE)
    set(model_dir "${CPPL_TEST_WORK}/formal")
    set(model_environment "ROCQ=${CPPL_ROCQ_EXECUTABLE}")
    if(CPPL_BUILD_COQ_REPLAY)
        set(model_dir "${CPPL_REPLAY_MODEL_DIR}")
        # rocq -config reports OCAMLFIND. Use the same tool path as both
        # extractions so revalidation checks the objects they actually used.
        list(APPEND model_environment "OCAMLFIND=${CPPL_ROCQ_OCAMLFIND}")
    endif()
    add_test(NAME formal_kernel_model
             COMMAND ${CPPL_BOUNDED_PREFIX} ${CMAKE_COMMAND} -E env ${model_environment}
                     sh "${CMAKE_SOURCE_DIR}/tools/formal/check.sh" "${model_dir}")
    set_tests_properties(formal_kernel_model PROPERTIES
        LABELS "formal;kernel"
        TIMEOUT ${CPPL_TEST_TIMEOUT})
endif()

add_test(NAME architecture_draft_boundaries
         COMMAND bash "${CPPL_BOUNDED}" bash "${CMAKE_CURRENT_SOURCE_DIR}/architecture/draft_boundaries.sh"
                 "${CMAKE_SOURCE_DIR}")
set_tests_properties(architecture_draft_boundaries PROPERTIES
    LABELS "architecture;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

# The installed tools, used from a fresh, relocated prefix in a clean
# environment, and the release archive with its checksum (docs/INSTALL.md).
if(CPPL_ENABLE_ASAN OR CPPL_ENABLE_UBSAN OR CPPL_ENABLE_TSAN OR CPPL_BUILD_FUZZERS)
    set(CPPL_INSTALLED_BUILD_KIND instrumented)
else()
    set(CPPL_INSTALLED_BUILD_KIND plain)
endif()
add_test(NAME integration_installed_package
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/integration_installed_package"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/integration/installed_package.sh"
                 "${CMAKE_COMMAND}" "${CMAKE_CPACK_COMMAND}" "${CMAKE_BINARY_DIR}" "${CMAKE_SOURCE_DIR}"
                 "${CPPL_TEST_WORK}/integration_installed_package" "${CPPL_INSTALLED_BUILD_KIND}")
set_tests_properties(integration_installed_package PROPERTIES
    LABELS "integration;package;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

# `cppl --cppl-version` is the record a release is traced by: complete,
# reproducible, and refused rather than guessed when the driver cannot answer.
add_test(NAME integration_release_metadata
         COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/integration_release_metadata"
                 bash "${CMAKE_CURRENT_SOURCE_DIR}/integration/release_metadata.sh"
                 $<TARGET_FILE:cppl> "${CMAKE_SOURCE_DIR}" "${CPPL_TEST_WORK}/integration_release_metadata" "${CPPL_DEFAULT_CLANG}"
                 "${CMAKE_COMMAND}")
set_tests_properties(integration_release_metadata PROPERTIES
    LABELS "integration;script"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

# The executables C++L ships carry the mitigations cmake/Hardening.cmake asks
# for. A target that stops linking cppl_project_options would lose them
# without a build error, so the linked files are read. Windows reports its
# mitigations in a form this reader does not parse yet.
if(CPPL_ENABLE_HARDENING AND NOT WIN32)
    cppl_find_llvm_tool(CPPL_LLVM_READOBJ llvm-readobj)
    cppl_find_llvm_tool(CPPL_LLVM_NM llvm-nm)

    add_test(NAME architecture_hardening
             COMMAND bash "${CPPL_BOUNDED}" bash "${CMAKE_CURRENT_SOURCE_DIR}/architecture/hardening.sh"
                     "${CPPL_LLVM_READOBJ}" "${CPPL_LLVM_NM}"
                     $<TARGET_FILE:cppl> $<TARGET_FILE:cppl-lsp> $<TARGET_FILE:cppl-format>
                     $<TARGET_FILE:cppl-spec-rules>
                     ${CPPL_DEVELOPER_TOOLS})
    set_tests_properties(architecture_hardening PROPERTIES
        LABELS "architecture;script"
        TIMEOUT ${CPPL_TEST_TIMEOUT})
endif()

add_subdirectory(fuzz)

# The repository checks are CMake scripts, so they run under CTest like
# anything else. Registering them here means a plain `ctest` catches a
# committed host path, a broken preset convention, a local CI run that no
# longer runs what the workflow runs or a C++ file over 1000 lines, rather than
# that depending on someone remembering to run `make ci-checks` (AGENTS.md 40).
foreach(check IN ITEMS HostPaths PresetLayout WorkflowSteps FrozenDocuments FileLength)
    string(TOLOWER "ci_${check}" check_test)

    add_test(NAME ${check_test}
             COMMAND ${CPPL_BOUNDED_PREFIX} "${CMAKE_COMMAND}" -P
                     "${CMAKE_SOURCE_DIR}/cmake/ci/Check${check}.cmake")

    set_tests_properties(${check_test} PROPERTIES
        LABELS "ci;repository"
        TIMEOUT ${CPPL_TEST_TIMEOUT})
endforeach()

add_test(NAME ci_frozendocuments_fixtures
         COMMAND ${CPPL_BOUNDED_PREFIX} "${CMAKE_COMMAND}"
                 "-DCHECK=${CMAKE_SOURCE_DIR}/cmake/ci/CheckFrozenDocuments.cmake"
                 "-DWORK=${CPPL_TEST_WORK}"
                 -P "${CMAKE_CURRENT_SOURCE_DIR}/ci/frozen_documents.cmake")
set_tests_properties(ci_frozendocuments_fixtures PROPERTIES
    LABELS "ci;repository"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

# The repository passing the file-length check shows only that today's files
# pass. Trees built for it show what it refuses and what it must not count
# (AGENTS.md 36).
add_test(NAME ci_filelength_fixtures
         COMMAND ${CPPL_BOUNDED_PREFIX} "${CMAKE_COMMAND}"
                 "-DCHECK=${CMAKE_SOURCE_DIR}/cmake/ci/CheckFileLength.cmake"
                 "-DWORK=${CPPL_TEST_WORK}"
                 -P "${CMAKE_CURRENT_SOURCE_DIR}/ci/file_length.cmake")
set_tests_properties(ci_filelength_fixtures PROPERTIES
    LABELS "ci;repository"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

# Every mutation entry names the check it breaks by an exact source string. One
# that no longer matches leaves that check untested and fails nothing until the
# next mutation run, so the ordinary suite checks that every anchor occurs
# exactly once, building nothing (docs/MUTATION_TESTING.md 2).
add_test(NAME ci_mutation_anchors
         COMMAND bash "${CPPL_BOUNDED}" bash "${CMAKE_SOURCE_DIR}/scripts/test-mutations.sh" --check-anchors)
set_tests_properties(ci_mutation_anchors PROPERTIES
    LABELS "ci;repository"
    TIMEOUT ${CPPL_TEST_TIMEOUT})

# The editors' shared TextMate grammar decides what is colored as C++L. Its
# regression cases pin the contextual-word boundary (GRAMMAR.md 1): a grammar
# that colored every `result` or `law` would mis-highlight ordinary C++.
find_program(CPPL_NODE_EXECUTABLE NAMES node)
if(CPPL_NODE_EXECUTABLE)
    add_test(NAME editors_grammar
             COMMAND ${CPPL_BOUNDED_PREFIX} "${CPPL_NODE_EXECUTABLE}"
                     "${CMAKE_SOURCE_DIR}/editors/shared/test-grammar.js")
    set_tests_properties(editors_grammar PROPERTIES
        LABELS "editors;repository"
        TIMEOUT ${CPPL_TEST_TIMEOUT})
endif()

add_subdirectory(formal)

cppl_claim_test_memory()
cppl_shorten_allocation_stacks()
