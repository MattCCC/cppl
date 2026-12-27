# M5/M6 transport, not a second proof checker. Optional extraction needs Rocq,
# OCaml and Zarith only for this reference tool, not for ordinary CPPL builds.
add_library(cppl_replay_wire STATIC wire.cpp)
target_link_libraries(cppl_replay_wire PUBLIC cppl_artifact PRIVATE cppl_project_options)
target_include_directories(cppl_replay_wire PUBLIC ${CMAKE_CURRENT_SOURCE_DIR})
cppl_check_headers(cppl_replay_wire)
add_executable(cppl-coq-replay main.cpp build_binding.cpp)
target_link_libraries(cppl-coq-replay PRIVATE cppl_replay_wire cppl_project_options)

if(CPPL_BUILD_COQ_REPLAY)
    find_program(CPPL_ROCQ_EXECUTABLE NAMES rocq REQUIRED)
    get_filename_component(rocq_bin "${CPPL_ROCQ_EXECUTABLE}" DIRECTORY)
    find_program(CPPL_ROCQ_OCAMLFIND NAMES ocamlfind HINTS "${rocq_bin}" REQUIRED NO_DEFAULT_PATH)
    # rocq -config includes OCAMLFIND in the audited toolchain identity.
    # Resolve the selected switch's symlink just as Rocq does when run
    # directly, so extraction and the model audit use the same path.
    file(REAL_PATH "${CPPL_ROCQ_OCAMLFIND}" CPPL_ROCQ_OCAMLFIND)
    # tests/ is a sibling directory. Without this it sees the unresolved
    # find_program cache entry and invalidates the extraction's model.
    set(CPPL_ROCQ_OCAMLFIND "${CPPL_ROCQ_OCAMLFIND}" PARENT_SCOPE)
    execute_process(COMMAND "${CPPL_ROCQ_OCAMLFIND}" query zarith RESULT_VARIABLE zarith_status
                    OUTPUT_QUIET ERROR_QUIET)
    if(NOT zarith_status EQUAL 0)
        message(FATAL_ERROR "CPPL_BUILD_COQ_REPLAY needs OCaml Zarith")
    endif()
    set(root "${CMAKE_SOURCE_DIR}")
    # The model test revalidates the same content keys after the build.
    set(CPPL_REPLAY_MODEL_DIR "${CMAKE_CURRENT_BINARY_DIR}/extracted/model" PARENT_SCOPE)
    file(GLOB formal_sources CONFIGURE_DEPENDS "${root}/formal/rocq/*.v" "${root}/tests/kernel/*_edges.tsv")
    list(APPEND formal_sources "${root}/tools/formal/audit/KernelEntry.v"
                               "${root}/tools/formal/audit/NativeObligations.v")
    set(CPPL_REPLAY_CHECKER "${CMAKE_BINARY_DIR}/bin/cppl-coq-checker${CMAKE_EXECUTABLE_SUFFIX}"
        CACHE INTERNAL "Path to independently extracted reference checker" FORCE)
    add_custom_command(OUTPUT "${CPPL_REPLAY_CHECKER}"
        COMMAND ${CMAKE_COMMAND} -E env "ROCQ=${CPPL_ROCQ_EXECUTABLE}" "OCAMLFIND=${CPPL_ROCQ_OCAMLFIND}"
                sh "${root}/tools/formal/build-replay.sh" "${CMAKE_CURRENT_BINARY_DIR}/extracted" "${CPPL_REPLAY_CHECKER}"
        DEPENDS ${formal_sources} "${root}/tools/formal/check.sh" "${root}/tools/formal/build-replay.sh"
                "${root}/tools/formal/extract-checkers.sh"
                "${root}/tools/formal/rocq-versions.sh" "${root}/tools/formal/rocq-env.sh"
                "${root}/tools/formal/rocq-compile.sh" "${root}/tools/formal/rocq-dep.sh"
                "${root}/tools/formal/rocq-build.sh" "${root}/tools/formal/rocq-build-module.sh"
                "${root}/tools/formal/rocq-build-hash.sh" "${root}/tools/formal/rocq-build-graph.awk"
                "${root}/tools/formal/ReplayAudit.v" "${root}/tools/formal/ExtractReplay.v"
                "${root}/tools/formal/replay_driver.ml" "${root}/tools/formal/replay_limits.ml"
                "${root}/tools/formal/replay_stack.cpp"
                "${CPPL_ROCQ_EXECUTABLE}" "${CPPL_ROCQ_OCAMLFIND}"
        VERBATIM USES_TERMINAL)
    add_custom_target(cppl-coq-checker-build ALL DEPENDS "${CPPL_REPLAY_CHECKER}")

    # The refinement front end's checker, extracted after it from the same model.
    set(CPPL_REFINEMENT_CHECKER "${CMAKE_BINARY_DIR}/bin/cppl-refinement-checker${CMAKE_EXECUTABLE_SUFFIX}"
        CACHE INTERNAL "Path to the extracted checker of compiler observations" FORCE)
    add_custom_command(OUTPUT "${CPPL_REFINEMENT_CHECKER}"
        COMMAND ${CMAKE_COMMAND} -E env "ROCQ=${CPPL_ROCQ_EXECUTABLE}" "OCAMLFIND=${CPPL_ROCQ_OCAMLFIND}"
                sh "${root}/tools/formal/build-refinement.sh" "${CMAKE_CURRENT_BINARY_DIR}/refinement"
                "${CPPL_REFINEMENT_CHECKER}" "${CMAKE_CURRENT_BINARY_DIR}/extracted/model"
        DEPENDS "${CPPL_REPLAY_CHECKER}" "${root}/tools/formal/build-refinement.sh"
                "${root}/tools/formal/extract-checkers.sh"
                "${root}/tools/formal/test-refinement-transport.sh" "${root}/tools/formal/ExtractRefinement.v"
                "${root}/tools/formal/refinement_driver.ml"
        VERBATIM USES_TERMINAL)
    # The full CI build invokes the default target before running CTest.
    add_custom_target(cppl-refinement-checker-build ALL DEPENDS "${CPPL_REFINEMENT_CHECKER}")
else()
    # Keep header ownership and explicit builds, without work in normal builds.
    set_target_properties(cppl_replay_wire cppl-coq-replay PROPERTIES EXCLUDE_FROM_ALL TRUE)
endif()
