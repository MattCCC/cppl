add_executable(cppl_gpu_tests runner.cpp oracle.cpp model.cpp kernel_reference.cpp)
target_link_libraries(cppl_gpu_tests PRIVATE cppl_testing cppl_kernel cppl_project_options)
target_include_directories(cppl_gpu_tests PRIVATE
    "${CMAKE_CURRENT_BINARY_DIR}" "../support/kernel/include")
if(APPLE)
    enable_language(OBJCXX)
    set_target_properties(cppl_gpu_tests PROPERTIES OBJCXX_STANDARD 23 OBJCXX_STANDARD_REQUIRED ON)
    target_sources(cppl_gpu_tests PRIVATE metal.mm)
    set_source_files_properties(metal.mm PROPERTIES COMPILE_OPTIONS "-fobjc-arc")
    target_link_libraries(cppl_gpu_tests PRIVATE "-framework Metal" "-framework Foundation")
    # Compile the embedded MSL source with the device's compiler.
    set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS model.inc compute.metal)
    file(READ model.inc model)
    file(READ compute.metal shader)
    string(REPLACE "#include \"model.inc\"" "${model}" shader "${shader}")
    file(WRITE "${CMAKE_CURRENT_BINARY_DIR}/shader.inc" "R\"metal(${shader})metal\"")
else()
    find_package(Vulkan REQUIRED COMPONENTS glslangValidator)
    add_custom_command(OUTPUT shader.inc
        COMMAND Vulkan::glslangValidator -V --vn cpplShader -o shader.inc
                "${CMAKE_CURRENT_SOURCE_DIR}/compute.comp"
        DEPENDS compute.comp model.inc VERBATIM)
    target_sources(cppl_gpu_tests PRIVATE vulkan.cpp "${CMAKE_CURRENT_BINARY_DIR}/shader.inc")
    target_link_libraries(cppl_gpu_tests PRIVATE Vulkan::Vulkan)
endif()

function(gpu_test name)
    add_test(NAME gpu_${name} COMMAND ${CPPL_BOUNDED_PREFIX} $<TARGET_FILE:cppl_gpu_tests> ${ARGN})
    set_tests_properties(gpu_${name} PROPERTIES LABELS gpu TIMEOUT "${CPPL_TEST_TIMEOUT}"
        ENVIRONMENT "CPPL_TEST_JOBS=${CPPL_TEST_JOBS}" RESOURCE_LOCK gpu)
    cppl_label_threaded(gpu_${name} runner.cpp)
endfunction()
gpu_test(accounting self-test)
gpu_test(differential validate --batch 32767)
gpu_test(partial check --cases 129 --batch 64)
gpu_test(over_budget check --memory-mib 1)
gpu_test(bad_batch check --batch 0)
set_tests_properties(gpu_over_budget gpu_bad_batch PROPERTIES WILL_FAIL TRUE)
cppl_claim_test_memory()
cppl_shorten_allocation_stacks()

foreach(action devices check validate bench stress)
    add_custom_target(gpu-${action}
        COMMAND ${CPPL_BOUNDED_PREFIX} $<TARGET_FILE:cppl_gpu_tests> ${action}
        DEPENDS cppl_gpu_tests USES_TERMINAL VERBATIM)
endforeach()
