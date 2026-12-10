# cppl-recheck: checks a compilation's proof evidence again with the kernel
# alone (TRUST.md "Independent rechecking"). It links the kernel and the
# evidence format and nothing else of the compiler; the dependency boundary
# test holds it to that.
add_executable(cppl-recheck
    main.cpp
)

target_link_libraries(cppl-recheck PRIVATE
    cppl_artifact
    cppl_kernel
    cppl_project_options
)

target_compile_features(cppl-recheck PRIVATE cxx_std_20)
