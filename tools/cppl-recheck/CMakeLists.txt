# cppl-recheck: checks a compilation's proof evidence again with the kernel
# alone (TRUST.md "Independent rechecking"), and resource certificates with the
# independent resource checker (TRUST.md 15.1). It links the kernel, the
# resource checker and its library models, and the evidence and certificate
# formats, and nothing else of the compiler; the dependency boundary test holds
# it to that.
add_executable(cppl-recheck
    main.cpp
)

target_link_libraries(cppl-recheck PRIVATE
    cppl_artifact
    cppl_kernel
    cppl_project_options
)

target_compile_features(cppl-recheck PRIVATE cxx_std_20)

target_compile_definitions(cppl-recheck PRIVATE CPPL_VERSION="${PROJECT_VERSION}")
