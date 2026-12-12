# Artifacts one compilation writes for others to read, each with the strict
# reader that treats it as untrusted input:
#
#   - verification interfaces: the contracts a translation unit proved, which
#     every other unit reads before believing any of it (ARCHITECTURE.md 63, 64,
#     68; SPEC.md TUBOUND-002);
#   - proof evidence: the definitions, propositions and proof terms the kernel
#     accepted, which tools/cppl-recheck puts to the kernel again with nothing
#     else of the compiler (SPEC.md FFI-003; TRUST.md "Independent
#     rechecking");
#   - proof-search cache entries: evidence an earlier search found for one
#     goal, keyed by everything its answer depends on, which the kernel checks
#     again before it is used (TRUST.md 32.4).
#
# A leaf above `source` and the kernel: it knows the formats and nothing about
# what a contract means or how a proof was found, so each reader can be fuzzed
# without the rest of the compiler, and the kernel never depends on it.
add_library(cppl_artifact STATIC
    src/evidence_read.cpp
    src/evidence_read_formers.cpp
    src/evidence_recheck.cpp
    src/evidence_write.cpp
    src/interface.cpp
    src/interface_binding.cpp
    src/interface_text.cpp
    src/proof_cache.cpp)

target_include_directories(cppl_artifact PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)

target_link_libraries(cppl_artifact
    PUBLIC cppl_kernel cppl_source
    PRIVATE cppl_project_options)

add_library(cppl::artifact ALIAS cppl_artifact)

# Each header is analyzed on its own (cmake/HeaderChecks.cmake).
cppl_check_headers(cppl_artifact)
