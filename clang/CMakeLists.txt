# The Clang semantic bridge.
#
# Clang is the authority for ordinary C++ semantics: parsing, name lookup,
# overload resolution, conversions and target layout. This target translates
# the facts C++L needs into C++L's own typed representation, and is the only
# place in the project that includes a Clang header (ARCHITECTURE.md 11,
# AGENTS.md 14).
add_library(cppl_clang STATIC
    src/access.cpp
    src/aggregate_effects.cpp
    src/aggregate_values.cpp
    src/aliasing.cpp
    src/asserting_attributes.cpp
    src/assumed_storage.cpp
    src/base_subobjects.cpp
    src/base_upcasts.cpp
    src/body_entry.cpp
    src/bound_members.cpp
    src/bit_fields.cpp
    src/braced_values.cpp
    src/bridge.cpp
    src/call_objects.cpp
    src/receiver_steps.cpp
    src/calls.cpp
    src/closure_lowering.cpp
    src/closures.cpp
    src/collection_types.cpp
    src/collect.cpp
    src/constant_values.cpp
    src/constants.cpp
    src/constructed_objects.cpp
    src/construction_steps.cpp
    src/construction_unwinding.cpp
    src/constructions.cpp
    src/destructions.cpp
    src/throwing_sites.cpp
    src/constructors.cpp
    src/control.cpp
    src/conversions.cpp
    src/cursors.cpp
    src/declarations.cpp
    src/decompositions.cpp
    src/default_arguments.cpp
    src/dispatch.cpp
    src/distinct_objects.cpp
    src/pointee_values.cpp
    src/domains.cpp
    src/editor.cpp
    src/entry_values.cpp
    src/enumerations.cpp
    src/deduced_results.cpp
    src/editor_completion.cpp
    src/editor_description.cpp
    src/editor_names.cpp
    src/editor_navigation.cpp
    src/editor_structure.cpp
    src/expectations.cpp
    src/expressions.cpp
    src/literals.cpp
    src/floating.cpp
    src/formal.cpp
    src/function_try.cpp
    src/formed_places.cpp
    src/ghost.cpp
    src/ghost_types.cpp
    src/handlers.cpp
    src/implementation_entities.cpp
    src/initializer_effects.cpp
    src/instantiations.cpp
    src/intrinsics.cpp
    src/jumps.cpp
    src/library_destruction.cpp
    src/library_arguments.cpp
    src/library_functions.cpp
    src/library_predicates.cpp
    src/library_symbols.cpp
    src/smart_pointers.cpp
    src/scalar_lifetimes.cpp
    src/coroutines.cpp
    src/numeric_functions.cpp
    src/loops.cpp
    src/lowering.cpp
    src/misaligned_storage.cpp
    src/nested_calls.cpp
    src/nested_effects.cpp
    src/object_parts.cpp
    src/operand_orders.cpp
    src/objective_c.cpp
    src/out_parameters.cpp
    src/passed_objects.cpp
    src/overflow_builtins.cpp
    src/effect_calls.cpp
    src/effect_nodes.cpp
    src/storage_reads.cpp
    src/static_storage.cpp
    src/thread_locals.cpp
    src/effect_steps.cpp
    src/noexcept_bodies.cpp
    src/path_markers.cpp
    src/payload_lifetimes.cpp
    src/payload_writes.cpp
    src/exceptions.cpp
    src/throw_expressions.cpp
    src/thrown_objects.cpp
    src/product_comparison.cpp
    src/product_types.cpp
    src/proof_instantiation.cpp
    src/proof_instantiation_cursors.cpp
    src/proof_instantiation_hazards.cpp
    src/range_elements.cpp
    src/range_for.cpp
    src/refined_objects.cpp
    src/refined_pointees.cpp
    src/refinements.cpp
    src/refused_casts.cpp
    src/refused_constructs.cpp
    src/returning_calls.cpp
    src/resource_admission.cpp
    src/resource_advances.cpp
    src/resource_arrays.cpp
    src/resource_calls.cpp
    src/resource_contents.cpp
    src/resource_contract_params.cpp
    src/resource_definedness.cpp
    src/resource_dynamic.cpp
    src/resource_dynamic_arrays.cpp
    src/resource_loops.cpp
    src/resource_lowering.cpp
    src/resource_meets.cpp
    src/resource_member_functions.cpp
    src/resource_member_summaries.cpp
    src/resource_null_tests.cpp
    src/resource_objects.cpp
    src/resource_special_members.cpp
    src/resource_places.cpp
    src/resource_references.cpp
    src/resource_reserved_names.cpp
    src/resource_statement.cpp
    src/resource_values.cpp
    src/runtime_domain.cpp
    src/selected_objects.cpp
    src/selected_references.cpp
    src/selections.cpp
    src/sequence_statements.cpp
    src/sequences.cpp
    src/signature.cpp
    src/specification_effects.cpp
    src/stated_commas.cpp
    src/statements.cpp
    src/sum_members.cpp
    src/sum_recognition.cpp
    src/sum_types.cpp
    src/switches.cpp
    src/symbol_refusals.cpp
    src/symbols.cpp
    src/three_way.cpp
    src/types.cpp
    src/unconstructed_members.cpp
    src/unmodeled_library.cpp
    src/unsafe.cpp
    src/unsafe_calls.cpp
    src/unsafe_effects.cpp
    src/unwinding.cpp
    src/value_initialization.cpp
    src/write_scan.cpp
    src/writes.cpp
    src/written_types.cpp)

target_include_directories(cppl_clang PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)

target_link_libraries(cppl_clang
    PUBLIC cppl_source cppl_resource
    PRIVATE LibClang::LibClang cppl_project_options)

# libclang lives outside the default loader paths on most installations.
set_target_properties(cppl_clang PROPERTIES
    BUILD_RPATH "${LibClang_LIBRARY_DIR}"
    INSTALL_RPATH "${LibClang_LIBRARY_DIR}")

add_library(cppl::clang ALIAS cppl_clang)

# Each header is analyzed on its own (cmake/HeaderChecks.cmake).
cppl_check_headers(cppl_clang)

# Read-only cursor and typed expression candidate exporter. Build explicitly
# when inspecting the formal translation of a translation unit.
add_executable(cppl_clang_snapshot EXCLUDE_FROM_ALL tools/refinement/snapshot.cpp)
target_link_libraries(cppl_clang_snapshot PRIVATE LibClang::LibClang cppl_project_options)
set_target_properties(cppl_clang_snapshot PROPERTIES
    BUILD_RPATH "${LibClang_LIBRARY_DIR}"
    INSTALL_RPATH "${LibClang_LIBRARY_DIR}")
target_compile_features(cppl_clang_snapshot PRIVATE cxx_std_20)
