#include "cppl/clang/bridge.hpp"

#include "abi_snapshot.hpp"
#include "access.hpp"
#include "asserting_attributes.hpp"
#include "call_objects.hpp"
#include "collect.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/profile.hpp"
#include "cppl/source/projection.hpp"
#include "cppl/source/storage.hpp"
#include "deduced_results.hpp"
#include "dispatch.hpp"
#include "domains.hpp"
#include "expectations.hpp"
#include "formal.hpp"
#include "index_definitions.hpp"
#include "instantiations.hpp"
#include "library_arguments.hpp"
#include "lowering.hpp"
#include "objective_c.hpp"
#include "passed_objects.hpp"
#include "places.hpp"
#include "proof_instantiation.hpp"
#include "refinement_scope.hpp"
#include "refinements.hpp"
#include "resource_lowering.hpp"
#include "resource_statement.hpp"
#include "signature.hpp"
#include "stated_commas.hpp"
#include "static_storage.hpp"
#include "symbol_refusals.hpp"
#include "symbols.hpp"
#include "types.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <array>
#include <clang-c/CXDiagnostic.h>
#include <clang-c/CXErrorCode.h>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <iterator>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

namespace cppl::clangbridge {

// The bridge's own functions that places.hpp declares for the lowering of
// whole struct values, so it reads types, places and accesses as the body
// lowering does.
namespace detail::bridge {

Type convert_type(CXType type, unsigned depth, ReferenceModel references, const RefinementScope* known,
                  DestructorModel destructors) {
    return detail::convert_type(type, depth, references, known, destructors);
}
bool same_modeled_value(const Type& outer, const Type& inner) {
    return detail::same_modeled_value(outer, inner);
}
bool same_term(const Expr& lhs, const Expr& rhs) {
    return detail::same_term(lhs, rhs);
}
bool same_terms(const std::vector<Expr>& lhs, const std::vector<Expr>& rhs) {
    return detail::same_terms(lhs, rhs);
}
std::string qualified_name_of(CXCursor cursor) {
    return detail::qualified_name_of(cursor);
}
Expr unsupported_expression(CXCursor cursor, std::string reason) {
    return detail::unsupported_expression(cursor, std::move(reason));
}
source::ParameterPassing passing_of(CXType written) {
    return detail::passing_of(written);
}
CXCursor designated_object(CXCursor expression) {
    return detail::designated_object(expression);
}
std::optional<ResolvedAccess> resolve_access(CXCursor cursor) {
    return detail::resolve_access(cursor);
}
std::vector<Expr> index_terms(const ResolvedAccess& access, const Signature& signature, const Locals& locals) {
    return detail::index_terms(access, signature, locals);
}
std::optional<std::size_t> find_binding(const Locals& locals, CXCursor declaration, const std::vector<PlaceStep>& path,
                                        const std::vector<Expr>* index_terms) {
    return detail::find_binding(locals, declaration, path, index_terms);
}
std::optional<std::string> stale_borrow(const Locals& locals, std::size_t binding) {
    return detail::stale_borrow(locals, binding);
}
Place place_of(const Locals& locals, std::size_t entry) {
    return detail::place_of(locals, entry);
}
Expr read_place(const Locals& locals, std::size_t entry, CXCursor at) {
    return detail::read_place(locals, entry, at);
}
Place anonymous_place(std::string spelling) {
    return BodyLowering::anonymous_place(std::move(spelling));
}

} // namespace detail::bridge

// What the bridge's entry points use of its internals.
namespace {
using detail::abstract_member;
using detail::collect_instantiations;
using detail::Collector;
using detail::convert_type;
using detail::deduced_results;
using detail::DispatchIndex;
using detail::extract_body;
using detail::extract_formal;
using detail::in_class_template;
using detail::member_standing;
using detail::MemberStanding;
using detail::mixes_capabilities;
using detail::overridden_destructors;
using detail::overridden_of;
using detail::parameters_of;
using detail::passing_of;
using detail::physical_offset;
using detail::qualified_name_of;
using detail::receiver_premises;
using detail::ReceiverLeaf;
using detail::ReferenceModel;
using detail::refined_library_use;
using detail::refined_template_argument;
using detail::refined_template_argument_refusal;
using detail::refinement_use;
using detail::refinements_of;
using detail::Signature;
using detail::specialized_template;
using detail::stated_declaration;
using detail::stated_offset;
using detail::StatedCapability;
using detail::template_arguments_of;
using detail::UnsafeEffects;
using detail::bridge::presumed_location;
using detail::bridge::take;

Severity convert_severity(CXDiagnosticSeverity severity) {
    switch (severity) {
        case CXDiagnostic_Ignored:
        case CXDiagnostic_Note:
            return Severity::Note;
        case CXDiagnostic_Warning:
            return Severity::Warning;
        case CXDiagnostic_Error:
            return Severity::Error;
        case CXDiagnostic_Fatal:
            return Severity::Fatal;
    }
    return Severity::Error;
}

} // namespace

const Function* TranslationUnit::find_by_usr(std::string_view usr) const {
    for (const Function& function : functions) {
        if (function.usr == usr) {
            return &function;
        }
    }
    return nullptr;
}

const Function* TranslationUnit::find_by_name(std::string_view name) const {
    for (const Function& function : functions) {
        if (function.name == name) {
            return &function;
        }
    }
    return nullptr;
}

// The one function declared at `offset`, or nothing when two different
// functions share it: an ambiguous declaration is not resolved by guessing.
//
// Two records of the *same* function are not two functions. An explicit
// specialization is reached both as a declaration and as its definition, and
// both carry one USR, so identity decides this rather than record count.
const Function* TranslationUnit::find_at_offset(std::size_t offset) const {
    const Function* found = nullptr;
    for (const Function& function : functions) {
        if (function.analysis_offset == offset) {
            if (found != nullptr && found->usr != function.usr)
                return nullptr;
            // Prefer the record carrying a body: the contract is discharged
            // from the definition.
            if (found == nullptr || (function.has_body && !found->has_body))
                found = &function;
        }
    }
    return found;
}

std::vector<const Function*> TranslationUnit::find_specializations_at_offset(std::size_t offset) const {
    std::vector<const Function*> found;
    for (const Function& function : functions) {
        if (function.analysis_offset == offset && !function.primary_usr.empty()) {
            found.push_back(&function);
        }
    }
    return found;
}

namespace {

// The driver appends the resolved language mode last. Keep the earlier
// sequencing and shift obligations if the mode cannot be established.
unsigned language_year(const std::vector<std::string>& arguments) {
    std::optional<std::string> standard;
    for (const std::string& argument : arguments) {
        for (const std::string_view flag : {std::string_view("-std="), std::string_view("--std=")}) {
            if (argument.starts_with(flag)) {
                standard = argument.substr(flag.size());
            }
        }
    }
    if (!standard)
        return 0;
    static constexpr std::array<std::string_view, 7> later{"20", "2a", "23", "2b", "26", "2c", "latest"};
    for (const std::string_view prefix : {std::string_view("c++"), std::string_view("gnu++")}) {
        if (standard->starts_with(prefix)) {
            const auto version = std::string_view(*standard).substr(prefix.size());
            if (version == "17" || version == "1z")
                return 2017;
            return std::ranges::contains(later, version) ? 2020 : 0;
        }
    }
    return 0;
}

Signature in_language(Signature scope, const ParseRequest& request,
                      const detail::IndexDefinitions* definitions = nullptr) {
    const unsigned year = language_year(request.arguments);
    scope.index_definitions = definitions;
    scope.cxx17_or_later = year >= 2017;
    scope.cxx20_or_later = year >= 2020;
    return scope;
}

// An application outside the projected dependent forms reaches Clang as
// an ordinary template argument. Explain the limit beside its error, only
// inside a proof projection. This hint never changes a verdict or category.
bool collection_index_context(const ParseRequest& request, std::size_t offset) {
    if (!request.content)
        return false;
    const auto& spans = request.selection.proof_only;
    const auto next = std::ranges::upper_bound(spans, offset, {}, &source::ByteSpan::offset);
    if (next == spans.begin() || offset >= std::prev(next)->end() || offset >= request.content->size())
        return false;
    const auto start = std::prev(next)->offset;
    const auto prefix = std::string_view(*request.content).substr(start, offset - start);
    if (!prefix.contains("$Seq") && !prefix.contains("$Set") && !prefix.contains("$Map"))
        return false;
    return std::ranges::any_of(request.selection.refinements, [&](const Selection::Refinement& entry) {
        return entry.index_count != 0 && prefix.contains(entry.name);
    });
}

} // namespace

std::expected<TranslationUnit, std::string> detail::parse_unit(const ParseRequest& request) {
    CXIndex index = clang_createIndex(/*excludeDeclarationsFromPCH=*/0, /*displayDiagnostics=*/0);
    if (index == nullptr) {
        return std::unexpected("could not create a Clang index");
    }

    struct ReleaseIndex {
        CXIndex index;
        ~ReleaseIndex() {
            clang_disposeIndex(index);
        }
    } release_index{index};

    std::vector<const char*> argv;
    argv.reserve(request.arguments.size());
    for (const std::string& argument : request.arguments) {
        argv.push_back(argument.c_str());
    }

    CXTranslationUnit unit = nullptr;
    CXUnsavedFile unsaved{};
    if (request.content) {
        unsaved.Filename = request.path.c_str();
        unsaved.Contents = request.content->data();
        unsaved.Length = static_cast<unsigned long>(request.content->size());
    }
    const CXErrorCode error = clang_parseTranslationUnit2(
        index, request.path.c_str(), argv.data(), static_cast<int>(argv.size()), request.content ? &unsaved : nullptr,
        request.content ? 1u : 0u, CXTranslationUnit_None, &unit);
    if (error != CXError_Success || unit == nullptr) {
        return std::unexpected("Clang failed to parse '" + request.path + "'");
    }

    struct ReleaseUnit {
        CXTranslationUnit unit;
        ~ReleaseUnit() {
            clang_disposeTranslationUnit(unit);
        }
    } release_unit{unit};

    TranslationUnit result;
    const detail::WideCharacterScope wide(request.wide_character);
    const detail::FloatingTargetScope floating(request.floating);
    const detail::SymbolScope symbols(unit);

    // What every type below was resolved for. The caller compares it with the
    // target the program is compiled for (TRUST.md TCB-CLANG-006).
    if (CXTargetInfo target = clang_getTranslationUnitTargetInfo(unit); target != nullptr) {
        result.target = take(clang_TargetInfo_getTriple(target));
        clang_TargetInfo_dispose(target);
    }

    const unsigned diagnostic_count = clang_getNumDiagnostics(unit);
    for (unsigned index_of_diagnostic = 0; index_of_diagnostic < diagnostic_count; ++index_of_diagnostic) {
        CXDiagnostic diagnostic = clang_getDiagnostic(unit, index_of_diagnostic);
        Diagnostic converted;
        converted.severity = convert_severity(clang_getDiagnosticSeverity(diagnostic));
        converted.category = Category::CppSemantic;
        converted.message = take(clang_getDiagnosticSpelling(diagnostic));
        const auto location = clang_getDiagnosticLocation(diagnostic);
        converted.location = presumed_location(location);
        converted.main_file_offset = detail::bridge::main_file_offset(location);
        if (converted.message == "non-type template argument is not a constant expression" &&
            converted.main_file_offset && collection_index_context(request, *converted.main_file_offset))
            converted.message += ". Inside @Seq, @Set or @Map use a representable constant or a defined "
                                 "integer expression over earlier binders (SPEC.md DEP-006, CXXTYPE-015)";
        // WORD-003, CXXTYPE-002. Only explain a name Clang already rejected.
        // An ordinary class named data or function named match stays C++.
        if (converted.message == "unknown type name 'data'" ||
            converted.message == "use of undeclared identifier 'data'")
            converted.message += ". C++L has no 'data' declaration. Declare a C++ type "
                                 "(SPEC.md WORD-003, CXXTYPE-002)";
        if (converted.message == "unknown type name 'match'" ||
            converted.message == "use of undeclared identifier 'match'")
            converted.message += ". C++L has no runtime 'match' statement. Use C++ control flow "
                                 "(SPEC.md WORD-003, CXXTYPE-002)";
        clang_disposeDiagnostic(diagnostic);

        if (converted.severity == Severity::Error || converted.severity == Severity::Fatal) {
            result.has_errors = true;
        }
        result.diagnostics.push_back(std::move(converted));
    }

    if (!request.validation_lookups.empty()) {
        detail::check_validation_lookups(unit, request, result);
        return result;
    }

    // A rejected unit is never verified, and libclang's layout queries can
    // crash on the error types of its recovery expressions.
    if (result.has_errors && !request.recover_bindings && !request.recover_contract_types)
        return result;

    if (!request.abi_symbols.empty()) {
        if (result.has_errors)
            return result;
        CXFile file = clang_getFile(unit, request.path.c_str());
        std::size_t size = 0;
        if (file != nullptr) {
            if (const char* bytes = clang_getFileContents(unit, file, &size); bytes != nullptr)
                result.abi_runtime_digest = source::hash_bytes(std::string_view(bytes, size)).to_hex();
        }
        struct AbiVisit {
            const std::vector<AbiSymbol>* expected;
            TranslationUnit* result;
        } visit{&request.abi_symbols, &result};
        if (!detail::visit_declarations(
                index, unit,
                [](CXCursor cursor, CXCursor, CXClientData data) {
                    auto& state = *static_cast<AbiVisit*>(data);
                    const auto kind = clang_getCursorKind(cursor);
                    if (kind == CXCursor_FunctionDecl || kind == CXCursor_CXXMethod ||
                        kind == CXCursor_ConversionFunction || kind == CXCursor_Constructor ||
                        kind == CXCursor_Destructor) {
                        if (!clang_isCursorDefinition(cursor) || clang_getCursorLinkage(cursor) != CXLinkage_External)
                            return CXChildVisit_Continue;
                        auto linkage = take(clang_Cursor_getMangling(cursor));
                        auto symbol = detail::erased_symbol(*state.expected, cursor, linkage);
                        if (!symbol)
                            return CXChildVisit_Continue;
                        Function found;
                        found.usr = std::move(*symbol);
                        found.has_body = true;
                        found.external_linkage = true;
                        found.linkage_name = std::move(linkage);
                        found.abi_snapshot = detail::abi_snapshot(cursor);
                        state.result->functions.push_back(std::move(found));
                        return CXChildVisit_Continue;
                    }
                    // Namespaces, linkage specifications and record declarations can
                    // hold external definitions. Do not walk every expression in a
                    // large preprocessed translation unit.
                    if (kind == CXCursor_Namespace || kind == CXCursor_LinkageSpec || kind == CXCursor_UnexposedDecl ||
                        kind == CXCursor_StructDecl || kind == CXCursor_ClassDecl || kind == CXCursor_UnionDecl ||
                        kind == CXCursor_ClassTemplate || kind == CXCursor_ClassTemplatePartialSpecialization)
                        return CXChildVisit_Recurse;
                    return CXChildVisit_Continue;
                },
                &visit))
            return std::unexpected("Clang could not enumerate the erased module exports (SPEC.md MODULE-002)");
        return result;
    }

    if (!result.has_errors && !request.selection.refinements.empty()) {
        detail::check_validation_positions(unit, request, result);
        if (result.has_errors)
            return result;
    }

    const auto refuse = [&result](std::vector<Diagnostic> refusals) {
        result.has_errors = result.has_errors || !refusals.empty();
        std::ranges::move(refusals, std::back_inserter(result.diagnostics));
    };
    if (!result.has_errors)
        refuse(detail::hidden_refinement_refusals(unit, request));
    Collector collector;
    collector.selection = &request.selection;
    if (!detail::visit_declarations(index, unit, detail::collect, &collector))
        return std::unexpected("Clang could not enumerate the module exports (SPEC.md MODULE-002)");
    // Read from a unit with errors too, as a void return type is below: they
    // only choose what the next projection declares, which Clang then analyses
    // afresh.
    result.deduced_results = deduced_results(collector.functions, request.selection);
    // The specializations of verified templates this unit instantiates, which
    // are reached from their uses rather than from the declaration list
    // (SPEC.md 42). One that cannot be shown to have been found is refused
    // rather than left unverified (SPEC.md TEMPLATE-001).
    refuse(collect_instantiations(index, unit, collector));
    // In a verified declaration or body, every declaration and reference that
    // names a template outside the standard library at a refined argument
    // (SPEC.md STDMODEL-020). A template's are looked for where it is written.
    std::vector<CXCursor> authored = collector.selected;
    std::ranges::copy_if(collector.functions, std::back_inserter(authored), [&](CXCursor function) {
        return (clang_getCursorKind(function) == CXCursor_FunctionTemplate || in_class_template(function)) &&
               std::ranges::contains(request.selection.offsets, physical_offset(function));
    });
    for (const CXCursor& function : authored) {
        if (const auto refined = refined_template_argument(function, request.selection)) {
            collector.refused_arguments.emplace_back(refined_template_argument_refusal(*refined), function);
        }
        if (const auto refined = refined_library_use(function, request.selection.refinements)) {
            collector.refused_arguments.emplace_back(refined_template_argument_refusal(*refined), function);
        }
        clang_visitChildren(
            function,
            [](CXCursor cursor, CXCursor, CXClientData data) {
                auto& found = *static_cast<Collector*>(data);
                const CXCursorKind kind = clang_getCursorKind(cursor);
                if (kind == CXCursor_VarDecl || kind == CXCursor_ParmDecl || kind == CXCursor_DeclRefExpr ||
                    kind == CXCursor_TypeAliasDecl || kind == CXCursor_TypedefDecl) {
                    if (const auto refined = refined_template_argument(cursor, *found.selection)) {
                        found.refused_arguments.emplace_back(refined_template_argument_refusal(*refined), cursor);
                    }
                }
                if (kind == CXCursor_VarDecl || kind == CXCursor_ParmDecl || kind == CXCursor_TypeAliasDecl ||
                    kind == CXCursor_TypedefDecl || clang_isExpression(kind) != 0) {
                    if (const auto refined = refined_library_use(cursor, found.selection->refinements)) {
                        found.refused_arguments.emplace_back(refined_template_argument_refusal(*refined), cursor);
                    }
                }
                return CXChildVisit_Recurse;
            },
            &collector);
    }
    // Objective-C in a verified declaration, its generated clauses and every
    // specialization of it, refused by name (RFC 0032 CLI-012).
    if (request.objective_c) {
        std::vector<CXCursor> checked = collector.selected;
        checked.insert(checked.end(), collector.specializations.begin(), collector.specializations.end());
        refuse(detail::objective_c_refusals(checked, request.selection.defined_clause_probes));
    }
    std::vector<std::pair<std::string, source::SourceLocation>> reported;
    for (const auto& [message, at] : collector.refused_arguments) {
        std::pair<std::string, source::SourceLocation> refusal{message, presumed_location(clang_getCursorLocation(at))};
        if (std::ranges::find(reported, refusal) != reported.end()) {
            continue;
        }
        reported.push_back(refusal);
        result.has_errors = true;
        // Well-formed C++ whose instantiation this implementation does not
        // model with the predicate (SPEC.md STDMODEL-020).
        result.diagnostics.push_back({Severity::Error, Category::UnsupportedSemantics, refusal.first, refusal.second});
    }
    // Nothing proof-only text names may be instantiated in the program verified
    // where the program run does not instantiate it (SPEC.md ERASE-019). A unit
    // Clang already refused is not asked: its recovery AST is never verified.
    if (!result.has_errors) {
        refuse(detail::proof_only_instantiations(unit, request.selection, collector.specializations));
    }
    for (const CXCursor& specialization : collector.specializations) {
        collector.selected.push_back(specialization);
    }
    if (result.has_errors && request.recover_contract_types && !request.recover_bindings) {
        // Recover only canonical void return identities, never bodies, layout,
        // obligations or facts from an erroneous AST. The corrected projection
        // must pass a fresh Clang analysis before verification can proceed.
        // A template's are its own, whether or not anything instantiated it.
        std::vector<CXCursor> declared = collector.functions;
        declared.insert(declared.end(), collector.selected.begin(), collector.selected.end());
        for (const auto cursor : declared) {
            const auto offset = physical_offset(cursor);
            if (std::ranges::find(request.selection.verified_offsets, offset) ==
                    request.selection.verified_offsets.end() ||
                clang_getCanonicalType(clang_getCursorResultType(cursor)).kind != CXType_Void)
                continue;
            Function function;
            function.analysis_offset = offset;
            function.result.kind = TypeKind::Void;
            result.functions.push_back(std::move(function));
        }
        return result;
    }
    refuse(detail::asserting_attribute_refusals(collector));
    refuse(detail::symbol_refusals(index, unit, collector));
    refuse(detail::stated_comma_refusals(collector));

    // An erased return alias is not evidence. Check even ordinary declarations
    // that were not selected for body elaboration. A verified redeclaration may
    // establish the same callable only through Clang's declaration identity.
    for (const auto cursor : collector.functions) {
        if (request.selection.refinements.empty())
            break;
        const auto name = take(clang_getCursorSpelling(cursor));
        if (!request.selection.specification_prefix.empty() && name.starts_with(request.selection.specification_prefix))
            continue;
        const auto refined = refinement_use(cursor, request.selection);
        if (!refined)
            continue;
        const auto canonical = clang_getCanonicalCursor(cursor);
        // A template's specializations are the functions that get verified, and
        // each reports the primary's location rather than its own. The
        // declaration the author marked `verified` is therefore the primary, so
        // a specialization is matched through it (SPEC.md TEMPLATE-001).
        const auto declared_offset = [&](CXCursor candidate) {
            const auto primary = specialized_template(candidate);
            return primary.has_value() ? stated_offset(*primary, request.selection) : physical_offset(candidate);
        };
        const bool verified =
            std::ranges::find(request.selection.verified_offsets, declared_offset(cursor)) !=
                request.selection.verified_offsets.end() ||
            std::ranges::any_of(collector.selected, [&](CXCursor candidate) {
                return clang_equalCursors(canonical, clang_getCanonicalCursor(candidate)) &&
                       std::ranges::find(request.selection.verified_offsets, declared_offset(candidate)) !=
                           request.selection.verified_offsets.end();
            });
        // Ordinary C++ that Clang accepted, refused because no trusted
        // refinement boundary is modeled: not a C++ error.
        if (!verified) {
            result.has_errors = true;
            result.diagnostics.push_back(
                {Severity::Error, Category::UnsupportedSemantics,
                 "ordinary function '" + qualified_name_of(cursor) + "' return cannot establish refinement '" +
                     *refined + "'; verify its definition (explicit trusted refinement boundaries are not implemented)",
                 presumed_location(clang_getCursorLocation(cursor))});
        }
    }
    for (const auto declaration : collector.unverified_storage) {
        if (request.selection.refinements.empty())
            break;
        // Ordinary C++ that Clang accepted, refused because an unverified
        // construction boundary is not modeled: not a C++ error.
        if (const auto refined = refinement_use(declaration, request.selection)) {
            result.has_errors = true;
            result.diagnostics.push_back(
                {Severity::Error, Category::UnsupportedSemantics,
                 "storage '" + take(clang_getCursorSpelling(declaration)) + "' uses refinement '" + *refined +
                     "' outside a modeled verified body, where ordinary C++ could establish it without proof; a "
                     "verified body checks its own construction and writes, but an unverified construction boundary "
                     "is not yet checked",
                 presumed_location(clang_getCursorLocation(declaration))});
        }
    }

    // The memory capabilities each verified function's contract states, keyed by
    // the analysis offset of the declaration they belong to.
    //
    // They are collected before any body is lowered because a probe is an
    // ordinary function of this unit and may be parsed after the body it
    // constrains. A body may rely only on what its own contract states
    // (SPEC.md VERIFIED-043).
    // Keyed by the analysis offset of the verified function the clause belongs
    // to, and the arguments a template's was instantiated at, so a body may
    // rely only on its own contract.
    struct StatedContract {
        std::size_t offset = 0;
        std::vector<TemplateArgument> arguments;
        std::vector<StatedCapability> capabilities;
    };
    std::vector<StatedContract> stated_capabilities;
    UnsafeEffects unsafe_effects(index, request.selection.specification_prefix, request.selection.recorded_functions);
    // A call through a base may run any override, verified or not (CLASS-006, CLASS-017).
    const detail::IndexDefinitions definitions(collector, result);
    const DispatchIndex dispatch_index(index, unit);
    if (!dispatch_index.complete())
        return std::unexpected("Clang could not enumerate the module's overrides (SPEC.md CLASS-017)");
    for (const CXCursor& canonical : dispatch_index.methods()) {
        Override found;
        found.usr = detail::symbol_of(canonical);
        for (const CXCursor overridden : overridden_of(canonical)) {
            found.overridden.push_back(detail::symbol_of(overridden));
        }
        if (found.overridden.empty()) {
            continue;
        }
        found.qualified_name = qualified_name_of(canonical);
        found.location = presumed_location(clang_getCursorLocation(canonical));
        result.overrides.push_back(std::move(found));
    }
    for (const CXCursor& record : dispatch_index.widening_destructors()) {
        Override found;
        found.usr = detail::symbol_of(record);
        for (const CXCursor overridden : overridden_destructors(record)) {
            found.overridden.push_back(detail::symbol_of(overridden));
        }
        found.qualified_name = qualified_name_of(record) + "::~" + take(clang_getCursorSpelling(record));
        found.location = presumed_location(clang_getCursorLocation(record));
        result.overrides.push_back(std::move(found));
    }
    for (const auto& probe : request.selection.proposition_probes) {
        if (probe.shape.kind != source::ProjectionKind::Readable &&
            probe.shape.kind != source::ProjectionKind::Writable &&
            probe.shape.kind != source::ProjectionKind::Capabilities &&
            probe.shape.kind != source::ProjectionKind::NullableCapability && !mixes_capabilities(probe.shape)) {
            continue;
        }
        const auto owner = std::ranges::find_if(request.selection.clause_owners,
                                                [&](const auto& candidate) { return candidate.probe == probe.owner; });
        if (owner == request.selection.clause_owners.end()) {
            continue;
        }
        // A template's probe states nothing until it is instantiated, and each
        // specialization's states its own specialization's contract. A probe
        // declared before it is defined is found at both.
        std::unordered_set<std::string> stating_probes;
        for (const CXCursor& at : collector.selected) {
            if (take(clang_getCursorSpelling(at)) != probe.name ||
                !stating_probes.insert(detail::symbol_of(at)).second) {
                continue;
            }
            const CXCursor defined = clang_getCursorDefinition(at);
            const CXCursor stating = clang_Cursor_isNull(defined) != 0 ? at : defined;
            Function resolved;
            // A member function's probe is a member too, so a pointer it names
            // stands past the implicit object's leaves (SPEC.md CLASS-008).
            MemberStanding standing = member_standing(at, definitions.scope);
            extract_formal(
                resolved, stating,
                in_language({parameters_of(stating), std::move(standing.receiver), true, definitions.scope}, request),
                probe.shape);
            if (resolved.capabilities.empty()) {
                continue;
            }
            StatedContract contract{owner->function_offset, {}, {}};
            if (specialized_template(at).has_value()) {
                contract.arguments = template_arguments_of(at, collector);
            }
            // The probe's parameters mirror the verified function's, so the
            // index each capability resolved against is the function's own
            // parameter.
            for (const Capability& capability : resolved.capabilities) {
                StatedCapability stated;
                stated.parameter = capability.pointer.root.id;
                stated.kind = capability.kind;
                stated.extent = capability.extent;
                stated.nullable = capability.nullable;
                stated.spelling = capability.pointer.spelling;
                unsafe_effects.states_capability(owner->function_offset, stated.parameter);
                contract.capabilities.push_back(std::move(stated));
            }
            const auto known = std::ranges::find_if(stated_capabilities, [&](const StatedContract& other) {
                return other.offset == contract.offset && other.arguments == contract.arguments;
            });
            if (known == stated_capabilities.end()) {
                stated_capabilities.push_back(std::move(contract));
            } else {
                std::ranges::move(contract.capabilities, std::back_inserter(known->capabilities));
            }
        }
    }

    for (const CXCursor& cursor : collector.selected) {
        Function function;
        function.usr = detail::symbol_of(cursor);
        function.external_linkage = clang_getCursorLinkage(cursor) == CXLinkage_External;
        if (function.external_linkage) {
            function.linkage_name = take(clang_Cursor_getMangling(cursor));
        }
        // An instantiation of a template, implicit or explicit, reports the
        // primary's own location, while an explicit specialization is written
        // somewhere else, as a verified declaration of its own, and reports
        // that. Comparing the two is what separates them: the C API exposes no
        // specialization-kind predicate.
        const std::optional<CXCursor> primary = specialized_template(cursor);
        //
        // One the template defines apart from its declaration reports that
        // definition's, which is the template's own too.
        const CXCursor primary_definition =
            primary.has_value() ? clang_getCursorDefinition(*primary) : clang_getNullCursor();
        const bool explicit_specialization =
            primary.has_value() && physical_offset(cursor) != physical_offset(*primary) &&
            (clang_Cursor_isNull(primary_definition) != 0 ||
             physical_offset(cursor) != physical_offset(primary_definition)) &&
            std::ranges::find(request.selection.verified_offsets, physical_offset(cursor)) !=
                request.selection.verified_offsets.end();
        // An instantiation is emitted by every unit using it, as an inline
        // function is; an explicit specialization is an ordinary definition
        // unless it is declared inline (SPEC.md BIND-001).
        function.vague_linkage =
            clang_Cursor_isFunctionInlined(cursor) != 0 || (primary.has_value() && !explicit_specialization);
        function.name = take(clang_getCursorSpelling(cursor));
        function.qualified_name = qualified_name_of(cursor);
        // A projected proof expression returns `decltype(auto)` over a
        // parenthesized expression, so Clang gives it a reference type whenever
        // the expression is a glvalue. That reference is an artifact of how the
        // expression is handed to Clang, not something the author wrote, and the
        // value denoted is the subject's own. An ordinary declaration's result
        // and parameters keep reference types opaque, so a contract is never
        // proven about a value another object can change (AGENTS.md 11).
        const bool projected_expression = !request.selection.specification_prefix.empty() &&
                                          function.name.starts_with(request.selection.specification_prefix);
        function.result =
            convert_type(clang_getCursorResultType(cursor), 0,
                         projected_expression ? ReferenceModel::Referent : ReferenceModel::Opaque, &definitions.scope);
        function.location = presumed_location(clang_getCursorLocation(cursor));
        function.analysis_offset = physical_offset(cursor);
        if (function.external_linkage && !function.vague_linkage && !projected_expression && !result.has_errors) {
            function.interface_type = detail::AbiSnapshot{}.interface_type(cursor);
            const auto definition = clang_getCursorDefinition(cursor);
            if (!clang_Cursor_isNull(definition))
                function.abi_snapshot = detail::abi_snapshot(definition);
        }
        // A specialization records the template it came from and the arguments
        // it was instantiated at. Its `usr` names it and no other declaration,
        // so this identifies which declaration's contract it carries without
        // ever merging two of them (SPEC.md TEMPLATE-001, TEMPLATE-003).
        std::optional<CXCursor> contract_declaration;
        if (primary.has_value()) {
            function.primary_usr = detail::symbol_of(*primary);
            function.template_arguments = template_arguments_of(cursor, collector);
            // An implicit instantiation carries the contract written on the
            // primary, so it is keyed to the primary's declaration: the
            // contract written once is found for every specialization of it.
            //
            // An explicit specialization states its own contract at its own
            // location, and the projector recorded that declaration rather
            // than the primary's. Re-keying it to the primary would hand it a
            // contract written for a different body and would collide with the
            // primary's own declaration (SPEC.md TEMPLATE-001, TEMPLATE-003).
            if (!explicit_specialization) {
                contract_declaration = stated_declaration(*primary, request.selection);
                function.analysis_offset = physical_offset(*contract_declaration);
                function.location = presumed_location(clang_getCursorLocation(*contract_declaration));
            }
        }

        // A refinement on a parameter or a result is verification-level identity
        // Clang canonicalizes away, so it is recovered from the written type here
        // (SPEC.md 17.3): a refined parameter carries its predicate into the body,
        // and a refined result states one at every return.
        const auto attach_refinements = [&](Type& type, CXCursor declaration, auto resolved) {
            if (resolved) {
                type.refinements = std::move(*resolved);
            } else {
                result.has_errors = true;
                result.diagnostics.push_back({Severity::Error, resolved.error().category, resolved.error().message,
                                              presumed_location(clang_getCursorLocation(declaration))});
            }
        };
        attach_refinements(function.result, cursor,
                           refinements_of(cursor, clang_getCursorResultType(cursor), definitions.scope));

        // A member function's implicit object: one reference parameter per
        // leaf, standing before the written ones (SPEC.md CLASS-008). One this
        // implementation does not verify is refused by name, and its body is
        // not lowered as though it were verified without its object.
        const bool executable = std::ranges::find(request.selection.verified_offsets, function.analysis_offset) !=
                                request.selection.verified_offsets.end();
        if ((clang_getCursorKind(cursor) == CXCursor_CXXMethod || clang_getCursorKind(cursor) == CXCursor_Destructor) &&
            clang_CXXMethod_isVirtual(cursor) != 0) {
            Function::Dispatch dispatch;
            dispatch.abstract = abstract_member(cursor);
            for (const CXCursor overridden : overridden_of(clang_getCanonicalCursor(cursor))) {
                dispatch.overridden.push_back(detail::symbol_of(overridden));
            }
            function.dispatch = std::move(dispatch);
        }
        MemberStanding standing = member_standing(cursor, definitions.scope, contract_declaration);
        // A constructor's leading parameters are the places of the object it
        // constructs (SPEC.md CONTRACT-011, CLASS-004).
        const bool constructor = clang_getCursorKind(cursor) == CXCursor_Constructor;
        if (constructor) {
            function.constructed = standing.receiver.has_value() ? standing.receiver->leaves.size() : 0;
        }
        // So are a destructor's, of the object it destroys (SPEC.md
        // CONTRACT-012, CLASS-005).
        if (clang_getCursorKind(cursor) == CXCursor_Destructor) {
            function.destructed = standing.receiver.has_value() ? standing.receiver->leaves.size() : 0;
        }
        if (standing.rejection.has_value()) {
            if (executable) {
                // Its body is not lowered, so under the profile it has no
                // modeled program either (SPEC.md MEM-052).
                if (request.profile != source::MemoryProfile::Ordinary) {
                    function.resource_refusal = detail::resource_refusal(
                        cursor, "MEM-052",
                        "a member function this implementation does not verify is not modeled by the resource "
                        "program: " +
                            *standing.rejection);
                }
                function.member_rejection = std::move(standing.rejection);
            } else {
                function.has_body = true;
                function.body_rejection = std::move(standing.rejection);
            }
            result.functions.push_back(std::move(function));
            continue;
        }
        if (standing.receiver.has_value()) {
            for (const ReceiverLeaf& leaf : standing.receiver->leaves) {
                function.parameters.push_back(Parameter{leaf.spelling, leaf.type, standing.receiver->passing(leaf)});
            }
            std::expected<std::vector<Expr>, std::string> premises =
                receiver_premises(*standing.receiver, &definitions.scope, cursor);
            if (premises) {
                function.object_premises = std::move(*premises);
            } else {
                result.has_errors = true;
                result.diagnostics.push_back({Severity::Error, Category::UnsupportedSemantics, premises.error(),
                                              presumed_location(clang_getCursorLocation(cursor))});
            }
        }
        if (function.dispatch.has_value()) {
            function.dispatch->receiver = function.parameters.size();
            const auto& derived = standing.receiver;
            for (const std::string& base_usr : function.dispatch->overridden) {
                std::optional<std::vector<std::size_t>> embedding;
                const auto parents = overridden_of(clang_getCanonicalCursor(cursor));
                const auto resolved = std::ranges::find_if(
                    parents, [&](CXCursor method) { return detail::symbol_of(method) == base_usr; });
                if (resolved == parents.end()) {
                    function.dispatch->receiver_maps.emplace_back(std::nullopt);
                    continue;
                }
                const CXCursor overridden = *resolved;
                const auto base = detail::receiver_of(overridden, &definitions.scope);
                if (derived && base) {
                    const auto from =
                        detail::bridge::record_fields(clang_getCanonicalType(clang_getCursorType(base->record)));
                    const auto to =
                        detail::bridge::record_fields(clang_getCanonicalType(clang_getCursorType(derived->record)));
                    std::vector<std::size_t> mapped;
                    bool exact = true;
                    for (const ReceiverLeaf& leaf : base->leaves) {
                        if (leaf.path.empty() || leaf.path.front().kind != PlaceStep::Kind::Field ||
                            leaf.path.front().index >= from.size()) {
                            exact = false;
                            break;
                        }
                        const CXCursor field = clang_getCanonicalCursor(from[leaf.path.front().index]);
                        std::optional<std::size_t> position;
                        for (std::size_t i = 0; i < to.size(); ++i) {
                            if (clang_equalCursors(field, clang_getCanonicalCursor(to[i])) == 0)
                                continue;
                            if (position) {
                                exact = false; // two subobjects of the same declaration
                                break;
                            }
                            position = i;
                        }
                        if (!exact || !position) {
                            exact = false;
                            break;
                        }
                        auto path = leaf.path;
                        path.front().index = static_cast<std::uint32_t>(*position);
                        const auto found = derived->leaf_at(path);
                        if (!found || std::ranges::find(mapped, *found) != mapped.end()) {
                            exact = false;
                            break;
                        }
                        mapped.push_back(*found);
                    }
                    if (exact)
                        embedding = std::move(mapped);
                }
                function.dispatch->receiver_maps.push_back(std::move(embedding));
            }
        }

        const std::vector<CXCursor> parameter_cursors = parameters_of(cursor);
        const auto parameter_scope =
            in_language({parameter_cursors, standing.receiver, true, definitions.scope}, request, &definitions);
        for (const CXCursor& parameter : parameter_cursors) {
            // A proof binder is projected as a reference parameter so Clang
            // resolves it without requiring a copy, a move, a default
            // constructor or any runtime object. It denotes the subject's own
            // value, so the referent is what it means.
            const auto written = clang_getCursorType(parameter);
            const auto passing = passing_of(written);
            // A verified function destroys a parameter passed by value where it
            // ends, and a clause of one reads what it was passed (SPEC.md
            // CLASS-020); nothing else says what its destructor is handed.
            const bool destroyed = (executable || projected_expression) && detail::destroyed_as_passed(parameter);
            const auto lifetime = projected_expression && source::aliases_storage(passing)
                                      ? detail::DestructorModel::ProofBinder
                                  : destroyed ? detail::DestructorModel::Scoped
                                              : detail::DestructorModel::Refused;
            auto special = detail::array_parameter(cursor, parameter, function.analysis_offset, request.selection,
                                                   collector.selected);
            if (!special)
                special = detail::collection_type(written, 0, &definitions.scope, parameter, &parameter_scope);
            const auto entry = detail::entry_type(written, executable || projected_expression);
            Type parameter_type = special
                                      ? std::move(*special)
                                      : convert_type(entry, 0, ReferenceModel::Referent, &definitions.scope, lifetime);
            attach_refinements(parameter_type, parameter, detail::value_refinements(parameter, definitions.scope));
            function.parameters.push_back(
                Parameter{detail::bridge::parameter_spelling(parameter), std::move(parameter_type), passing});
        }

        // The projector's invariant declarations share the generated prefix,
        // which no ordinary declaration may use.
        const auto probe = std::ranges::find_if(request.selection.proposition_probes,
                                                [&](const auto& selected) { return selected.name == function.name; });
        if (probe != request.selection.proposition_probes.end()) {
            // A templated probe is reached through the reference that forced its
            // instantiation, which names a declaration; the proposition it
            // states lives in the definition. Clang owns which declaration is
            // the definition, so it is asked rather than assumed.
            const CXCursor defined = clang_getCursorDefinition(cursor);
            const CXCursor stating = clang_Cursor_isNull(defined) != 0 ? cursor : defined;
            extract_formal(function, stating,
                           in_language({parameters_of(stating), std::move(standing.receiver), true, definitions.scope},
                                       request, &definitions),
                           probe->shape);
        } else {
            // Clang owns declaration/definition identity, including overloads
            // and parameter renaming. The public declaration supplies contract
            // metadata; the resolved definition supplies the executable body.
            const CXCursor definition = clang_getCursorDefinition(cursor);
            // MODULE-002. A BMI can expose a body without its verification
            // metadata. Only definitions in this projection are local.
            const bool local =
                !clang_Cursor_isNull(definition) && clang_Location_isFromMainFile(clang_getCursorLocation(definition));
            const CXCursor body_cursor = local ? definition : cursor;
            const auto stated = std::ranges::find_if(stated_capabilities, [&](const StatedContract& contract) {
                return contract.offset == function.analysis_offset &&
                       contract.arguments ==
                           (explicit_specialization ? std::vector<TemplateArgument>{} : function.template_arguments);
            });
            // Formal clauses read the implicit object as a parameter.
            Signature lowered = in_language({parameters_of(body_cursor), std::move(standing.receiver), !executable,
                                             definitions.scope, executable ? &unsafe_effects : nullptr},
                                            request, &definitions);
            lowered.dispatch = executable ? &dispatch_index : nullptr;
            lowered.own_dynamic_type = constructor || function.destructed.has_value();
            lowered.int_width = request.int_width;
            lowered.verified = executable ? &request.selection.verified_offsets : nullptr;
            extract_body(
                function, body_cursor, lowered,
                request.selection.specification_prefix.empty() ? std::string() : request.selection.specification_prefix,
                definitions.scope, executable, stated == stated_capabilities.end() ? nullptr : &stated->capabilities,
                unsafe_effects, request.selection.invariant_forms);
            // Under the memory safety profile, a verified body this unit
            // defines is lowered to its modeled program as well, and the
            // resource clauses its contract states are recorded (SPEC.md
            // MEM-047, MEM-059); outside it, nothing is.
            if (request.profile != source::MemoryProfile::Ordinary && executable &&
                clang_isCursorDefinition(body_cursor) != 0) {
                detail::lower_stated_resources(function, body_cursor, request.selection.specification_prefix,
                                               stated == stated_capabilities.end() ? nullptr : &stated->capabilities);
            }
        }
        result.functions.push_back(std::move(function));
    }

    return result;
}

std::string clang_version() {
    return take(clang_getClangVersion());
}

} // namespace cppl::clangbridge
