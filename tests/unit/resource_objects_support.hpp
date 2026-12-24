#pragma once

// How the class object tests (unit_resource_objects_test,
// unit_resource_destructors_test) lower a unit and decide it: the unit is
// plain C++ parsed by libclang in one standard, each function is lowered by
// the bridge's resource lowering, its certificate is produced through the
// checker's own rules from the lowering's plan, every cited proposition is put
// to the kernel as the compile's gate puts it, and the independent checker
// decides the document (SPEC.md MEM-066 to MEM-068).

#include "cppl/automation/evidence.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/resource_certificate.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/testing/test.hpp"
#include "resource_lowering.hpp"

#include <array>
#include <clang-c/CXDiagnostic.h>
#include <clang-c/CXErrorCode.h>
#include <clang-c/CXString.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace resource_objects_test {

inline constexpr std::array<std::string_view, 4> kStandards{"c++17", "c++20", "c++23", "c++26"};
inline const std::string kDigest(64, 'a');
inline const std::string kImplementation = "sha256:test";

using Plan = std::vector<std::vector<cppl::obligations::PlannedChunk>>;
using Program = std::expected<cppl::clangbridge::ResourceProgram, cppl::clangbridge::ResourceRefusal>;

inline std::string spelled(CXString text) {
    std::string made = clang_getCString(text) == nullptr ? "" : clang_getCString(text);
    clang_disposeString(text);
    return made;
}

// A unit parsed by Clang, its definitions found by name.
class Unit {
  public:
    Unit(std::string_view source, std::string_view standard) : text_(source) {
        index_ = clang_createIndex(0, 0);
        const std::string flag = "-std=" + std::string(standard);
        const std::array<const char*, 3> arguments{"-xc++", flag.c_str(), "-Wno-c++20-designator"};
        CXUnsavedFile file{"main.cpp", text_.data(), static_cast<unsigned long>(text_.size())};
        if (clang_parseTranslationUnit2(index_, "main.cpp", arguments.data(), static_cast<int>(arguments.size()), &file,
                                        1, CXTranslationUnit_None, &unit_) != CXError_Success) {
            unit_ = nullptr;
            cppl::testing::fail(__FILE__, __LINE__, "the unit was not parsed");
            return;
        }
        for (unsigned index = 0; index < clang_getNumDiagnostics(unit_); ++index) {
            CXDiagnostic diagnostic = clang_getDiagnostic(unit_, index);
            if (clang_getDiagnosticSeverity(diagnostic) >= CXDiagnostic_Error) {
                cppl::testing::fail(__FILE__, __LINE__,
                                    "Clang rejected the unit in " + std::string(standard) + ": " +
                                        spelled(clang_formatDiagnostic(diagnostic, 0)));
            }
            clang_disposeDiagnostic(diagnostic);
        }
    }
    ~Unit() {
        if (unit_ != nullptr) {
            clang_disposeTranslationUnit(unit_);
        }
        clang_disposeIndex(index_);
    }
    Unit(const Unit&) = delete;
    Unit& operator=(const Unit&) = delete;

    // The definition named `name`: a function, or a member function, a
    // constructor or a destructor written `Class::name`; the `index`th of
    // that name in source order.
    [[nodiscard]] CXCursor definition(std::string_view name, std::size_t index = 0) const {
        struct Search {
            std::string_view name;
            std::size_t index;
            std::vector<CXCursor> found;
        } search{name, index, {}};
        clang_visitChildren(
            clang_getTranslationUnitCursor(unit_),
            [](CXCursor cursor, CXCursor parent, CXClientData data) {
                auto* wanted = static_cast<Search*>(data);
                const CXCursorKind kind = clang_getCursorKind(cursor);
                if (kind == CXCursor_StructDecl || kind == CXCursor_ClassDecl) {
                    return CXChildVisit_Recurse;
                }
                const bool function = kind == CXCursor_FunctionDecl || kind == CXCursor_CXXMethod ||
                                      kind == CXCursor_Constructor || kind == CXCursor_Destructor;
                if (!function || clang_isCursorDefinition(cursor) == 0) {
                    return CXChildVisit_Continue;
                }
                std::string named = spelled(clang_getCursorSpelling(cursor));
                const CXCursor owner = clang_getCursorSemanticParent(cursor);
                const CXCursorKind owner_kind = clang_getCursorKind(owner);
                if (owner_kind == CXCursor_StructDecl || owner_kind == CXCursor_ClassDecl) {
                    named = spelled(clang_getCursorSpelling(owner)) + "::" + named;
                }
                (void)parent;
                if (named == wanted->name) {
                    wanted->found.push_back(cursor);
                }
                return CXChildVisit_Continue;
            },
            &search);
        if (search.found.size() <= index) {
            cppl::testing::fail(__FILE__, __LINE__, "no definition of '" + std::string(name) + "'");
            return clang_getNullCursor();
        }
        return search.found[index];
    }

    [[nodiscard]] static std::string usr(CXCursor cursor) {
        return spelled(clang_getCursorUSR(cursor));
    }

    // The translation unit, for what the compile derives of all of it.
    [[nodiscard]] CXTranslationUnit translation_unit() const {
        return unit_;
    }

  private:
    std::string text_;
    CXIndex index_ = nullptr;
    CXTranslationUnit unit_ = nullptr;
};

inline Program lower(const Unit& unit, std::string_view name) {
    const CXCursor cursor = unit.definition(name);
    return cppl::clangbridge::detail::lower_resource_program(cursor, Unit::usr(cursor), {});
}

// The plan the compile's gate gives a lowered program: guarded objects are
// held by no chunk, the runs of an array or a class object are chunks of
// their own.
inline Plan plan_of(const cppl::clangbridge::ResourceProgram& lowered) {
    Plan plan;
    for (const auto& live : lowered.live) {
        auto& entry = plan.emplace_back();
        for (const auto& object : live) {
            if (object.guarded) {
                continue;
            }
            if (object.runs.empty()) {
                entry.push_back(cppl::obligations::PlannedChunk{object.region, object.state, object.version});
                continue;
            }
            for (const auto& run : object.runs) {
                entry.push_back(cppl::obligations::PlannedChunk{object.region, run.state, run.version,
                                                                cppl::obligations::PlannedLeaves{run.lo, run.hi}});
            }
        }
    }
    return plan;
}

// What the checker decided of a document: the first refusal of the producer,
// which is a rule of the checker's, by function, or the verdict on the
// certificate with every cited proposition put to the kernel first.
struct Decided {
    std::string refused; // "name: why", empty where every function was produced
    std::optional<cppl::resource::Verdict> verdict;
};

inline Decided decide(const std::vector<std::pair<std::string, cppl::clangbridge::ResourceProgram>>& programs) {
    Decided decided;
    const cppl::kernel::Context definitions;
    cppl::resource::Certificate certificate;
    certificate.binding = cppl::resource::Binding{
        std::string(cppl::resource::kResourceCalculusVersion), std::string(cppl::kernel::kKernelVersion),
        std::string(cppl::kernel::kFormalCoreVersion), "x86_64-unknown-linux-gnu;c++;memory-safe", kDigest};
    std::vector<Plan> plans;
    for (const auto& [name, lowered] : programs) {
        cppl::resource::Function function = lowered.program;
        function.contract.implementation = kImplementation;
        for (cppl::resource::Callee& callee : function.callees) {
            callee.implementation = kImplementation;
        }
        certificate.functions.push_back(cppl::resource::FunctionCertificate{std::move(function), {}, {}});
        plans.push_back(plan_of(lowered));
    }
    cppl::resource::Evidence evidence;
    evidence.digest = kDigest;
    evidence.context = &definitions;
    for (std::size_t index = 0; index < plans.size(); ++index) {
        const auto first = static_cast<std::uint32_t>(evidence.obligations.size());
        auto produced = cppl::obligations::produce_certificate(certificate, definitions, index, plans[index], first);
        if (!produced) {
            decided.refused = programs[index].first + ": " + produced.error();
            return decided;
        }
        for (const auto& goal : produced->obligations) {
            cppl::resource::EvidenceEntry entry{goal, cppl::resource::EvidenceEntry::Status::Unproven, {}};
            if (const auto candidate = cppl::automation::propose(definitions, goal)) {
                const auto checked =
                    cppl::kernel::check(definitions, goal, candidate->proof, cppl::kernel::CoreLimits{});
                if (checked && checked->proposition() == goal) {
                    entry.status = cppl::resource::EvidenceEntry::Status::Proven;
                }
            }
            evidence.obligations.push_back(std::move(entry));
        }
    }
    decided.verdict = cppl::resource::check(certificate, evidence);
    return decided;
}

inline std::string named(std::string_view name, std::string_view standard) {
    return "'" + std::string(name) + "' in " + std::string(standard);
}

// The functions `names` lowered and decided in one document.
inline Decided decide_named(const Unit& unit, const std::vector<std::string_view>& names, std::string_view standard,
                            int line) {
    std::vector<std::pair<std::string, cppl::clangbridge::ResourceProgram>> programs;
    for (const std::string_view name : names) {
        auto lowered = lower(unit, name);
        if (!lowered) {
            cppl::testing::fail(__FILE__, line, named(name, standard) + " has no program: " + lowered.error().message);
            return Decided{"not lowered", std::nullopt};
        }
        programs.emplace_back(std::string(name), std::move(*lowered));
    }
    return decide(programs);
}

// A document of a unit's constructors and destructors and of functions
// constructing objects with them: each of `specials` (`Class::Class`,
// `Class::~Class`, the `index`th of a name where it names several) is lowered
// on its own first, and each of `functions` then given their summaries by USR,
// as MEM-067 derives them; the first refusal by name otherwise.
struct Special {
    std::string_view name;
    std::size_t index = 0;
};

struct Document {
    std::vector<std::pair<std::string, cppl::clangbridge::ResourceProgram>> programs;
    std::string refused; // "name: rule: why", empty where every one was lowered
};

inline Document lower_document(const Unit& unit, const std::vector<Special>& specials,
                               const std::vector<std::string_view>& functions) {
    Document document;
    cppl::clangbridge::detail::ResourceSummaries summaries;
    for (const Special& special : specials) {
        const CXCursor cursor = unit.definition(special.name, special.index);
        auto lowered = cppl::clangbridge::detail::lower_resource_program(cursor, Unit::usr(cursor), {});
        if (!lowered) {
            document.refused = std::string(special.name) + ": " + lowered.error().rule + ": " + lowered.error().message;
            return document;
        }
        summaries[Unit::usr(cursor)] = lowered->program.contract;
        document.programs.emplace_back(std::string(special.name), std::move(*lowered));
    }
    for (const std::string_view name : functions) {
        const CXCursor cursor = unit.definition(name);
        auto lowered =
            cppl::clangbridge::detail::lower_contracted_resource_program(cursor, Unit::usr(cursor), {}, summaries);
        if (!lowered) {
            document.refused = std::string(name) + ": " + lowered.error().rule + ": " + lowered.error().message;
            return document;
        }
        document.programs.emplace_back(std::string(name), std::move(*lowered));
    }
    return document;
}

inline void expect_checked(const Decided& decided, std::string_view name, std::string_view standard, int line) {
    if (!decided.verdict.has_value()) {
        cppl::testing::fail(__FILE__, line, named(name, standard) + " has no certificate: " + decided.refused);
        return;
    }
    if (decided.verdict->assurance != cppl::resource::Assurance::Checked || !decided.verdict->assumptions.empty()) {
        cppl::testing::fail(__FILE__, line, named(name, standard) + " is not checked: " + decided.verdict->refusal);
    }
}

// Refused by the rule `rule` of the checker, whether the producer met it
// while building the certificate or the checker while checking it.
inline void expect_refused(const Decided& decided, std::string_view name, std::string_view rule,
                           std::string_view standard, int line) {
    const bool produced = decided.refused.empty() && decided.verdict.has_value();
    const std::string refusal = produced ? decided.verdict->refusal : decided.refused;
    if (produced && decided.verdict->assurance != cppl::resource::Assurance::Rejected) {
        cppl::testing::fail(__FILE__, line, named(name, standard) + " was not refused");
    } else if (refusal.find(rule) == std::string::npos) {
        cppl::testing::fail(__FILE__, line, named(name, standard) + " was refused otherwise: " + refusal);
    }
}

inline void expect_unmodeled(const Program& lowered, std::string_view name, std::string_view rule,
                             std::string_view what, std::string_view standard, int line) {
    if (lowered) {
        cppl::testing::fail(__FILE__, line, named(name, standard) + " was not refused by name");
        return;
    }
    if (lowered.error().rule != rule || lowered.error().message.find(what) == std::string::npos) {
        cppl::testing::fail(__FILE__, line,
                            named(name, standard) + " was refused otherwise: " + lowered.error().rule + ": " +
                                lowered.error().message);
    }
}

template <typename Op> std::vector<const Op*> all_of(const cppl::resource::Function& program) {
    std::vector<const Op*> found;
    for (const auto& node : program.nodes) {
        if (const auto* op = std::get_if<Op>(&node.operation)) {
            found.push_back(op);
        }
    }
    return found;
}

} // namespace resource_objects_test
