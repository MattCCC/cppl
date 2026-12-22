// Stored leaves forged (SPEC.md MEM-070, MEM-071).
//
// The cases are the certificates resource_stored_support.hpp makes: a pointer
// stored in a leaf, closed over the int it owns, opened, deleted and given up
// in one function, and an owning box across its constructor's and its
// destructor's calls. Each case passes first through every mutant family the
// other cases pass through, and then each stored leaf of each node's input is
// changed in turn -- removed, held twice, opened with another pointer or
// with none, closed, made of another nullness, owning other leaves, another
// form or another stride -- and each owned authority made a plain one and
// each plain one owned. Every mutant must be rejected. The text of each case
// reads back as the same certificate.

#include "certificate_mutation_test_support.hpp"
#include "cppl/artifact/certificate.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/testing/test.hpp"
#include "resource_stored_support.hpp"

#include <cstddef>
#include <cstdint>
#include <functional>
#include <iostream>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace {

namespace kernel = cppl::kernel;
namespace resource = cppl::resource;
using certificate_mutation::Case;
using certificate_mutation::Tally;
using resource_stored::Plan;

struct Made {
    resource::Function function;
    Plan plan;
};

std::optional<Case> made(const std::string& name, const std::vector<Made>& functions) {
    Case result;
    result.name = name;
    result.certificate.binding =
        resource::Binding{std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
                          std::string(kernel::kFormalCoreVersion), "c++23 x86_64", certificate_mutation::digest()};
    resource_stored::Producer producer{result.certificate, *result.definitions, result.obligations, {}};
    for (const Made& function : functions) {
        if (!producer.produce(function.function, function.plan)) {
            std::cerr << "     " << name << ": " << producer.refusal << '\n';
            return std::nullopt;
        }
    }
    return result;
}

std::vector<std::optional<Case>> cases() {
    std::vector<std::optional<Case>> made_cases;
    made_cases.push_back(made("a stored pointer owning its int",
                              {Made{resource_stored::owned_local(), resource_stored::owned_local_plan()}}));
    made_cases.push_back(made("an owning box across its constructor and destructor",
                              {Made{resource_stored::make_box(), resource_stored::make_box_plan()},
                               Made{resource_stored::drop_box(), resource_stored::drop_box_plan()},
                               Made{resource_stored::scope(), resource_stored::scope_plan()}}));
    return made_cases;
}

using Change = std::function<void(resource::ResourceState&)>;

// Each change to the stored leaves and owned authorities of a state.
std::vector<std::pair<std::string, Change>> stored_changes(const resource::ResourceState& state,
                                                           std::uint32_t pointers) {
    std::vector<std::pair<std::string, Change>> changes;
    for (std::size_t at = 0; at < state.stored.size(); ++at) {
        const std::string leaf = "stored leaf " + std::to_string(at) + " ";
        const resource::Stored& stored = state.stored[at];
        changes.emplace_back(leaf + "removed", [at](resource::ResourceState& changed) {
            changed.stored.erase(changed.stored.begin() + static_cast<std::ptrdiff_t>(at));
        });
        changes.emplace_back(leaf + "held twice",
                             [at](resource::ResourceState& changed) { changed.stored.push_back(changed.stored[at]); });
        for (std::uint32_t pointer = 0; pointer <= pointers; ++pointer) {
            if (stored.opened == resource::PointerVar{pointer}) {
                continue;
            }
            changes.emplace_back(leaf + "open with pointer " + std::to_string(pointer),
                                 [at, pointer](resource::ResourceState& changed) {
                                     resource::Stored& forged = changed.stored[at];
                                     forged.opened = resource::PointerVar{pointer};
                                     forged.nullness = resource::Nullness::Null;
                                     forged.owns.reset();
                                 });
        }
        for (const auto nullness :
             {resource::Nullness::NotNull, resource::Nullness::Null, resource::Nullness::MaybeNull}) {
            if (!stored.opened && stored.nullness == nullness) {
                continue;
            }
            changes.emplace_back(leaf + "closed " + resource::describe(nullness),
                                 [at, nullness](resource::ResourceState& changed) {
                                     resource::Stored& forged = changed.stored[at];
                                     forged.opened.reset();
                                     forged.nullness = nullness;
                                     forged.owns = resource_stored::one_int();
                                 });
        }
        if (stored.owns) {
            changes.emplace_back(leaf + "owning two leaves",
                                 [at](resource::ResourceState& changed) { changed.stored[at].owns->leaves = 2; });
            changes.emplace_back(leaf + "owning by delete[]", [at](resource::ResourceState& changed) {
                changed.stored[at].owns->form = resource::ReleaseForm::DeleteArray;
            });
            changes.emplace_back(leaf + "owning indeterminate objects", [at](resource::ResourceState& changed) {
                changed.stored[at].owns->state = resource::ObjectState::Indeterminate;
            });
        }
        changes.emplace_back(leaf + "at the next version",
                             [at](resource::ResourceState& changed) { ++changed.stored[at].holder.version.value; });
        changes.emplace_back(leaf + "at the next generation", [at](resource::ResourceState& changed) {
            ++changed.stored[at].holder.footprint.generation.value;
        });
    }
    for (std::size_t token = 0; token < state.releases.size(); ++token) {
        changes.emplace_back("authority " + std::to_string(token) + " owned or not",
                             [token](resource::ResourceState& changed) {
                                 changed.releases[token].owned = !changed.releases[token].owned;
                             });
    }
    return changes;
}

void mutate_stored(const Case& base, Tally& tally) {
    for (std::size_t function = 0; function < base.certificate.functions.size(); ++function) {
        const auto& certificate = base.certificate.functions[function];
        const std::vector<bool> live = certificate_mutation::reached(certificate);
        for (std::size_t node = 0; node < certificate.nodes.size(); ++node) {
            if (!live[node]) {
                tally.skip("an input of a node no feasible edge reaches");
                continue;
            }
            const resource::ResourceState& input = certificate.nodes[node].input.resources;
            for (const auto& [what, change] : stored_changes(input, certificate.program.pointers)) {
                resource::Certificate mutant = base.certificate;
                change(mutant.functions[function].nodes[node].input.resources);
                certificate_mutation::put(base, tally,
                                          "function " + std::to_string(function) + " node " + std::to_string(node) +
                                              "'s input: " + what,
                                          mutant);
            }
        }
    }
}

// SPEC: MEM-021, MEM-070, MEM-071
CPPL_TEST(every_stored_leaf_forged_is_rejected) {
    for (const std::optional<Case>& base : cases()) {
        if (!base) {
            cppl::testing::fail(__FILE__, __LINE__, "a stored-leaf case has no certificate");
            continue;
        }
        const resource::Verdict verdict = certificate_mutation::check(*base, base->certificate, base->obligations);
        if (verdict.assurance != resource::Assurance::Checked) {
            cppl::testing::fail(__FILE__, __LINE__, base->name + " is not checked: " + verdict.refusal);
            continue;
        }
        const std::string text = cppl::artifact::write_certificate(base->certificate);
        const auto read = cppl::artifact::read_certificate(text);
        if (!read || cppl::artifact::write_certificate(*read) != text) {
            cppl::testing::fail(__FILE__, __LINE__, base->name + "'s text does not read back as itself");
        }
        Tally tally;
        certificate_mutation::mutate_nodes(*base, tally);
        certificate_mutation::mutate_edges(*base, tally);
        certificate_mutation::mutate_identities(*base, tally);
        certificate_mutation::mutate_text(*base, tally);
        const std::size_t common = tally.mutants;
        mutate_stored(*base, tally);
        std::cout << "     " << base->name << ": " << tally.mutants << " mutants rejected, " << tally.mutants - common
                  << " of them stored leaves forged";
        for (const auto& [reason, count] : tally.skipped) {
            std::cout << "; " << count << " skipped as " << reason;
        }
        std::cout << '\n';
        if (tally.mutants == common) {
            cppl::testing::fail(__FILE__, __LINE__, base->name + " has no stored-leaf mutant");
        }
        for (const auto& what : tally.accepted) {
            cppl::testing::fail(__FILE__, __LINE__, "not rejected: " + what);
        }
    }
}

} // namespace
