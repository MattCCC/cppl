// M5 differential inputs, from the existing generator and the exact native
// fuzz corpus choices. No independent generator or proof algorithm is added.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/derived.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/testing/certificate_sample.hpp"
#include "cppl/testing/definition_sample.hpp"
#include "cppl/testing/kernel_generator.hpp"
#include "wire.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <optional>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

namespace k = cppl::kernel;
namespace gen = cppl::testing::kernel_generator;
namespace fs = std::filesystem;

namespace {
class Batch {
  public:
    explicit Batch(fs::path dir) : dir_(std::move(dir)) {
        fs::create_directories(dir_);
    }
    void add(const std::string& wire, bool expected, std::string_view origin, bool refused = false) {
        // Amortize process startup across small cases while retaining a byte
        // limit for larger derivations and a per-case origin for failures.
        if (count_ == 512 || size_ + wire.size() > (std::size_t{16} << 20U))
            flush();
        if (!count_) {
            const auto base = dir_ / ("batch-" + std::to_string(batch_++));
            input_.open(base.string() + ".wire", std::ios::binary);
            output_.open(base.string() + ".expected", std::ios::binary);
            origins_.open(base.string() + ".origins", std::ios::binary);
            input_ << "(Batch (L\n";
        }
        input_ << wire;
        if (refused) {
            output_ << "REFUSED\n";
        } else if (wire.starts_with("(ReplayDocument ")) {
            output_ << (expected ? "PROVEN" : "REJECTED") << " 0\nCOMPLETE 1\n";
        } else {
            output_ << (expected ? "MATCH\n" : "REJECTED\n");
        }
        origins_ << origin << '\n';
        if (!input_ || !output_ || !origins_)
            throw std::runtime_error("cannot write sample");
        ++count_;
        ++total_;
        size_ += wire.size();
    }
    void flush() {
        if (!count_)
            return;
        input_ << "))\n";
        input_.close();
        output_.close();
        origins_.close();
        if (!input_ || !output_ || !origins_)
            throw std::runtime_error("cannot finish sample batch");
        count_ = size_ = 0;
    }
    std::size_t total() const {
        return total_;
    }

  private:
    fs::path dir_;
    std::ofstream input_, output_, origins_;
    std::size_t count_ = 0, size_ = 0, batch_ = 0, total_ = 0;
};

void certificate_case(Batch& batch, std::span<const std::uint8_t> bytes, std::string_view origin) {
    cppl::testing::exercise_certificate(bytes, [&](const auto& system, const auto& cert, bool accepted) {
        batch.add(cppl::replay::certificate(system, cert), accepted, origin);
    });
}

bool proof_case(Batch& batch, gen::Choices& choices, gen::Mode mode, std::string_view origin) {
    const auto sample = gen::generate(choices, mode);
    const bool native = k::check(sample.context, sample.goal, sample.proof, k::CoreLimits{}).has_value();
    cppl::artifact::EvidenceDocument d;
    d.kernel = k::kKernelVersion;
    d.core = k::kFormalCoreVersion;
    d.definitions = sample.context.definitions();
    cppl::artifact::EvidenceObligation o;
    o.id = origin;
    o.goal = sample.goal;
    o.proof = sample.proof;
    d.obligations.push_back(std::move(o));
    batch.add(cppl::replay::document(d), native, origin);
    return native;
}
void term_case(Batch& batch, gen::Choices& choices, std::string_view origin) {
    const auto sample = gen::generate_term(choices);
    const auto typed = k::type_of(sample.context, sample.locals, sample.term);
    const auto normal = k::normalize(sample.context, sample.term);
    const auto cutoff = choices.below(static_cast<std::uint32_t>(sample.locals.size() + 1));
    const std::optional<k::Type> expected_type = typed ? std::optional<k::Type>{*typed} : std::nullopt;
    const std::optional<k::Term> expected_normal = normal ? std::optional<k::Term>{*normal} : std::nullopt;
    batch.add(cppl::replay::terms(sample.context, sample.locals, sample.term, sample.proposition, sample.argument,
                                  cutoff, expected_type, expected_normal, k::instantiate(sample.term, sample.argument),
                                  k::instantiate(sample.proposition, sample.argument), k::shift(sample.term, 1, cutoff),
                                  k::shift(sample.proposition, 1, cutoff)),
              true, origin);
}
std::vector<std::uint8_t> read(const fs::path& path) {
    std::ifstream in(path, std::ios::binary);
    if (!in)
        throw std::runtime_error("cannot open corpus input");
    std::vector<std::uint8_t> result;
    char c = 0;
    while (in.get(c)) {
        if (result.size() == (std::size_t{1} << 20U))
            throw std::runtime_error("corpus input too large");
        result.push_back(static_cast<std::uint8_t>(static_cast<unsigned char>(c)));
    }
    if (in.bad())
        throw std::runtime_error("cannot read corpus input");
    return result;
}
std::vector<fs::path> corpus(const fs::path& path) {
    std::vector<fs::path> result;
    for (const auto& entry : fs::directory_iterator(path)) {
        if (entry.is_regular_file())
            result.push_back(entry.path());
    }
    std::sort(result.begin(), result.end());
    if (result.empty())
        throw std::runtime_error("empty kernel corpus");
    return result;
}

// A successor which returns its previous value costs exactly two calls
// per rank in addition to zero. The wrappers below add one call apiece
// without making either the serialized term or any individual row deep.
void derived_limits(Batch& batch) {
    const k::Type z{k::kMathInteger};
    const auto zero = k::Term::literal(k::kMathInteger, 0);
    k::Context context;
    const auto last = k::define_recursive(context, k::DefId{0}, {{}, z, zero, k::Term::variable(k::VarIndex{0})},
                                          k::kMaxExpandedRank);
    if (!last)
        throw std::runtime_error("rank limit failed");
    auto call = k::Term::call(*last, {});
    k::CoreLimits budget;
    budget.max_normalization_steps = 2 * k::kMaxExpandedRank + 1;
    if (k::normalize(context, call, budget) != zero)
        throw std::runtime_error("exact unfolding fuel refused");
    --budget.max_normalization_steps;
    const auto shortfall = k::normalize(context, call, budget);
    if (shortfall || shortfall.error().kind != k::CoreErrorKind::NormalizationBudgetExhausted)
        throw std::runtime_error("insufficient unfolding fuel did not fail closed");
    bool passed = false;
    bool refused = false;
    for (std::uint32_t n = 1; n <= 258; ++n) {
        const k::DefId next{last->value + n};
        if (!context.define({next, "wrap", {}, z, call}))
            throw std::runtime_error("unfolding wrapper refused");
        call = k::Term::call(next, {});
        if (n < 253)
            continue;
        const auto normal = k::normalize(context, call);
        if (normal) {
            if (*normal != zero || refused)
                throw std::runtime_error("unexpected normal form across the depth boundary");
            passed = true;
        } else {
            if (normal.error().kind != k::CoreErrorKind::DepthLimitExceeded)
                throw std::runtime_error("unexpected unfolding refusal");
            refused = true;
        }
        batch.add(
            cppl::replay::normalization_case(context, call, normal ? std::optional<k::Term>(*normal) : std::nullopt),
            true, "derived depth " + std::to_string(n));
    }
    if (!passed || !refused)
        throw std::runtime_error("unfolding depth boundary was not reached");
}

void definitions(Batch& batch, const fs::path& root) {
    using cppl::testing::DefinitionVerdict;
    std::array<unsigned, 3> counts{};
    const auto emit = [&](std::span<const std::uint8_t> bytes, const std::string& origin, bool collections = false) {
        const auto observe = [&](const auto& rows, const auto& goal, const auto& proof, DefinitionVerdict verdict) {
            cppl::artifact::EvidenceDocument d;
            d.kernel = k::kKernelVersion;
            d.core = k::kFormalCoreVersion;
            d.definitions = rows;
            cppl::artifact::EvidenceObligation o;
            o.id = "derived";
            o.goal = goal;
            o.proof = proof;
            d.obligations.push_back(std::move(o));
            batch.add(cppl::replay::document(d), verdict == DefinitionVerdict::Proven, origin,
                      verdict == DefinitionVerdict::Refused);
            ++counts.at(static_cast<std::size_t>(verdict));
        };
        if (collections)
            cppl::testing::exercise_collection(bytes, observe);
        else
            cppl::testing::exercise_definition(bytes, observe);
    };
    for (const auto& path : corpus(root / "kernel_definitions"))
        emit(read(path), path.string());
    for (unsigned rank = 0; rank <= k::kMaxExpandedRank; ++rank) {
        const auto n = static_cast<std::uint8_t>(rank);
        const std::array<std::uint8_t, 7> sample{n, 0, 255, 131, n, 8, 16};
        emit(sample, "derived rank " + std::to_string(rank));
    }
    for (unsigned width = 1; width <= 64; ++width) {
        for (std::uint8_t mode = 0; mode < 8; ++mode) {
            const std::array<std::uint8_t, 4> sample{static_cast<std::uint8_t>(width - 1), mode,
                                                     static_cast<std::uint8_t>(mode >> 2U), 32};
            emit(sample, "collection width " + std::to_string(width) + " mode " + std::to_string(mode), true);
        }
    }
    derived_limits(batch);
    if (std::ranges::find(counts, 0U) != counts.end())
        throw std::runtime_error("missing derived verdict");
}
} // namespace

int main(int argc, char** argv) {
    if (argc != 3 && argc != 4)
        return 2;
    try {
        const fs::path root(argv[1]);
        Batch batch(argv[2]);
        if (argc == 4 && std::string_view(argv[3]) == "definitions") {
            definitions(batch, root);
            batch.flush();
            return 0;
        }
        if (argc == 4) {
            const std::string shard_text(argv[3]);
            std::size_t end = 0;
            const auto shard = std::stoull(shard_text, &end);
            if (end != shard_text.size() || shard > 63)
                throw std::runtime_error("invalid stress shard");
            const auto base = std::uint64_t{0x100000000ULL} + static_cast<std::uint64_t>(shard) * 1000000ULL;
            for (const auto& [mode, offset, count] :
                 {std::tuple{gen::Mode::Derivation, 0U, 12000U}, std::tuple{gen::Mode::Arithmetic, 100000U, 6000U},
                  std::tuple{gen::Mode::Automation, 200000U, 3000U}}) {
                unsigned accepted = 0;
                for (unsigned i = 0; i < count; ++i) {
                    const auto seed = base + offset + i;
                    gen::SeededChoices choices(seed);
                    if (proof_case(batch, choices, mode, "stress proof seed " + std::to_string(seed)))
                        ++accepted;
                }
                if (accepted == 0 || accepted == count)
                    throw std::runtime_error("stress proof mode lacks both verdicts");
            }
            for (unsigned i = 0; i < 6000; ++i) {
                const auto seed = base + 300000U + i;
                gen::SeededChoices choices(seed);
                term_case(batch, choices, "stress term seed " + std::to_string(seed));
            }
            for (unsigned i = 0; i < 2500; ++i) {
                const auto seed = base + 400000U + i;
                gen::SeededChoices choices(seed);
                std::vector<std::uint8_t> bytes(1U + choices.below(512));
                for (auto& byte : bytes)
                    byte = static_cast<std::uint8_t>(choices.below(256));
                certificate_case(batch, bytes, "stress certificate seed " + std::to_string(seed));
            }
            batch.flush();
            if (batch.total() < 29500)
                throw std::runtime_error("stress corpus was not exercised");
            std::cout << batch.total() << " stress differential samples exported\n";
            return 0;
        }
        definitions(batch, root);
        // Same seed formula and sample counts as model_oracle_test.cpp.
        for (const auto& [mode, seed, count] : {std::tuple{gen::Mode::Derivation, std::uint64_t{1}, 6000U},
                                                std::tuple{gen::Mode::Arithmetic, std::uint64_t{2}, 3000U},
                                                std::tuple{gen::Mode::Automation, std::uint64_t{3}, 1500U}}) {
            for (unsigned i = 0; i < count; ++i) {
                gen::SeededChoices choices(seed * 1000003U + i);
                proof_case(batch, choices, mode, "seed " + std::to_string(seed) + ":" + std::to_string(i));
            }
        }
        for (unsigned i = 0; i < 3000; ++i) {
            gen::SeededChoices choices(0x51ed270bU + i);
            term_case(batch, choices, "term seed " + std::to_string(i));
        }
        for (const auto& name : {"kernel_proof", "kernel_arithmetic", "kernel_terms", "kernel_certificate"}) {
            for (const auto& path : corpus(root / name)) {
                const auto bytes = read(path);
                gen::ByteChoices choices(bytes);
                const std::string origin = path.string();
                const std::string_view kind(name);
                if (kind == "kernel_proof")
                    proof_case(batch, choices, gen::Mode::Derivation, origin);
                else if (kind == "kernel_arithmetic") {
                    const auto mode = choices.below(4) == 0 ? gen::Mode::Automation : gen::Mode::Arithmetic;
                    proof_case(batch, choices, mode, origin);
                } else if (kind == "kernel_terms")
                    term_case(batch, choices, origin);
                else {
                    certificate_case(batch, bytes, origin);
                }
            }
        }
        batch.flush();
        if (batch.total() <= 13500)
            throw std::runtime_error("differential corpus not exercised");
        std::cout << batch.total() << " differential samples exported\n";
        return 0;
    } catch (const k::InvalidBoxAccess&) {
        std::cerr << "sample export encountered an empty proof component\n";
        return 1;
    } catch (const k::SubstitutionOverflow&) {
        std::cerr << "sample export exceeded the substitution limit\n";
        return 1;
    } catch (const std::exception& e) {
        std::cerr << "sample export failed: " << e.what() << '\n';
        return 1;
    }
}
