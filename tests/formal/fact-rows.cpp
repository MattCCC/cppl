// Exercise the entire existing lemma table through serialization and replay.
// This is not a second implementation of a lemma row: the native builder
// supplies the proposition, but each expected verdict is fixed by the test.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/floating.hpp"
#include "cppl/kernel/integer_facts.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <fstream>
#include <iostream>
#include <optional>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace k = cppl::kernel;
namespace a = cppl::artifact;
namespace {
class Document {
  public:
    Document() {
        data_.kernel = k::kKernelVersion;
        data_.core = k::kFormalCoreVersion;
    }
    void add(std::string id, k::Proposition goal, k::ProofTerm proof, bool accept) {
        a::EvidenceObligation o;
        o.id = std::move(id);
        o.goal = std::move(goal);
        o.proof = std::move(proof);
        expected_ += std::string(accept ? "PROVEN " : "REJECTED ") + std::to_string(data_.obligations.size()) + '\n';
        data_.obligations.push_back(std::move(o));
    }
    void write(const std::string& base) {
        std::ofstream evidence(base + ".evidence", std::ios::binary);
        std::ofstream expected(base + ".expected", std::ios::binary);
        evidence << a::write_evidence(data_);
        expected << expected_ << "COMPLETE " << data_.obligations.size() << '\n';
        evidence.close();
        expected.close();
        if (!evidence || !expected)
            throw std::runtime_error("cannot write lemma replay tests");
    }
    std::size_t count() const {
        return data_.obligations.size();
    }

  private:
    a::EvidenceDocument data_;
    std::string expected_;
};

void float_cases(Document& doc, std::uint32_t row, const std::vector<k::Type>& types, std::size_t& valid) {
    const auto goal = k::float_row(row, types);
    if (!goal)
        return;
    ++valid;
    const std::string id = "float-" + std::to_string(row) + "-" + std::to_string(valid);
    doc.add(id + "-ok", *goal, k::ProofTerm{k::FloatFact{row, types}}, true);
    doc.add(id + "-wrong-row", *goal, k::ProofTerm{k::FloatFact{k::kFloatRows, types}}, false);
    doc.add(id + "-wrong-goal", k::Proposition{k::Falsity{}}, k::ProofTerm{k::FloatFact{row, types}}, false);
    auto extra = types;
    extra.push_back(types.front());
    doc.add(id + "-extra-type", *goal, k::ProofTerm{k::FloatFact{row, std::move(extra)}}, false);
    doc.add(id + "-missing-type", *goal, k::ProofTerm{k::FloatFact{row, {}}}, false);
}
void int_cases(Document& doc, std::uint32_t row, const k::Type& type, std::size_t& valid) {
    const std::vector<k::Type> types{type};
    const auto goal = k::int_row(row, types);
    if (!goal)
        return;
    ++valid;
    const std::string id = "int-" + std::to_string(row) + "-" + std::to_string(valid);
    doc.add(id + "-ok", *goal, k::ProofTerm{k::IntFact{row, types}}, true);
    doc.add(id + "-wrong-row", *goal, k::ProofTerm{k::IntFact{k::kIntRows, types}}, false);
    doc.add(id + "-wrong-goal", k::Proposition{k::Falsity{}}, k::ProofTerm{k::IntFact{row, types}}, false);
    doc.add(id + "-extra-type", *goal, k::ProofTerm{k::IntFact{row, {type, type}}}, false);
    doc.add(id + "-missing-type", *goal, k::ProofTerm{k::IntFact{row, {}}}, false);
}
} // namespace
int main(int argc, char** argv) {
    if (argc != 2)
        return 2;
    try {
        Document doc;
        const std::array formats{k::Type{k::FloatType{k::FloatFormat::Binary32}},
                                 k::Type{k::FloatType{k::FloatFormat::Binary64}}};
        const std::array<std::uint16_t, 9> widths{1, 2, 8, 16, 24, 32, 53, 63, 64};
        std::size_t floats = 0, ints = 0;
        for (std::uint32_t row = 0; row < k::kFloatRows; ++row) {
            const auto before = floats;
            for (const auto& f : formats) {
                float_cases(doc, row, {f}, floats);
                for (const auto& g : formats)
                    float_cases(doc, row, {f, g}, floats);
                for (const auto width : widths) {
                    for (const auto sign : {k::Signedness::Unsigned, k::Signedness::Signed}) {
                        const k::Type t{k::IntType{width, sign}};
                        float_cases(doc, row, {f, t}, floats);
                        float_cases(doc, row, {t, f}, floats);
                    }
                }
                // Some rows quantify mathematical integers rather than a
                // machine width. Query the actual row API for those too.
                float_cases(doc, row, {f, k::Type{k::kMathInteger}}, floats);
                float_cases(doc, row, {k::Type{k::kMathInteger}, f}, floats);
            }
            if (before == floats)
                throw std::runtime_error("float lemma row not covered: " + std::to_string(row));
        }
        for (std::uint32_t row = 0; row < k::kIntRows; ++row) {
            const auto before = ints;
            for (const auto width : widths) {
                int_cases(doc, row, k::Type{k::IntType{width, k::Signedness::Signed}}, ints);
                int_cases(doc, row, k::Type{k::IntType{width, k::Signedness::Unsigned}}, ints);
            }
            int_cases(doc, row, k::Type{k::kMathInteger}, ints);
            if (before == ints)
                throw std::runtime_error("integer lemma row not covered: " + std::to_string(row));
        }
        if (doc.count() != (floats + ints) * 5U)
            throw std::runtime_error("incomplete fact mutation matrix");
        doc.write(argv[1]);
        std::cout << floats << " float and " << ints << " integer row/type instances; " << doc.count()
                  << " known-answer obligations\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
