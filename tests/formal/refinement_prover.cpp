// Proposes evidence for the goals the Rocq model reconstructs from an
// observation (`cppl-refinement-checker --goals`) and writes the certification
// input made of both. Nothing it writes is believed: the extracted checker
// reconstructs the goals again and checks every proof against them.
#include "cppl/automation/evidence.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "refinement_snapshot.hpp"

#include <cstddef>
#include <cstdint>
#include <exception>
#include <expected>
#include <fstream>
#include <iostream>
#include <iterator>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace k = cppl::kernel;
namespace {

// One item of the wire: `head` is a record's tag, or the form or atom itself.
struct Item {
    std::string head;
    std::vector<Item> children;
};

class Reader {
  public:
    explicit Reader(std::string_view text) : text_(text) {}
    Item document() {
        Item result = item();
        if (peek() != '\0') {
            refuse("trailing input");
        }
        return result;
    }

  private:
    [[noreturn]] static void refuse(const std::string& why) {
        throw std::runtime_error("the goals are not a wire document: " + why);
    }
    char peek() {
        while (at_ < text_.size() && (text_[at_] == ' ' || text_[at_] == '\n')) {
            ++at_;
        }
        return at_ < text_.size() ? text_[at_] : '\0';
    }
    std::string atom() {
        peek();
        const std::size_t end = text_.find_first_of(" \n()", at_);
        const std::string_view word = text_.substr(at_, end == std::string_view::npos ? end : end - at_);
        if (word.empty()) {
            refuse("expected an atom");
        }
        at_ += word.size();
        return std::string(word);
    }
    Item item() {
        if (peek() != '(') {
            return {atom(), {}};
        }
        ++at_;
        Item result{atom(), {}};
        if (result.head == "R") {
            result.head = atom();
        }
        while (peek() != ')') {
            if (peek() == '\0') {
                refuse("unexpected end");
            }
            result.children.push_back(item());
        }
        ++at_;
        return result;
    }
    std::string_view text_;
    std::size_t at_ = 0;
};

const Item& child(const Item& item, std::string_view head, std::size_t index, std::size_t count) {
    if (item.head != head || item.children.size() != count) {
        throw std::runtime_error("expected " + std::string(head) + " with " + std::to_string(count) + " fields, not " +
                                 item.head);
    }
    return item.children[index];
}

std::uint64_t natural(const Item& item) {
    return std::stoull(child(item, "N", 0, 1).head);
}

k::Wide integer(const Item& item) {
    const std::string& digits = child(item, "I", 0, 1).head;
    k::Wide value = 0;
    for (const char digit : digits) {
        if (digit != '-') {
            value = (value * 10) - (digit - '0');
        }
    }
    return digits.front() == '-' ? value : -value;
}

k::IntType integer_type(const Item& item) {
    return {static_cast<std::uint16_t>(natural(child(item, "KIntType", 0, 2))),
            static_cast<k::Signedness>(natural(child(item, "KIntType", 1, 2)))};
}

k::Type type(const Item& item) {
    return {integer_type(child(item, "KType", 0, 1))};
}

k::Term term(const Item& item) {
    const Item& node = child(item, "KTerm", 0, 1);
    if (node.head == "KVar") {
        return {k::Var{{static_cast<std::uint32_t>(natural(child(node, "KVar", 0, 1)))}}};
    }
    if (node.head == "KLiteral") {
        return {k::Literal{integer_type(child(node, "KLiteral", 0, 2)), integer(child(node, "KLiteral", 1, 2))}};
    }
    k::Prim result{
        static_cast<k::PrimOp>(natural(child(node, "KPrim", 0, 3))), integer_type(child(node, "KPrim", 1, 3)), {}};
    for (const Item& argument : child(node, "KPrim", 2, 3).children) {
        result.arguments.push_back(term(argument));
    }
    return {std::move(result)};
}

// The goals of the admitted fragment use these formers and no other.
k::Proposition proposition(const Item& item) {
    const Item& node = child(item, "KProp", 0, 1);
    if (node.head == "KForall") {
        return k::Proposition::for_all(type(child(node, "KForall", 0, 2)), proposition(child(node, "KForall", 1, 2)));
    }
    if (node.head == "KExists") {
        return k::Proposition::exists(type(child(node, "KExists", 0, 2)), proposition(child(node, "KExists", 1, 2)));
    }
    if (node.head == "KImplies") {
        return k::Proposition::implication(proposition(child(node, "KImplies", 0, 2)),
                                           proposition(child(node, "KImplies", 1, 2)));
    }
    if (node.head == "KAnd") {
        return k::Proposition::conjunction(proposition(child(node, "KAnd", 0, 2)),
                                           proposition(child(node, "KAnd", 1, 2)));
    }
    if (node.head == "KOr") {
        return k::Proposition::disjunction(proposition(child(node, "KOr", 0, 2)),
                                           proposition(child(node, "KOr", 1, 2)));
    }
    if (node.head == "KFalsity") {
        return k::Proposition::falsity();
    }
    return k::Proposition::equality(type(child(node, "KEq", 0, 3)), term(child(node, "KEq", 1, 3)),
                                    term(child(node, "KEq", 2, 3)));
}

std::string contents(const char* path) {
    std::ifstream file(path, std::ios::binary);
    std::string text{std::istreambuf_iterator<char>(file), std::istreambuf_iterator<char>()};
    if (!file) {
        throw std::runtime_error(std::string("cannot read ") + path);
    }
    while (!text.empty() && text.back() == '\n') {
        text.pop_back();
    }
    return text;
}

void prove(const char* observation, const char* goals, const char* output) {
    const std::string wire = contents(observation);
    const std::string requested = contents(goals);
    const Item document = Reader(requested).document();
    std::ofstream file(output, std::ios::binary);
    file << "(R CertificationInput " << wire << ' ';
    std::vector<std::optional<k::ProofTerm>> proofs;
    for (const Item& claim : child(document, "RefinementGoals", 0, 1).children) {
        const k::Proposition goal = proposition(child(claim, "RefinementClaim", 2, 3));
        const k::Context context;
        auto evidence = cppl::automation::propose(context, goal);
        if (!evidence || !k::check(context, goal, evidence->proof, k::CoreLimits{})) {
            throw std::runtime_error("no evidence was found for: " + k::describe(goal));
        }
        proofs.emplace_back(std::move(evidence->proof));
    }
    cppl::driver::detail::refinement_snapshot::Writer(file).write(proofs);
    file << ")\n";
    file.close();
    if (!file) {
        throw std::runtime_error(std::string("cannot write ") + output);
    }
}

} // namespace

int main(int argc, char** argv) {
    if (argc != 4) {
        std::cerr << "usage: cppl-formal-refinement-prover OBSERVATION GOALS OUTPUT\n";
        return 2;
    }
    try {
        prove(argv[1], argv[2], argv[3]);
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
