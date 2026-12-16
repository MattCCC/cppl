#pragma once

#include "integer.hpp"

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

// How the reference states an expectation. It knows the probes by the contract
// each states in its source and nothing of the host compiler's answer or of
// the model under formal/rocq: it includes neither (verify_native_semantics.sh
// checks that).
namespace semantics::reference {

struct Outcome {
    std::string text;

    static Outcome value(const Integer& number) {
        return {"value:" + number.text()};
    }
    static Outcome raised(const std::string& kind) {
        return {"raise:" + kind};
    }
    static Outcome undefined() {
        return {"undefined"};
    }
    static Outcome terminated() {
        return {"terminate"};
    }
};

// Formal rows are run by the compiler and by the Rocq semantics, host rows by
// the compiler alone. A sweep is a formal row run again with each of its
// allocations refused in turn.
enum class Tier : std::uint8_t { Formal, Host, Sweep };

class Rows {
  public:
    explicit Rows(std::ostream& out) : out_(out) {}

    // Every outcome the standard permits; an unspecified choice has several.
    void state(Tier tier, const std::string& probe, const std::vector<Integer>& arguments,
               std::vector<Outcome> permitted) {
        std::vector<std::string> texts;
        for (auto& outcome : permitted)
            texts.push_back(std::move(outcome.text));
        std::sort(texts.begin(), texts.end());
        texts.erase(std::unique(texts.begin(), texts.end()), texts.end());
        out_ << (tier == Tier::Formal ? 'F' : tier == Tier::Sweep ? 'S' : 'H') << '\t' << probe;
        for (std::size_t i = 0; i < 3; ++i)
            out_ << '\t' << (i < arguments.size() ? arguments[i].text() : "0");
        out_ << '\t';
        for (std::size_t i = 0; i < texts.size(); ++i)
            out_ << (i == 0 ? "" : "|") << texts[i];
        out_ << '\n';
    }
    void state(const std::string& probe, const std::vector<Integer>& arguments, const Outcome& outcome) {
        state(Tier::Formal, probe, arguments, {outcome});
    }
    void value(const std::string& probe, const std::vector<Integer>& arguments, const Integer& number) {
        state(probe, arguments, Outcome::value(number));
    }

  private:
    std::ostream& out_;
};

// Events in order, as the hexadecimal digits after a leading 1.
class Events {
  public:
    Events& operator<<(std::int64_t event) {
        number_ = number_ * 16 + event;
        return *this;
    }
    [[nodiscard]] const Integer& number() const {
        return number_;
    }

  private:
    Integer number_ = 1;
};

// The generator splitmix64 of Steele, Lea and Flood: a seed names a run.
class Random {
  public:
    explicit Random(std::uint64_t seed) : state_(seed) {}
    std::uint64_t next() {
        state_ += 0x9e3779b97f4a7c15U;
        std::uint64_t z = state_;
        z = (z ^ (z >> 30U)) * 0xbf58476d1ce4e5b9U;
        z = (z ^ (z >> 27U)) * 0x94d049bb133111ebU;
        return z ^ (z >> 31U);
    }
    std::int64_t below(std::int64_t bound) {
        return static_cast<std::int64_t>(next() % static_cast<std::uint64_t>(bound));
    }

  private:
    std::uint64_t state_;
};

void arithmetic(Rows& rows, Random random, std::int64_t samples);
void expressions(Rows& rows, Random random, std::int64_t samples);
void control(Rows& rows);
void lifetime(Rows& rows);
void ownership(Rows& rows);
void containers(Rows& rows, Random random, std::int64_t samples);
void storage(Rows& rows, Random random, std::int64_t samples);
void exhaustion(Rows& rows);
void forms(Rows& rows);
void kernel(Rows& rows, Random random, std::int64_t samples);

} // namespace semantics::reference
