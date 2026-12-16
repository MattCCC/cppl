#pragma once

#include "integer.hpp"
#include "rows.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <optional>
#include <string>
#include <vector>

// Enumerating histories. Digit i of a script, least first, is operation i.
namespace semantics::reference {

// What one script does.
using Behaviour = std::function<Outcome(const std::vector<std::int64_t>& operations)>;

inline void state_script(Rows& rows, Tier tier, const std::string& probe, std::int64_t base,
                         const std::vector<std::int64_t>& operations, std::optional<std::int64_t> extra,
                         const Behaviour& behaviour) {
    Integer script;
    for (std::size_t i = operations.size(); i-- > 0;)
        script = script * base + operations[i];
    std::vector<Integer> arguments{script, static_cast<std::int64_t>(operations.size())};
    if (extra)
        arguments.emplace_back(*extra);

    rows.state(tier, probe, arguments, {behaviour(operations)});
}

// Every script of at most `formal` operations for both sides, every one of at
// most `host` for the compiler, and `samples` random longer ones.
inline void enumerate(Rows& rows, const std::string& probe, std::int64_t base, std::size_t formal, std::size_t host,
                      std::size_t longest, Random& random, std::int64_t samples, std::optional<std::int64_t> extra,
                      const Behaviour& behaviour) {
    for (std::size_t length = 0; length <= host; ++length) {
        std::vector<std::int64_t> operations(length, 0);
        const Tier tier = length <= formal ? Tier::Formal : Tier::Host;
        while (true) {
            state_script(rows, tier, probe, base, operations, extra, behaviour);
            std::size_t place = 0;
            while (place < length && ++operations[place] == base)
                operations[place++] = 0;
            if (place == length)
                break;
        }
    }
    for (std::int64_t i = 0; i < samples; ++i) {
        const std::size_t length =
            host + 1 + static_cast<std::size_t>(random.below(static_cast<std::int64_t>(longest - host)));
        std::vector<std::int64_t> operations;
        while (operations.size() < length)
            operations.push_back(random.below(base));
        state_script(rows, Tier::Host, probe, base, operations, extra, behaviour);
    }
}

// A sequence as the standard describes one: positions and nothing else. It is
// not the library's vector, which is what the probes are about.
class Sequence {
  public:
    [[nodiscard]] std::int64_t size() const {
        return static_cast<std::int64_t>(size_);
    }
    [[nodiscard]] bool empty() const {
        return size_ == 0;
    }
    void append(std::int64_t value) {
        if (size_ == items_.size())
            std::abort();
        items_[size_++] = value;
    }
    void remove_last() {
        --size_;
    }
    void remove_all() {
        size_ = 0;
    }
    [[nodiscard]] std::int64_t& at(std::int64_t index) {
        return items_.at(static_cast<std::size_t>(index));
    }
    // The size, then the elements, in base 32 after a leading 1.
    [[nodiscard]] Integer digest() const {
        Integer result = 32 + size();
        for (std::size_t i = 0; i < size_; ++i)
            result = result * 32 + items_[i];
        return result;
    }

  private:
    std::array<std::int64_t, 32> items_{};
    std::size_t size_ = 0;
};

} // namespace semantics::reference
