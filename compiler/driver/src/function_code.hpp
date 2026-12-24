#pragma once

#include "ir_text.hpp"

#include <cstddef>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace cppl::driver::detail {

// Where a function goes on: to a block, and from the one whose values that block
// takes.
struct Way {
    std::size_t to = 0;
    std::size_t from = 0;
};

// A function of a unit by the ways between its blocks, each named by its place
// in the text, the first one 0. Where a call throws is no way: it is told apart,
// as the handler of the block that the call ends.
class FunctionCode {
  public:
    // Reads the text that a definition of a function has (CodeDefinition).
    explicit FunctionCode(std::string_view text);

    // Whether each line and each way is one this reader knows the use of.
    [[nodiscard]] bool understood() const {
        return understood_;
    }
    [[nodiscard]] const Statement& heading() const {
        return text_.heading;
    }
    [[nodiscard]] std::string_view personality() const {
        return text_.personality;
    }
    [[nodiscard]] const std::vector<Block>& blocks() const {
        return text_.blocks;
    }

    // Where the function goes from the end of a block, in the order the block
    // names it, past every block that does nothing but lead on: Clang writes one
    // more of those where a handler stands beside it.
    [[nodiscard]] const std::vector<Way>& ways(std::size_t block) const {
        return ways_[block];
    }
    // Where it goes on if the call at the end of a block throws. Nothing where
    // no such call has a handler.
    [[nodiscard]] std::optional<std::size_t> handler(std::size_t block) const;

    // How many ways lead to each block that is reached from `start` without
    // entering one of `ends`. To begin in one counts as a way to it.
    [[nodiscard]] std::unordered_map<std::size_t, std::size_t> reached(
        std::size_t start, const std::unordered_map<std::size_t, std::size_t>& ends) const;

    // Which tokens of `phi`, a value chosen by the block that leads to it, are
    // the value for `way`, as the first of them and the one past the last.
    // Nothing where it says none.
    [[nodiscard]] std::optional<std::pair<std::size_t, std::size_t>> chosen(const Statement& phi, const Way& way) const;
    // How many tokens of `phi` stand before its first choice.
    [[nodiscard]] static std::size_t choices(const Statement& phi);

    // The instruction that makes the variable `name`, null for another value.
    [[nodiscard]] const Statement* variable(std::string_view name) const;
    // Whether the function, where nothing throws, never reads the variable
    // `name`, only writes it. It is then no part of what the function does
    // there: Clang keeps how far it has come in one for a handler to read, and
    // leaves that out where it leaves out the handler.
    [[nodiscard]] bool unread(std::string_view name) const {
        return unread_.contains(name);
    }

    // Whether memory is only read through the pointer `name` and what is
    // computed from it, so that no one learns where it points.
    [[nodiscard]] bool only_read(std::string_view name) const;

  private:
    void find_ways(std::size_t block);
    [[nodiscard]] Way past(std::size_t from, std::size_t to) const;
    void find_uses();

    FunctionText text_;
    std::unordered_map<std::string_view, std::size_t> labels_;
    std::vector<std::vector<Way>> ways_;
    std::unordered_map<std::size_t, std::size_t> handlers_;
    std::unordered_map<std::string_view, const Statement*> variables_;
    std::unordered_set<std::string_view> unread_;
    std::unordered_map<std::string_view, std::vector<const Statement*>> uses_;
    bool understood_ = true;
};

// The variable that an instruction names only to write it or to say when its
// lifetime begins or ends. Empty for any other instruction.
[[nodiscard]] std::string_view written_variable(const Statement& statement);

// Whether an instruction copies memory from one place to another.
[[nodiscard]] bool copies_memory(const Statement& statement);

} // namespace cppl::driver::detail
