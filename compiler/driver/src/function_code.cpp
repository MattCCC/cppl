#include "function_code.hpp"

#include "ir_text.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace cppl::driver::detail {
namespace {

// A choice of a `phi`, `[ value, %block ]`: where its bracket stands, and the
// name of the block.
struct Choice {
    std::size_t begin = 0;
    std::size_t end = 0; // of the value
    std::string_view block;
};

// The choices of a `phi`, the last first. They stand at its end, each in
// brackets of its own; a type before them may have brackets too, but none that
// ends in the name of a block.
std::vector<Choice> choices_of(const Statement& phi) {
    const std::vector<Token>& tokens = phi.tokens;
    std::vector<Choice> found;
    std::size_t end = tokens.size();
    while (end >= 4 && tokens[end - 1].is("]") && tokens[end - 2].kind == TokenKind::Local && tokens[end - 3].is(",")) {
        std::size_t depth = 0;
        std::size_t begin = end;
        do {
            --begin;
            depth += tokens[begin].closes() ? 1U : 0U;
            depth -= tokens[begin].opens() ? 1U : 0U;
        } while (begin > 0 && depth > 0);
        found.push_back(Choice{begin, end - 3, tokens[end - 2].text});
        if (begin == 0 || !tokens[begin - 1].is(",")) {
            break;
        }
        end = begin - 1;
    }
    return found;
}

} // namespace

std::string_view written_variable(const Statement& statement) {
    const std::vector<Token>& tokens = statement.tokens;
    if (operation(statement) == "store") {
        // `store type value, ptr %place`, which a `volatile` or an `atomic`
        // after the first word makes more than a write.
        std::size_t depth = 0;
        for (std::size_t index = 1; index + 2 < tokens.size(); ++index) {
            if (index == 1 && (tokens[index].is("volatile") || tokens[index].is("atomic"))) {
                return {};
            }
            if (depth == 0 && tokens[index].is(",") && tokens[index + 1].is("ptr")) {
                return tokens[index + 2].kind == TokenKind::Local ? tokens[index + 2].text : std::string_view{};
            }
            depth += tokens[index].opens() ? 1U : 0U;
            depth -= tokens[index].closes() && depth > 0 ? 1U : 0U;
        }
        return {};
    }
    const std::optional<Token> callee = called(statement);
    if (callee.has_value() && callee->kind == TokenKind::Global && callee->text.starts_with("llvm.lifetime.")) {
        const auto named = std::ranges::find(tokens, TokenKind::Local, &Token::kind);
        return named != tokens.end() ? named->text : std::string_view{};
    }
    return {};
}

bool copies_memory(const Statement& statement) {
    const std::optional<Token> callee = called(statement);
    return callee.has_value() && callee->kind == TokenKind::Global &&
           (callee->text.starts_with("llvm.memcpy.") || callee->text.starts_with("llvm.memmove."));
}

FunctionCode::FunctionCode(std::string_view text) : text_(read_function_text(text)), understood_(text_.understood) {
    for (std::size_t index = 1; index < text_.blocks.size(); ++index) {
        labels_.emplace(text_.blocks[index].label, index);
    }
    ways_.resize(text_.blocks.size());
    for (std::size_t index = 0; index < text_.blocks.size(); ++index) {
        find_ways(index);
    }
    find_uses();
}

std::optional<std::size_t> FunctionCode::handler(std::size_t block) const {
    const auto found = handlers_.find(block);
    return found == handlers_.end() ? std::nullopt : std::optional(found->second);
}

const Statement* FunctionCode::variable(std::string_view name) const {
    const auto found = variables_.find(name);
    return found == variables_.end() ? nullptr : found->second;
}

Way FunctionCode::past(std::size_t from, std::size_t to) const {
    for (std::size_t steps = 0; steps < text_.blocks.size(); ++steps) {
        const std::vector<Statement>& statements = text_.blocks[to].statements;
        // `br label %next`
        if (statements.size() != 1 || operation(statements.front()) != "br" || statements.front().tokens.size() != 3) {
            break;
        }
        const auto next = labels_.find(statements.front().tokens[2].text);
        if (next == labels_.end() || next->second == to) {
            break;
        }
        from = to;
        to = next->second;
    }
    return Way{to, from};
}

void FunctionCode::find_ways(std::size_t block) {
    if (text_.blocks[block].statements.empty()) {
        understood_ = false;
        return;
    }
    const Statement& last = text_.blocks[block].statements.back();
    std::vector<std::size_t> named;
    for (std::size_t at = 0; at + 1 < last.tokens.size(); ++at) {
        if (last.tokens[at].is("label") && last.tokens[at + 1].kind == TokenKind::Local) {
            const auto place = labels_.find(last.tokens[at + 1].text);
            if (place == labels_.end()) {
                understood_ = false;
                return;
            }
            named.push_back(place->second);
        }
    }
    if (operation(last) == "invoke") {
        // `invoke ... to label %next unwind label %handler`
        if (named.size() != 2) {
            understood_ = false;
            return;
        }
        handlers_.emplace(block, named.back());
        named.pop_back();
    }
    for (const std::size_t to : named) {
        ways_[block].push_back(past(block, to));
    }
}

void FunctionCode::find_uses() {
    const std::unordered_map<std::size_t, std::size_t> run = reached(0, {});
    std::unordered_set<std::string_view> read;
    for (std::size_t block = 0; block < text_.blocks.size(); ++block) {
        for (const Statement& statement : text_.blocks[block].statements) {
            const bool makes = block == 0 && operation(statement) == "alloca";
            if (makes) {
                variables_.emplace(statement.tokens.front().text, &statement);
            }
            const std::string_view written = written_variable(statement);
            for (const Token& token : statement.tokens) {
                if (token.kind != TokenKind::Local) {
                    continue;
                }
                uses_[token.text].push_back(&statement);
                // The name it writes stands at one place of the text, and may
                // stand at another too, as the value it writes.
                if (!makes && token.text.data() != written.data() && run.contains(block)) {
                    read.insert(token.text);
                }
            }
        }
    }
    for (const auto& [name, made] : variables_) {
        if (!read.contains(name)) {
            unread_.insert(name);
        }
    }
}

std::unordered_map<std::size_t, std::size_t> FunctionCode::reached(
    std::size_t start, const std::unordered_map<std::size_t, std::size_t>& ends) const {
    std::unordered_map<std::size_t, std::size_t> entered{{start, 1}};
    std::vector<std::size_t> open{start};
    while (!open.empty()) {
        const std::size_t at = open.back();
        open.pop_back();
        for (const Way& way : ways_[at]) {
            if (!ends.contains(way.to) && ++entered[way.to] == 1) {
                open.push_back(way.to);
            }
        }
    }
    return entered;
}

std::size_t FunctionCode::choices(const Statement& phi) {
    const std::vector<Choice> found = choices_of(phi);
    return found.empty() ? 0 : found.back().begin;
}

std::optional<std::pair<std::size_t, std::size_t>> FunctionCode::chosen(const Statement& phi, const Way& way) const {
    for (const Choice& choice : choices_of(phi)) {
        // The first block has no name in the text, or none that is told apart.
        if (way.from == 0 ? !labels_.contains(choice.block) : choice.block == text_.blocks[way.from].label) {
            return std::pair{choice.begin + 1, choice.end};
        }
    }
    return std::nullopt;
}

bool FunctionCode::only_read(std::string_view name) const {
    const auto used = uses_.find(name);
    return used == uses_.end() || std::ranges::all_of(used->second, [this, name](const Statement* use) {
               const std::string_view does = operation(*use);
               if (does == "getelementptr") {
                   const std::string_view result = use->tokens.front().text;
                   return result == name || only_read(result);
               }
               return does == "load" || copies_memory(*use);
           });
}

} // namespace cppl::driver::detail
