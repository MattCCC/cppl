#include "code_meaning.hpp"

#include "cppl/source/digest.hpp"
#include "function_code.hpp"
#include "ir_text.hpp"
#include "unit_code.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <memory>
#include <optional>
#include <ranges>
#include <set>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace cppl::driver::detail {
namespace {

// The most instructions written for one definition, and the most ways an
// exception may take through it. A definition past either is not compared.
constexpr std::size_t kMaxWritten = std::size_t{1} << 20U;
constexpr std::size_t kMaxThrown = std::size_t{1} << 14U;

void mark(source::Hasher& hasher, char kind) {
    hasher.update_u8(static_cast<std::uint8_t>(kind));
}

} // namespace

// A function of the unit, written from its first block, as it runs where
// nothing it calls throws, and from each block that a call goes on at where its
// callee does.
struct Meanings::Function {
    // A call that has a handler: the block that runs where it throws, and how
    // many calls were written of the part before it.
    struct Site {
        const Statement* call = nullptr;
        std::size_t handler = 0;
        std::size_t place = 0;
    };

    struct Part {
        source::Digest digest;
        std::vector<Site> sites;
        std::vector<std::string> own; // the functions of the unit alone it names
    };

    // A write to a variable that only a handler reads: the block it stands in
    // and how many calls were written before it.
    struct Write {
        const Statement* store = nullptr;
        std::size_t block = 0;
        std::size_t place = 0;
    };

    explicit Function(std::string_view text) : code(text), known(code.understood()) {}

    FunctionCode code;
    // Whether the function is understood and reaches nothing of its unit alone.
    bool known;
    // Each part written, by its first block.
    std::map<std::size_t, Part> parts;
    // When each value and each block was first named in the part from the first
    // block of all, and what that writes for the handlers.
    std::unordered_map<std::string_view, std::size_t> values;
    std::unordered_map<std::size_t, std::size_t> places;
    std::unordered_map<std::string_view, std::vector<Write>> writes;
};

// Writes one part of a function. A handler names what the function had done
// before by its place in that, and ends where it goes back there.
class Meanings::PartWriter {
  public:
    PartWriter(Meanings& meanings, Function& function, std::size_t start)
        : meanings_(meanings),
          function_(function),
          start_(start),
          part_(function.parts[start]) {}

    void write() {
        const FunctionCode& code = function_.code;
        if (start_ == 0) {
            // Its own name is what it is compared under, or the unit's alone.
            const Statement& heading = code.heading();
            const auto name = std::ranges::find(heading.tokens, TokenKind::Global, &Token::kind);
            const auto at = static_cast<std::size_t>(name - heading.tokens.begin());
            say(heading, 0, at);
            say(heading, at + 1);
            attributes(heading, false);
        } else {
            hasher_.update_field(code.personality());
        }
        const std::unordered_map<std::size_t, std::size_t> entered = code.reached(start_, ends());
        std::unordered_set<std::size_t> said;
        std::vector<std::size_t> open{start_};
        while (!open.empty()) {
            std::size_t at = open.back();
            open.pop_back();
            if (!said.insert(at).second) {
                continue;
            }
            mark(hasher_, 'B');
            chain_ = place(at);
            while (block(at)) {
                // It goes on in one place. Where nothing else leads there, the
                // two are one block.
                const Way& next = code.ways(at).front();
                if (ends().contains(next.to) || entered.at(next.to) != 1) {
                    mark(hasher_, 'J');
                    place(next.to);
                    take_values(next);
                    break;
                }
                take_values(next);
                at = next.to;
                said.insert(at);
            }
            for (const Way& next : std::ranges::reverse_view(code.ways(at))) {
                if (!ends().contains(next.to)) {
                    open.push_back(next.to);
                }
            }
        }
        part_.digest = hasher_.finish();
    }

  private:
    // Where a handler goes back to what the function does where nothing throws.
    [[nodiscard]] const std::unordered_map<std::size_t, std::size_t>& ends() const {
        static const std::unordered_map<std::size_t, std::size_t> kNone;
        return start_ == 0 ? kNone : function_.places;
    }

    // Writes a block, and says whether it ends by going on in one place, which
    // is not written then.
    bool block(std::size_t at) {
        const std::vector<Statement>& statements = function_.code.blocks()[at].statements;
        if (!function_.known) {
            return false;
        }
        meanings_.written_ += statements.size();
        if (meanings_.written_ > kMaxWritten) {
            function_.known = false;
            return false;
        }
        for (const Statement& statement : statements) {
            const std::string_view does = operation(statement);
            if (at == 0 && does == "alloca") {
                continue; // written where the variable is first named
            }
            if (does == "br" && function_.code.ways(at).size() == 1) {
                return true;
            }
            if (const std::string_view variable = written_variable(statement);
                start_ == 0 && function_.code.unread(variable)) {
                if (does == "store") {
                    function_.writes[variable].push_back(Function::Write{&statement, chain_, calls_});
                }
                continue;
            }
            mark(hasher_, '.');
            if (does == "phi") {
                // What it takes from a block is written where that leads here.
                const std::size_t end = FunctionCode::choices(statement);
                function_.known = function_.known && end != 0;
                say(statement, 0, end);
                continue;
            }
            if (does == "invoke") {
                const std::optional<std::size_t> handler = function_.code.handler(at);
                part_.sites.push_back(Function::Site{&statement, handler.value_or(0), calls_++});
                const auto to =
                    std::ranges::find_if(statement.tokens, [](const Token& token) { return token.is("to"); });
                say(statement, 0, static_cast<std::size_t>(to - statement.tokens.begin()));
                attributes(statement, true);
                return true;
            }
            calls_ += does == "call" ? 1U : 0U;
            say(statement, 0);
            attributes(statement, true);
        }
        for (const Way& next : function_.code.ways(at)) {
            mark(hasher_, '>');
            place(next.to);
            take_values(next);
        }
        return false;
    }

    // What the values that the block at the end of `way` chooses are for the
    // block it comes from.
    void take_values(const Way& way) {
        for (const Statement& phi : function_.code.blocks()[way.to].statements) {
            if (operation(phi) != "phi") {
                return;
            }
            const std::optional<std::pair<std::size_t, std::size_t>> value = function_.code.chosen(phi, way);
            if (!value.has_value()) {
                function_.known = false;
                return;
            }
            mark(hasher_, '=');
            say(phi, value->first, value->second);
        }
    }

    void say(const Statement& statement, std::size_t begin, std::optional<std::size_t> end = std::nullopt) {
        const std::size_t last = std::min(end.value_or(statement.tokens.size()), statement.tokens.size());
        for (std::size_t index = begin; index < last && function_.known; ++index) {
            const Token& token = statement.tokens[index];
            if (token.is("label")) {
                ++index; // written with the ways on
            } else if (token.is("invoke")) {
                function_.known = meanings_.write(Token{TokenKind::Word, "call"}, hasher_);
            } else if (token.kind == TokenKind::Local && meanings_.code_.type(token.text).empty()) {
                local(token.text);
            } else if (token.kind == TokenKind::Global) {
                global(token, statement);
            } else {
                function_.known = !token.is("blockaddress") && meanings_.write(token, hasher_);
            }
        }
    }

    // The attributes of a call or, for the heading, of the function. Whether an
    // exception leaves the function is told by what it calls: Clang writes it
    // down of a function that is not declared so too, where it has found it.
    void attributes(const Statement& statement, bool call) {
        const AttributeGroup* group = meanings_.code_.group(statement.attributes);
        mark(hasher_, call && group != nullptr && group->silent ? 'n' : '#');
        hasher_.update_field(group != nullptr ? std::string_view(group->others) : std::string_view{});
    }

    // A value, by when it was first named. A variable then says what it is and,
    // where only a handler reads it, what was written to it.
    void local(std::string_view name) {
        if (start_ != 0) {
            if (const auto before = function_.values.find(name); before != function_.values.end()) {
                mark(hasher_, '%');
                hasher_.update_u64(before->second);
                return;
            }
        }
        std::unordered_map<std::string_view, std::size_t>& values = start_ == 0 ? function_.values : values_;
        const auto [value, added] = values.emplace(name, values.size());
        mark(hasher_, start_ == 0 ? '%' : '&');
        hasher_.update_u64(value->second);
        const Statement* variable = added ? function_.code.variable(name) : nullptr;
        if (variable == nullptr) {
            return;
        }
        say(*variable, 1);
        if (const auto written = function_.writes.find(name); start_ != 0 && written != function_.writes.end()) {
            for (const Function::Write& write : written->second) {
                mark(hasher_, 's');
                hasher_.update_u64(write.block);
                hasher_.update_u64(write.place);
                say(*write.store, 0);
            }
        }
    }

    std::size_t place(std::size_t block) {
        if (const auto end = ends().find(block); end != ends().end()) {
            mark(hasher_, 'L');
            hasher_.update_u64(end->second);
            return end->second;
        }
        std::unordered_map<std::size_t, std::size_t>& places = start_ == 0 ? function_.places : places_;
        const std::size_t number = places.emplace(block, places.size()).first->second;
        mark(hasher_, 'l');
        hasher_.update_u64(number);
        return number;
    }

    void global(const Token& token, const Statement& statement) {
        const std::string symbol = meanings_.code_.symbol(token.text);
        const CodeDefinition* definition = meanings_.code_.find(symbol);
        if (definition == nullptr || !definition->internal) {
            mark(hasher_, '@');
            hasher_.update_field(symbol);
            return;
        }
        const std::optional<source::Digest> content =
            reaches_only_content(*definition, token, statement) ? meanings_.content(symbol) : std::nullopt;
        if (!content.has_value()) {
            function_.known = false;
            return;
        }
        mark(hasher_, 'I');
        hasher_.update_field(content->to_hex());
        if (definition->function) {
            part_.own.push_back(symbol);
        }
    }

    // Whether an instruction reaches of a definition of the unit alone only what
    // that says, which another unit's copy says too, and never the object: it
    // calls a function, or reads a constant.
    [[nodiscard]] bool reaches_only_content(const CodeDefinition& definition, const Token& token,
                                            const Statement& statement) const {
        const std::string_view does = operation(statement);
        if (definition.function) {
            const std::optional<Token> callee = called(statement);
            return (does == "call" || does == "invoke") && callee.has_value() &&
                   callee->text.data() == token.text.data();
        }
        return definition.constant &&
               (definition.nameless || does == "load" || copies_memory(statement) ||
                (does == "getelementptr" && function_.code.only_read(statement.tokens.front().text)));
    }

    Meanings& meanings_;
    Function& function_;
    std::size_t start_;
    Function::Part& part_;
    source::Hasher hasher_;
    std::unordered_map<std::string_view, std::size_t> values_;
    std::unordered_map<std::size_t, std::size_t> places_;
    // The block being written, and the calls written so far.
    std::size_t chain_ = 0;
    std::size_t calls_ = 0;
};

Meanings::Meanings(const UnitCode& code) : code_(code) {}

Meanings::~Meanings() = default;

void Meanings::add_call(const Statement& statement, Calls& calls) const {
    const std::string_view does = operation(statement);
    if (does != "call" && does != "invoke" && does != "callbr") {
        return;
    }
    const AttributeGroup* group = code_.group(statement.attributes);
    const std::optional<Token> callee = called(statement);
    if ((group != nullptr && group->silent) ||
        (callee.has_value() && callee->kind == TokenKind::Global && callee->text.starts_with("llvm."))) {
        return;
    }
    if (!callee.has_value() || callee->kind != TokenKind::Global) {
        calls.unnamed = true;
        return;
    }
    std::string symbol = code_.symbol(callee->text);
    const CodeDefinition* definition = code_.find(symbol);
    if (definition != nullptr && definition->function && (definition->internal || definition->library)) {
        calls.through.insert(std::move(symbol));
    } else if (definition == nullptr && UnitCode::of_library(callee->text)) {
        calls.unnamed = true;
    } else {
        calls.named.insert(std::move(symbol));
    }
}

const Meanings::Calls& Meanings::calls_of(const std::string& symbol) {
    const auto [found, added] = calls_.try_emplace(symbol);
    const CodeDefinition* definition = code_.find(symbol);
    if (added && definition != nullptr && definition->function) {
        const FunctionText text = read_function_text(definition->text);
        found->second.unnamed = !text.understood;
        for (const Block& block : text.blocks) {
            for (const Statement& statement : block.statements) {
                add_call(statement, found->second);
            }
        }
    }
    return found->second;
}

Throwers Meanings::throwers(Calls calls) {
    std::set<std::string> seen = calls.through;
    std::vector<std::string> open(calls.through.begin(), calls.through.end());
    while (!open.empty() && !calls.unnamed) {
        const Calls& next = calls_of(open.back());
        open.pop_back();
        calls.unnamed = next.unnamed;
        calls.named.insert(next.named.begin(), next.named.end());
        for (const std::string& symbol : next.through) {
            if (seen.insert(symbol).second) {
                open.push_back(symbol);
            }
        }
    }
    return calls.unnamed ? Throwers{std::string{}} : std::move(calls.named);
}

Throwers Meanings::throwers(const std::string& symbol) {
    return throwers(calls_of(symbol));
}

Meanings::Function& Meanings::function(const std::string& symbol) {
    std::unique_ptr<Function>& found = functions_[symbol];
    if (found == nullptr) {
        found = std::make_unique<Function>(code_.find(symbol)->text);
    }
    return *found;
}

bool Meanings::write(const Token& token, source::Hasher& hasher) {
    std::optional<source::Digest> content;
    switch (token.kind) {
        case TokenKind::Text:
        case TokenKind::Word:
        case TokenKind::Punctuation:
            mark(hasher, token.kind == TokenKind::Text ? '"' : ' ');
            hasher.update_field(token.text);
            return true;
        case TokenKind::Metadata:
            if (!numbered(token.text)) {
                mark(hasher, '!');
                hasher.update_field(token.text);
                return true;
            }
            content = said_content(nodes_, token.text, code_.node(token.text));
            break;
        case TokenKind::Local:
            content = said_content(types_, token.text, code_.type(token.text));
            break;
        default:
            return false;
    }
    if (content.has_value()) {
        mark(hasher, 'C');
        hasher.update_field(content->to_hex());
    }
    return content.has_value();
}

// Clang writes no type and no node that reaches itself where one counts, so one
// that does has none. Nor has a node that is distinct, which stands for itself
// and not for what it says: a group of accesses that a loop may take to be
// independent, for one.
std::optional<source::Digest> Meanings::said_content(Contents& known, std::string_view name, std::string_view text) {
    const auto [found, added] = known.try_emplace(name);
    if (!added) {
        return found->second;
    }
    Statement statement;
    read_statement(text, false, statement);
    source::Hasher hasher;
    bool understood = statement.understood && !statement.tokens.empty();
    for (const Token& token : statement.tokens) {
        understood = understood && !token.is("distinct") && write(token, hasher);
    }
    const std::optional<source::Digest> content = understood ? std::optional(hasher.finish()) : std::nullopt;
    known[name] = content;
    return content;
}

std::optional<source::Digest> Meanings::function_content(const std::string& symbol) {
    Function& function = this->function(symbol);
    if (function.parts.empty()) {
        PartWriter(*this, function, 0).write();
    }
    return function.known ? std::optional(function.parts.at(0).digest) : std::nullopt;
}

// A constant that only the unit sees has an address that only it knows, unless
// nothing depends on it: a variable that holds one is not the same elsewhere.
std::optional<source::Digest> Meanings::value_content(const std::string& symbol) {
    const Statement value = value_statement(code_.find(symbol)->text);
    source::Hasher hasher;
    bool known = value.understood;
    for (const Token& token : value.tokens) {
        if (token.kind != TokenKind::Global) {
            known = known && write(token, hasher);
            continue;
        }
        const std::string named = code_.symbol(token.text);
        const CodeDefinition* definition = code_.find(named);
        if (definition == nullptr || !definition->internal) {
            mark(hasher, '@');
            hasher.update_field(named);
            continue;
        }
        const std::optional<source::Digest> held = definition->nameless ? content(named) : std::nullopt;
        known = known && held.has_value();
        if (held.has_value()) {
            mark(hasher, 'I');
            hasher.update_field(held->to_hex());
        }
    }
    return known ? std::optional(hasher.finish()) : std::nullopt;
}

// One that reaches itself, as two functions that call each other do, is not
// compared.
std::optional<source::Digest> Meanings::content(const std::string& symbol) {
    const auto [found, added] = contents_.try_emplace(symbol);
    if (!added) {
        return found->second;
    }
    const std::optional<source::Digest> content =
        code_.find(symbol)->function ? function_content(symbol) : value_content(symbol);
    contents_[symbol] = content;
    return content;
}

// Follows an exception from each call that has a handler, through the handlers
// that throw in turn, in `first` and in each function of the unit alone that
// they run.
std::optional<std::map<Throwers, source::Digest>> Meanings::unwinding(const std::vector<std::string>& first) {
    std::map<Throwers, std::set<std::string>> found;
    std::set<std::pair<std::string, Throwers>> seen;
    std::vector<std::pair<std::string, Throwers>> open;
    const auto run = [&](const std::string& symbol, const Throwers& thrown) {
        if (seen.emplace(symbol, thrown).second) {
            open.emplace_back(symbol, thrown);
        }
    };
    for (const std::string& symbol : first) {
        run(symbol, {});
    }
    std::size_t followed = 0;
    while (!open.empty()) {
        const auto [symbol, before] = std::move(open.back());
        open.pop_back();
        Function& function = this->function(symbol);
        const auto part = [&](std::size_t block) -> const Function::Part& {
            if (!function.parts.contains(block)) {
                PartWriter(*this, function, block).write();
            }
            return function.parts.at(block);
        };
        std::set<std::pair<std::size_t, Throwers>> reached{{0, before}};
        std::vector<std::pair<std::size_t, Throwers>> blocks{{0, before}};
        while (!blocks.empty()) {
            const auto [block, thrown] = std::move(blocks.back());
            blocks.pop_back();
            const Function::Part& from = part(block);
            for (const std::string& own : from.own) {
                run(own, thrown);
            }
            for (const Function::Site& site : from.sites) {
                Calls call;
                add_call(*site.call, call);
                for (const std::string& thrower : throwers(std::move(call))) {
                    Throwers all = thrown;
                    all.insert(thrower);
                    source::Hasher hasher;
                    hasher.update_field(from.digest.to_hex());
                    hasher.update_u64(site.place);
                    hasher.update_field(part(site.handler).digest.to_hex());
                    found[all].insert(hasher.finish().to_hex());
                    if (reached.emplace(site.handler, all).second) {
                        blocks.emplace_back(site.handler, std::move(all));
                    }
                    if (++followed > kMaxThrown) {
                        return std::nullopt;
                    }
                }
            }
        }
        if (!function.known) {
            return std::nullopt;
        }
    }
    std::map<Throwers, source::Digest> handlers;
    for (const auto& [thrown, each] : found) {
        source::Hasher hasher;
        for (const std::string& handler : each) {
            hasher.update_field(handler);
        }
        handlers.emplace(thrown, hasher.finish());
    }
    return handlers;
}

std::optional<CodeMeaning> Meanings::of(const std::string& symbol) {
    const CodeDefinition* definition = code_.find(symbol);
    if (definition == nullptr || !code_.understood()) {
        return std::nullopt;
    }
    written_ = 0;
    source::Hasher hasher;
    hasher.update_field("cppl-definition-v1");
    std::vector<std::optional<source::Digest>> said{definition->function ? function_content(symbol)
                                                                         : value_content(symbol)};
    std::vector<std::string> run = code_.initializers(symbol);
    for (const std::string& initializer : run) {
        said.push_back(content(initializer));
    }
    if (definition->function) {
        run.push_back(symbol);
    }
    for (const std::optional<source::Digest>& part : said) {
        if (!part.has_value()) {
            return std::nullopt;
        }
        hasher.update_field(part->to_hex());
    }
    std::optional<std::map<Throwers, source::Digest>> handlers = unwinding(run);
    if (!handlers.has_value()) {
        return std::nullopt;
    }
    return CodeMeaning{hasher.finish(), std::move(*handlers)};
}

} // namespace cppl::driver::detail
