#include "unit_code.hpp"

#include "ir_text.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <expected>
#include <filesystem>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

namespace cppl::driver::detail {
namespace {

constexpr auto kReplaceable =
    std::to_array<std::string_view>({"available_externally", "linkonce", "linkonce_odr", "weak", "weak_odr", "common"});

// Attributes that say how a function is compiled and not what it does. Any
// other counts, one this reader does not know too.
//
// `mustprogress` lets LLVM take a function to end, which changes what one does
// that need not: a unit in which a loop makes a contract partial is compiled
// without it, and every function of the unit then lacks it (SPEC.md
// CORRECT-007). It is left out all the same, since such a function is compared
// by its contract, and its unit reads that where it defines the function; a
// function whose contract says that it ends does so with the attribute and
// without.
constexpr auto kHowCompiled = std::to_array<std::string_view>({"mustprogress",
                                                               "uwtable",
                                                               "ssp",
                                                               "sspstrong",
                                                               "sspreq",
                                                               "stack-protector-buffer-size",
                                                               "frame-pointer",
                                                               "target-cpu",
                                                               "target-features",
                                                               "tune-cpu",
                                                               "min-legal-vector-width",
                                                               "prefer-vector-width",
                                                               "probe-stack",
                                                               "stack-probe-size",
                                                               "branch-target-enforcement",
                                                               "sign-return-address",
                                                               "sign-return-address-key",
                                                               "branch-protection-pauth-lr",
                                                               "guarded-control-stack",
                                                               "no-inline-line-tables",
                                                               "noinline",
                                                               "alwaysinline",
                                                               "inlinehint",
                                                               "optsize",
                                                               "minsize",
                                                               "optnone",
                                                               "cold",
                                                               "hot"});

bool take(std::string_view& text, std::string_view prefix) {
    if (!text.starts_with(prefix)) {
        return false;
    }
    text.remove_prefix(prefix.size());
    return true;
}

// Leaves out the offset a thunk's name has before what it leads to: `n8_`.
void take_offset(std::string_view& text) {
    const std::size_t end = text.find('_');
    text.remove_prefix(end == std::string_view::npos ? text.size() : end + 1);
}

// Whether `name`, before a native object writes anything ahead of it, is the
// implementation's or its standard library's (Itanium C++ ABI 5.1; the
// Microsoft ABI writes the scopes of a name before `@@`).
bool names_library(std::string_view name) {
    if (name.starts_with('?')) {
        return name.contains("@std@@");
    }
    if (!take(name, "_Z")) {
        return name.starts_with("__");
    }
    // A table, type information, a guard or a thunk names what it is of.
    constexpr auto kSpecial =
        std::to_array<std::string_view>({"TV", "TT", "TI", "TS", "TC", "TH", "TW", "TA", "GV", "GR", "GTt", "GTn"});
    if (take(name, "Tc")) {
        take_offset(name);
        take_offset(name);
    } else if (take(name, "Th") || take(name, "Tv")) {
        take_offset(name);
    } else {
        static_cast<void>(
            std::ranges::any_of(kSpecial, [&name](std::string_view special) { return take(name, special); }));
    }
    // What is declared within a function is named by the function, and what is
    // in a scope by the scope.
    while (take(name, "Z")) {
    }
    if (take(name, "N")) {
        while (take(name, "r") || take(name, "V") || take(name, "K") || take(name, "R") || take(name, "O")) {
        }
    }
    constexpr auto kScopes =
        std::to_array<std::string_view>({"St", "Sa", "Sb", "Ss", "Si", "So", "Sd", "9__gnu_cxx", "10__cxxabiv1"});
    return std::ranges::any_of(kScopes, [name](std::string_view scope) { return name.starts_with(scope); });
}

// The value that a node of metadata gives `field`: `file: !15`.
std::optional<Token> value_of(std::string_view node, std::string_view field) {
    Tokens tokens(node);
    while (const std::optional<Token> token = tokens.next()) {
        if (!token->is(field)) {
            continue;
        }
        const std::optional<Token> colon = tokens.next();
        if (colon.has_value() && colon->is(":")) {
            return tokens.next();
        }
    }
    return std::nullopt;
}

// Whether a line outside every function is one with nothing of a definition.
bool says_nothing(std::string_view line) {
    constexpr auto kKnown = std::to_array<std::string_view>(
        {";", "$", "^", "declare ", "source_filename ", "target ", "module asm ", "uselistorder"});
    return line.empty() ||
           std::ranges::any_of(kKnown, [line](std::string_view known) { return line.starts_with(known); });
}

} // namespace

Statement value_statement(std::string_view text) {
    Statement whole;
    read_statement(text, false, whole);
    Statement value;
    value.understood = whole.understood;
    std::size_t depth = 0;
    bool layout = false;
    for (std::size_t index = 0; index < whole.tokens.size(); ++index) {
        const Token& token = whole.tokens[index];
        depth += token.opens() ? 1U : 0U;
        depth -= token.closes() && depth > 0 ? 1U : 0U;
        if (token.is("alias") || token.is("ifunc")) {
            return whole;
        }
        // After the first comma that no bracket holds stands how it is laid
        // out, of which only its alignment is seen by what reads it.
        layout = layout || (depth == 0 && token.is(","));
        if (layout && token.is("align") && index + 1 < whole.tokens.size()) {
            value.tokens.push_back(token);
            value.tokens.push_back(whole.tokens[index + 1]);
        } else if (!layout && !token.is("unnamed_addr") && !token.is("local_unnamed_addr")) {
            value.tokens.push_back(token);
        }
    }
    return value;
}

std::expected<UnitCode, std::string> UnitCode::read(std::string text, const std::set<std::string>& system_files) {
    UnitCode code;
    code.text_ = std::make_unique<const std::string>(std::move(text));
    if (std::expected<void, std::string> done = code.read_module(system_files); !done) {
        return std::unexpected(done.error());
    }
    return code;
}

const CodeDefinition* UnitCode::find(std::string_view symbol) const {
    const auto found = definitions_.find(symbol);
    return found == definitions_.end() ? nullptr : &found->second;
}

// A name that begins with the byte 1 is the symbol itself, as an `asm` label
// gives it; any other has written ahead of it what the target writes.
std::string UnitCode::symbol(std::string_view written) const {
    std::string name = decoded(written);
    if (name.starts_with('\1')) {
        return name.substr(1);
    }
    return prefix_ + name;
}

bool UnitCode::of_library(std::string_view written) {
    return names_library(decoded(written));
}

std::string_view UnitCode::type(std::string_view name) const {
    const auto found = types_.find(name);
    return found == types_.end() ? std::string_view{} : found->second;
}

std::string_view UnitCode::node(std::string_view number) const {
    const auto found = nodes_.find(number);
    return found == nodes_.end() ? std::string_view{} : found->second;
}

const AttributeGroup* UnitCode::group(std::string_view number) const {
    const auto found = groups_.find(number);
    return found == groups_.end() ? nullptr : &found->second;
}

const std::vector<std::string>& UnitCode::initializers(const std::string& symbol) const {
    static const std::vector<std::string> kNone;
    const auto found = initializers_.find(symbol);
    return found == initializers_.end() ? kNone : found->second;
}

std::vector<std::string> UnitCode::names(const std::string& symbol) const {
    std::vector<std::string> named;
    const CodeDefinition* definition = find(symbol);
    if (definition == nullptr) {
        return named;
    }
    std::unordered_set<std::string_view> seen;
    std::string_view rest = definition->text;
    while (!rest.empty()) {
        const std::size_t end = std::min(rest.find('\n'), rest.size());
        Tokens tokens(rest.substr(0, end));
        rest.remove_prefix(std::min(end + 1, rest.size()));
        while (const std::optional<Token> token = tokens.next()) {
            if (token->kind != TokenKind::Global || token->text.starts_with("llvm.") ||
                !seen.insert(token->text).second) {
                continue;
            }
            if (std::string name = this->symbol(token->text); name != symbol) {
                named.push_back(std::move(name));
            }
        }
    }
    const std::vector<std::string>& first = initializers(symbol);
    named.insert(named.end(), first.begin(), first.end());
    return named;
}

// `attributes #12 = { nounwind "frame-pointer"="all" allocsize(0) }`
void UnitCode::read_group(std::string_view line) {
    Tokens tokens(line);
    static_cast<void>(tokens.next());
    const std::optional<Token> number = tokens.next();
    const std::optional<Token> equals = tokens.next();
    const std::optional<Token> open = tokens.next();
    if (!number.has_value() || !equals.has_value() || !equals->is("=") || !open.has_value() || !open->is("{")) {
        understood_ = false;
        return;
    }
    AttributeGroup group;
    std::string_view before = tokens.rest();
    std::optional<Token> token = tokens.next();
    while (token.has_value() && !token->is("}")) {
        const std::string_view name = token->text;
        // What it says of the function: `(...)` or `=value` joined to it.
        tokens.skip_group();
        if (tokens.rest().starts_with('=')) {
            static_cast<void>(tokens.next());
            static_cast<void>(tokens.next());
        }
        const std::string_view whole = before.substr(0, before.size() - tokens.rest().size());
        if (name == "nounwind") {
            group.silent = true;
        } else if (!std::ranges::contains(kHowCompiled, name)) {
            group.others += whole;
        }
        before = tokens.rest();
        token = tokens.next();
    }
    groups_.insert_or_assign(number->text, std::move(group));
}

// One line of the module, `@name = linkage kind type value, how it is laid out`.
void UnitCode::read_variable(std::string_view line) {
    Tokens tokens(line);
    const std::optional<Token> name = tokens.next();
    const std::optional<Token> equals = tokens.next();
    if (!name.has_value() || !equals.has_value() || !equals->is("=")) {
        understood_ = false;
        return;
    }
    if (name->text.starts_with("llvm.")) {
        return;
    }
    CodeDefinition definition;
    definition.text = tokens.rest();
    bool linkage = true;
    std::optional<Token> token = tokens.next();
    for (; token.has_value() && !token->is("global") && !token->is("constant") && !token->is("alias") &&
           !token->is("ifunc");
         token = tokens.next()) {
        if (token->is("external") || token->is("extern_weak")) {
            return;
        }
        definition.internal = definition.internal || token->is("internal") || token->is("private");
        definition.elsewhere = definition.elsewhere || token->is("available_externally");
        definition.replaceable = definition.replaceable || std::ranges::contains(kReplaceable, token->text);
        definition.nameless = definition.nameless || token->is("unnamed_addr");
        linkage = linkage && says_linkage(token->text);
        tokens.skip_group();
        if (linkage) {
            definition.text = tokens.rest();
        }
    }
    if (!token.has_value()) {
        understood_ = false;
        return;
    }
    definition.constant = token->is("constant");
    definition.nameless = definition.nameless && definition.constant;
    definition.library = names_library(decoded(name->text));
    definitions_.insert_or_assign(symbol(name->text), definition);
}

// Whether `text`, which follows the word `define`, names a function.
// `described` gives the number of the metadata that describes it, by its symbol.
bool UnitCode::read_function(std::string_view text, std::map<std::string, std::string_view>& described) {
    CodeDefinition definition;
    definition.function = true;
    definition.text = text;
    Tokens tokens(text.substr(0, text.find('\n')));
    std::optional<Token> token = tokens.next();
    for (; token.has_value() && token->kind != TokenKind::Global; token = tokens.next()) {
        definition.internal = definition.internal || token->is("internal") || token->is("private");
        definition.elsewhere = definition.elsewhere || token->is("available_externally");
        definition.replaceable = definition.replaceable || std::ranges::contains(kReplaceable, token->text);
    }
    if (!token.has_value()) {
        return false;
    }
    definition.library = names_library(decoded(token->text));
    const std::string symbol = this->symbol(token->text);
    while (token.has_value() && !(token->kind == TokenKind::Metadata && token->text == "dbg")) {
        token = tokens.next();
    }
    if (token.has_value()) {
        if (const std::optional<Token> node = tokens.next()) {
            described.insert_or_assign(symbol, node->text);
        }
    }
    definitions_.insert_or_assign(symbol, definition);
    return true;
}

// The file of the function that `node` describes.
std::string UnitCode::file_of(std::string_view node) const {
    const std::optional<Token> file = value_of(this->node(node), "file");
    if (!file.has_value() || file->kind != TokenKind::Metadata) {
        return {};
    }
    const std::string_view described = this->node(file->text);
    const std::optional<Token> name = value_of(described, "filename");
    if (!name.has_value() || name->kind != TokenKind::Text || name->text.empty()) {
        return {};
    }
    const std::optional<Token> directory = value_of(described, "directory");
    std::filesystem::path path = decoded(name->text);
    if (path.is_relative() && directory.has_value() && directory->kind == TokenKind::Text) {
        path = std::filesystem::path(decoded(directory->text)) / path;
    }
    return path.lexically_normal().string();
}

std::expected<void, std::string> UnitCode::read_module(const std::set<std::string>& system_files) {
    const std::string_view text = *text_;
    std::map<std::string, std::string_view> described;
    bool layout = false;
    for (std::size_t begin = 0; begin < text.size();) {
        const std::size_t end = std::min(text.find('\n', begin), text.size());
        const std::string_view line = text.substr(begin, end - begin);
        begin = end + 1;
        if (line.starts_with('%') || line.starts_with('!')) {
            Tokens tokens(line);
            const std::optional<Token> name = tokens.next();
            const std::optional<Token> equals = tokens.next();
            // A type with a number for its name could not be told from a value.
            if (!name.has_value() || !equals.has_value() || !equals->is("=") ||
                (name->kind == TokenKind::Local && numbered(name->text))) {
                understood_ = false;
                continue;
            }
            (name->kind == TokenKind::Local ? types_ : nodes_).insert_or_assign(name->text, tokens.rest());
        } else if (line.starts_with('@')) {
            // Which names it has written ahead of them stands before each.
            if (!layout) {
                return std::unexpected("it names no data layout before its first definition");
            }
            read_variable(line);
        } else if (line.starts_with("attributes #")) {
            read_group(line);
        } else if (line.starts_with("define ")) {
            const std::size_t last = text.find("\n}", end);
            constexpr std::size_t kDefine = std::string_view("define ").size();
            const std::size_t start = end - line.size() + kDefine;
            if (!layout || last == std::string_view::npos ||
                !read_function(text.substr(start, last - start), described)) {
                return std::unexpected("one of its functions cannot be read");
            }
            begin = std::min(text.find('\n', last + 1), text.size()) + 1;
        } else if (line.starts_with("target datalayout")) {
            // `m:o` and `m:x` have `_` written before each name.
            layout = true;
            prefix_ = line.contains("m:o") || line.contains("m:x") ? "_" : "";
        } else if (!says_nothing(line)) {
            understood_ = false;
        }
    }
    if (!layout) {
        return std::unexpected("it names no data layout");
    }
    // A user's own specialization of a template of the library has a name of the
    // library's, and stands in a file that is not.
    std::map<std::string_view, std::string> files;
    for (const auto& [symbol, node] : described) {
        const auto [file, added] = files.try_emplace(node);
        if (added) {
            file->second = file_of(node);
        }
        CodeDefinition& definition = definitions_.find(symbol)->second;
        definition.library = definition.library && (file->second.empty() || system_files.contains(file->second));
    }
    for (const auto& [symbol, definition] : definitions_) {
        if (definition.function && definition.internal && symbol.contains("__cxx_global_var_init")) {
            for (const std::string& name : names(symbol)) {
                const CodeDefinition* variable = find(name);
                if (variable != nullptr && !variable->function && !variable->internal) {
                    initializers_[name].push_back(symbol);
                }
            }
        }
    }
    return {};
}

} // namespace cppl::driver::detail
