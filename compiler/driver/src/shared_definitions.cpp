#include "shared_definitions.hpp"

#include "arguments.hpp"
#include "code_meaning.hpp"
#include "cppl/driver/options.hpp"
#include "target.hpp"
#include "unit_code.hpp"

#include <cstddef>
#include <filesystem>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver::detail {

// Compare external definitions, including callees and initializers,
// because a name in a body stands for the definition the link selects.
// A proof about one copy cannot cover a call resolved to another.
std::optional<std::string> shared_definition_problem(const Options& options, const std::vector<std::string>& programs,
                                                     const std::filesystem::path& scratch, std::string_view target) {
    if (options.inputs.size() < 2) {
        return std::nullopt;
    }
    struct DefinitionSite {
        std::string path;
        std::optional<CodeMeaning> meaning;
    };
    std::map<std::string, DefinitionSite> definitions;
    const auto arguments = runtime_arguments(base_arguments(options), target);
    for (std::size_t index = 0; index < options.inputs.size(); ++index) {
        const Input& input = options.inputs[index];
        const auto refuse = [&](std::string reason) {
            return "'" + input.path + "' is refused: " + reason;
        };
        if (index >= programs.size() || programs[index].empty()) {
            return refuse("its runtime program is unavailable for comparison");
        }
        // Ask for definitions before optimization can inline or discard
        // them. Clang emits available_externally bodies at -O1.
        auto command = arguments;
        command.insert(command.end(),
                       {"-O1", "-Xclang", "-disable-llvm-passes", "-Xclang", "-mno-constructor-aliases", "-w", "-S",
                        "-emit-llvm", "-x", preprocessed_type(input.language), programs[index], "-o", "-"});
        auto text = ask_driver(options.clang, command, scratch / ("definitions-" + std::to_string(index) + ".ll"));
        if (!text) {
            return refuse("Clang's definitions for the link cannot be read whole");
        }
        auto code = UnitCode::read(std::move(*text), {});
        if (!code || !code->understood()) {
            return refuse("the definitions for the link cannot be compared" +
                          (code ? std::string{} : ": " + code.error()));
        }
        Meanings meanings(*code);
        for (const auto& [symbol, definition] : code->definitions()) {
            if (definition.internal) {
                continue;
            }
            auto meaning = meanings.of(symbol);
            const auto prior = definitions.find(symbol);
            if (prior == definitions.end()) {
                definitions.emplace(symbol, DefinitionSite{input.path, std::move(meaning)});
            } else if (!meaning || meaning != prior->second.meaning) {
                return refuse("cannot establish a common implementation of '" + symbol + "' with '" +
                              prior->second.path + "'");
            }
        }
    }
    return std::nullopt;
}

} // namespace cppl::driver::detail
