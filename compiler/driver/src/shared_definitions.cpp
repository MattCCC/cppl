#include "shared_definitions.hpp"

#include "arguments.hpp"
#include "code_meaning.hpp"
#include "cppl/artifact/interface.hpp"
#include "cppl/clang/library_symbols.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/source/digest.hpp"
#include "target.hpp"
#include "unit_code.hpp"

#include <algorithm>
#include <cstddef>
#include <expected>
#include <filesystem>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver::detail {

namespace {

// Include each handler with the exact set of callees on which it depends.
// The sizes delimit nested sets, including the empty set and unnamed calls.
source::Digest identity(const CodeMeaning& meaning) {
    source::Hasher hash;
    hash.update_field("cppl-definition-v1");
    hash.update_field(meaning.digest.to_hex());
    hash.update_u64(meaning.unwinding.size());
    for (const auto& [callees, handler] : meaning.unwinding) {
        hash.update_u64(callees.size());
        for (const auto& callee : callees) {
            hash.update_field(callee);
        }
        hash.update_field(handler.to_hex());
    }
    return hash.finish();
}

} // namespace

std::expected<artifact::Definitions, std::string> unit_definitions(const Options& options, std::size_t index,
                                                                   const std::vector<std::string>& programs,
                                                                   const std::filesystem::path& scratch,
                                                                   std::string_view target) {
    const Input& input = options.inputs.at(index);
    const auto refuse = [&](const std::string& reason) {
        return std::unexpected("'" + input.path + "' is refused: " + reason);
    };
    if (index >= programs.size() || programs[index].empty()) {
        return refuse("its runtime program is unavailable for comparison");
    }
    // Ask for definitions before optimization can inline or discard
    // them. Clang emits available_externally bodies at -O1.
    auto command = runtime_arguments(base_arguments(options), target);
    command.insert(command.end(),
                   {"-O1", "-Xclang", "-disable-llvm-passes", "-Xclang", "-mno-constructor-aliases", "-w", "-S",
                    "-emit-llvm", "-x", preprocessed_type(input.language), programs[index], "-o", "-"});
    auto text = ask_driver(options.clang, command, scratch / ("definitions-" + std::to_string(index) + ".ll"));
    if (!text) {
        return refuse("Clang's definitions for the link cannot be read whole");
    }
    auto code = UnitCode::read(std::move(*text), {});
    if (!code || !code->understood()) {
        return refuse("the definitions for the link cannot be compared" + (code ? std::string{} : ": " + code.error()));
    }
    Meanings meanings(*code);
    artifact::Definitions definitions;
    for (const auto& [symbol, definition] : code->definitions()) {
        // Include internal helpers and initializers. A setter need not
        // appear in the body of an externally visible function.
        if (clangbridge::new_handler_setter(symbol) ||
            std::ranges::any_of(code->names(symbol), clangbridge::new_handler_setter)) {
            return refuse("it names std::set_new_handler, whose callback can change storage during "
                          "allocation (SPEC.md STDMODEL-013)");
        }
        if (!definition.internal) {
            if (clangbridge::library_operator_symbol(symbol)) {
                return refuse("it defines '" + artifact::displayed(symbol) +
                              "', which generated code can call without a source call (SPEC.md DECLCOVER-031)");
            }
            auto meaning = meanings.of(symbol);
            definitions.emplace(symbol, meaning ? std::optional{identity(*meaning)} : std::nullopt);
        }
    }
    return definitions;
}

std::optional<std::string> DefinitionIndex::include(const std::string& path, const artifact::Definitions& unit) {
    for (const auto& [symbol, meaning] : unit) {
        const auto [prior, added] = sites_.try_emplace(symbol, path, meaning);
        if (!added && (!meaning || meaning != prior->second.meaning)) {
            return "'" + path + "' is refused: cannot establish a common implementation of '" +
                   artifact::displayed(symbol) + "' with '" + prior->second.path + "'";
        }
    }
    return std::nullopt;
}

std::optional<std::string> shared_definition_problem(const Options& options, const std::vector<std::string>& programs,
                                                     const std::filesystem::path& scratch, std::string_view target) {
    if (options.inputs.size() < 2) {
        return std::nullopt;
    }
    DefinitionIndex definitions;
    for (std::size_t index = 0; index < options.inputs.size(); ++index) {
        auto unit = unit_definitions(options, index, programs, scratch, target);
        if (!unit) {
            return unit.error();
        }
        if (auto problem = definitions.include(options.inputs[index].path, *unit)) {
            return problem;
        }
    }
    return std::nullopt;
}

} // namespace cppl::driver::detail
