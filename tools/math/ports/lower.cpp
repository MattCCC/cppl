// SPEC: SCHEMA-001 SCHEMA-002 SCHEMA-008
// Batch front end for candidate discovery. Deliberately has no verdicts,
// replay, trusted syntax or access to the proof pipeline.
#include "../../../compiler/driver/src/math_schema.hpp"

#include <fstream>
#include <iostream>
#include <string>
#include <string_view>

int main(int argc, char** argv) {
    const bool project = argc == 3 && std::string_view(argv[2]) == "general";
    if (argc != 2 && !project)
        return 2;
    std::ofstream diagnostics(argv[1]);
    if (!diagnostics)
        return 2;
    namespace math = cppl::driver::math;
    std::string line;
    while (std::getline(std::cin, line)) {
        const auto first = line.find('\t');
        if (first == std::string::npos)
            return 2;
        const auto second = line.find('\t', first + 1);
        if (second == std::string::npos || line.find('\t', second + 1) != std::string::npos)
            return 2;
        const auto key = line.substr(0, second + 1);
        try {
            const auto unit = math::parse(std::string_view(line).substr(second + 1));
            if (project && (unit.parts.size() != 1 || unit[0].form != math::Form::Schema))
                return 2;
            // Only for scalar screening. The proof driver always receives the
            // original declaration, including any quantified parameters.
            auto text = project ? math::general_law(unit[0]) + "\n" : math::elaborate(unit);
            if (text.empty() || text.find('\n') != text.size() - 1)
                return 2;
            if (text.size() > 2049) {
                diagnostics << key << "limit\tcandidate length\n";
                continue;
            }
            std::cout << key << text;
        } catch (const math::Error& e) {
            diagnostics << key << "elaboration\t" << e.what() << '\n';
        }
    }
    diagnostics.close();
    std::cout.flush();
    return std::cin.eof() && !std::cin.bad() && diagnostics && std::cout ? 0 : 2;
}
