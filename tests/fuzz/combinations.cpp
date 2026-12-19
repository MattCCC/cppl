// Deterministic controls for the two four-byte program and proof generators.
// The first two bytes cover all erasure options and all certificate/width
// pairs. Include both endpoints of the addend and multiplier ranges.
#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <iostream>

extern "C" int LLVMFuzzerTestOneInput(const std::uint8_t* data, std::size_t size);

int main() {
    try {
        std::size_t count = 0;
        for (unsigned flags = 0; flags < 256; ++flags) {
            for (const std::uint8_t variant : std::array<std::uint8_t, 4>{0, 1, 126, 255}) {
                // Vary the endpoints independently of the shape (flags % 3)
                // and the width (variant % 4).
                const unsigned endpoints = flags / 3;
                const std::array<std::uint8_t, 4> input{static_cast<std::uint8_t>(flags), variant,
                                                        static_cast<std::uint8_t>((endpoints & 1U) ? 126 : 0),
                                                        static_cast<std::uint8_t>((endpoints & 2U) ? 255 : 0)};
                if (LLVMFuzzerTestOneInput(input.data(), input.size()) != 0)
                    return 1;
                ++count;
            }
        }
        std::cout << "checked " << count << " generated combinations\n";
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "combination failed: " << error.what() << '\n';
    } catch (...) {
        std::cerr << "combination failed with an unknown exception\n";
    }
    return 1;
}
