// Runs a fuzz target over the inputs in the given directories, in name order,
// without libFuzzer. Every build links its fuzz targets against this, so each
// seed and each saved regression is replayed on every compiler, including the
// ones libFuzzer does not support.

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <filesystem>
#include <fstream>
#include <ios>
#include <iostream>
#include <limits>
#include <span>
#include <string>
#include <vector>

extern "C" int LLVMFuzzerTestOneInput(const std::uint8_t* data, std::size_t size);

namespace {

constexpr std::streamoff kLimit = CPPL_CORPUS_MAX_LEN;
static_assert(kLimit > 0 && kLimit <= std::numeric_limits<std::streamsize>::max());

int replay(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "expected a corpus directory\n";
        return 2;
    }
    const std::span<char*> arguments(argv, static_cast<std::size_t>(argc));

    std::vector<std::filesystem::path> inputs;
    for (const char* directory : arguments.subspan(1)) {
        if (!std::filesystem::is_directory(std::filesystem::symlink_status(directory))) {
            std::cerr << directory << ": expected a corpus directory\n";
            return 2;
        }
        const auto start = inputs.size();
        for (const auto& entry : std::filesystem::directory_iterator(directory)) {
            if (!std::filesystem::is_regular_file(entry.symlink_status())) {
                std::cerr << entry.path().string() << ": expected a regular corpus file\n";
                return 2;
            }
            inputs.push_back(entry.path());
        }
        if (inputs.size() == start) {
            std::cerr << directory << ": no inputs to replay\n";
            return 2;
        }
    }
    std::ranges::sort(inputs);

    for (const auto& path : inputs) {
        // Measure and read through the same stream. A short read, an extra
        // byte or an oversized seed fails the test instead of replaying a prefix.
        std::ifstream stream(path, std::ios::binary | std::ios::ate);
        const std::streamoff length = stream.tellg();
        if (length < 0 || length > kLimit) {
            std::cerr << path.string() << ": cannot read corpus file of up to " << kLimit << " bytes\n";
            return 2;
        }
        std::string text(static_cast<std::size_t>(length), '\0');
        stream.seekg(0);
        stream.read(text.data(), static_cast<std::streamsize>(length));
        if (!stream || stream.peek() != std::char_traits<char>::eof() || stream.bad()) {
            std::cerr << path.string() << ": could not read the complete corpus file\n";
            return 2;
        }
        std::vector<std::uint8_t> bytes(text.size());
        std::ranges::transform(text, bytes.begin(), [](const char c) { return static_cast<std::uint8_t>(c); });

        std::cout << path.string() << '\n' << std::flush;
        if (LLVMFuzzerTestOneInput(bytes.data(), bytes.size()) != 0) {
            std::cerr << path.string() << ": target declined a saved input\n";
            return 1;
        }
    }

    std::cout << "replayed " << inputs.size() << " inputs\n";
    return 0;
}

} // namespace

// An exception out of a target is a failure of that input, reported as one
// rather than as std::terminate.
int main(int argc, char** argv) {
    try {
        return replay(argc, argv);
    } catch (const std::exception& error) {
        std::cerr << "uncaught exception: " << error.what() << '\n';
    } catch (...) {
        std::cerr << "uncaught exception\n";
    }
    return 1;
}
