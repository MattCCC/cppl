// semantic_reference SUITE SEED SAMPLES: every state of a suite with the
// outcomes the standard permits, as tab-separated lines.
#include "rows.hpp"

#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <system_error>

namespace {

template <class Number> bool read(std::string_view text, Number& number) {
    const auto [end, error] = std::from_chars(text.data(), text.data() + text.size(), number);
    return error == std::errc{} && end == text.data() + text.size();
}

} // namespace

int main(int argc, char** argv) {
    using namespace semantics::reference;
    std::uint64_t seed = 0;
    std::int64_t samples = 0;
    if (argc != 4 || !read(argv[2], seed) || !read(argv[3], samples) || samples < 1) {
        std::cerr << "usage: semantic_reference arithmetic|language|kernel SEED SAMPLES\n";
        return EXIT_FAILURE;
    }
    const std::string_view suite = argv[1];
    std::cout << "# semantic-reference 1\tsuite=" << suite << "\tseed=" << seed << "\tsamples=" << samples << '\n';
    Rows rows(std::cout);
    Random random(seed);
    if (suite == "arithmetic") {
        arithmetic(rows, random, samples);
    } else if (suite == "language") {
        expressions(rows, random, samples);
        control(rows);
        lifetime(rows);
        ownership(rows);
        containers(rows, Random(random.next()), samples);
        storage(rows, Random(random.next()), samples);
        exhaustion(rows);
        forms(rows);
    } else if (suite == "kernel") {
        kernel(rows, random, samples);
    } else {
        std::cerr << "unknown suite: " << suite << '\n';
        return EXIT_FAILURE;
    }
    std::cout.flush();
    return std::cout ? EXIT_SUCCESS : EXIT_FAILURE;
}
