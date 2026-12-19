#include "cppl/json/json.hpp"
#include "cppl/testing/fuzz.hpp"
#include "cppl/vir/structure.hpp"
#include "wire.hpp"

#include <cstddef>
#include <cstdint>

extern "C" int LLVMFuzzerTestOneInput(const std::uint8_t* data, std::size_t size) {
    using cppl::interchange::decode;
    using cppl::testing::fuzz::require;
    const auto parsed = decode(cppl::testing::fuzz::text({data, size}));
    if (parsed) {
        const auto text = parsed->document.dump();
        const auto again = decode(text);
        require(again && text == again->document.dump(), "accepted canonical VIR is stable");
        require(!cppl::vir::check_structure(parsed->module), "wire decoder constructs valid VIR");
    }
    return 0;
}
