#include "cppl/source/digest.hpp"
#include "cppl/testing/fuzz.hpp"
#include "cppl/vir/archive.hpp"
#include "cppl/vir/structure.hpp"

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

namespace {

void check(std::string_view input) {
    using cppl::testing::fuzz::require;
    const auto decoded = cppl::vir::deserialize(input);
    if (!decoded)
        return;
    require(!cppl::vir::check_structure(*decoded), "an archive passes VIR structural validation");
    const auto copy = cppl::vir::serialize(*decoded);
    require(copy && copy->bytes == input, "accepted VIR archives have one spelling");
}

} // namespace

extern "C" int LLVMFuzzerTestOneInput(const std::uint8_t* data, std::size_t size) {
    if (size > cppl::vir::kMaxArchiveBytes)
        return 0;
    const auto text = cppl::testing::fuzz::text({data, size});
    std::string_view input(text);
    check(input);
    // Exercise the inner reader even when mutation has invalidated the digest.
    if (input.ends_with('\n'))
        input.remove_suffix(1);
    std::string payload = "cppl-vir-archive-1 ";
    payload.append(input);
    payload.push_back(' ');
    check(payload + cppl::source::hash_bytes(payload).to_hex() + "\n");
    return 0;
}
