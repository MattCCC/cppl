// SPEC: SRCCOMPAT-001, ERASE-001
// Claims inside strings, comments and dead branches of the preprocessor are
// text, and erasing the real ones leaves that text as it was.
#include <cstring>
#include <string_view>

/* verified unsigned commented_out() ensures (result == 1u) { return 2u; } */

const char* const quoted = "verified unsigned f() ensures (result == 1u) { return 2u; }";

constexpr std::string_view raw = R"cppl(
law nothing() proves (1u == 2u);
ensures (false)
)cppl";

#if 0
law also_nothing()
    proves (1u == 2u);
#endif

constexpr char quote = '"';
constexpr char apostrophe = '\'';
constexpr int separated = 1'000'000;

verified unsigned true_after_all_that(unsigned x) // ensures (result == 5u)
    ensures (result == x) /* ensures (result == 6u) */
{
    return x; // return 7u;
}

int main() {
    if (std::strlen(quoted) != 59u || raw.size() != 50u) {
        return 1;
    }
    if (raw.find("proves (1u == 2u);") == std::string_view::npos ||
        raw.find("ensures (false)") == std::string_view::npos) {
        return 2;
    }
    if (quote != 34 || apostrophe != 39 || separated != 1000000) {
        return 3;
    }
    return true_after_all_that(4u) == 4u ? 0 : 4;
}
