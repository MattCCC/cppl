// SPEC: MEM-036, MEM-037
int read_value();
constexpr bool available = requires { &read_value; };
static_assert(available);

#ifdef INVALID
constexpr auto selected = requires { &read_value; } ? &read_value : nullptr;
bool invoked = requires { &read_value; } && read_value() != 0;
#endif
