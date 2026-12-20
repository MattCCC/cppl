// SPEC: FFI-001, FFI-003, FFI-008, FFI-011
#include <node_api.h>
#include <cstddef>
#include <cstdint>

verified std::uint32_t remaining(std::uint32_t used) noexcept
    expects (used <= 100u)
    ensures (result == 100u - used && result <= 100u)
{
    return 100u - used;
}

namespace {

napi_value reject(napi_env env) noexcept {
    bool pending = false;
    if (napi_is_exception_pending(env, &pending) != napi_ok ||
        (!pending && napi_throw_type_error(env, nullptr, "expected one integer from 0 to 100") != napi_ok))
        napi_fatal_error("score", NAPI_AUTO_LENGTH, "failed to signal callback error", NAPI_AUTO_LENGTH);
    return nullptr;
}

// Let the runtime own every handle. No JS coercion and no integer
// conversion until NaN, infinities and out-of-range values are excluded.
napi_value score(napi_env env, napi_callback_info info) noexcept {
    std::size_t count = 2;
    napi_value args[2]{};
    double number = 0;
    if (napi_get_cb_info(env, info, &count, args, nullptr, nullptr) != napi_ok || count != 1 ||
        napi_get_value_double(env, args[0], &number) != napi_ok || !(number >= 0 && number <= 100))
        return reject(env);
    const auto used = static_cast<std::uint32_t>(number);
    if (used != number)
        return reject(env);
    napi_value value = nullptr;
    if (napi_create_uint32(env, remaining(used), &value) != napi_ok)
        return reject(env);
    return value;
}

} // namespace

NAPI_MODULE_INIT() {
    napi_value fn = nullptr;
    if (napi_create_function(env, "score", NAPI_AUTO_LENGTH, score, nullptr, &fn) != napi_ok)
        return reject(env);
    return fn;
}
