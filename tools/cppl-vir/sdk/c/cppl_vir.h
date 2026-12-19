#ifndef CPPL_VIR_H
#define CPPL_VIR_H

#include <stddef.h>

#define CPPL_VIR_ABI_VERSION 1
#if defined(_WIN32) && defined(CPPL_VIR_BUILD_DLL)
#define CPPL_VIR_API __declspec(dllexport)
#elif defined(__GNUC__)
#define CPPL_VIR_API __attribute__((visibility("default")))
#else
#define CPPL_VIR_API
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* Sessions are independent. Serialize operations on a single session.
   Request bytes are borrowed for one call. The NUL-terminated reply
   belongs to the session until its next call or destruction. A null
   pointer indicates transport failure. Inspect JSON-RPC errors and
   the verification result separately. No operation accepts file paths. */
#ifdef __cplusplus
struct cppl_vir_session;
#else
typedef struct cppl_vir_session cppl_vir_session;
#endif
CPPL_VIR_API unsigned cppl_vir_abi_version(void);
CPPL_VIR_API cppl_vir_session* cppl_vir_create(void);
CPPL_VIR_API void cppl_vir_destroy(cppl_vir_session* session);
CPPL_VIR_API const char* cppl_vir_request(cppl_vir_session* session, const char* data, size_t size);

#ifdef __cplusplus
}
#endif
#endif
