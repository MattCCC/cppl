/* One JSON-RPC request on stdin. The caller must interpret the response. */
#include "cppl_vir.h"

#include <stdio.h>
#include <stdlib.h>

int main(void) {
    if (cppl_vir_abi_version() != CPPL_VIR_ABI_VERSION)
        return EXIT_FAILURE;
    static char input[16u * 1024u * 1024u];
    const size_t size = fread(input, 1, sizeof input, stdin);
    if (size == 0 || fgetc(stdin) != EOF || ferror(stdin))
        return EXIT_FAILURE;
    cppl_vir_session* session = cppl_vir_create();
    if (session == NULL)
        return EXIT_FAILURE;
    const char* reply = cppl_vir_request(session, input, size);
    const int ok = reply != NULL && puts(reply) >= 0 && fflush(stdout) == 0;
    cppl_vir_destroy(session);
    return ok ? EXIT_SUCCESS : EXIT_FAILURE;
}
