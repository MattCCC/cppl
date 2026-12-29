// Optional offline diagnostics only. C++L never consumes these flags.
#define _POSIX_C_SOURCE 200809L
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
// The shared text defines macros, so it stays behind the system headers.
// clang-format off
#include "evaluate.inc"
// clang-format on

_Static_assert(sizeof(unsigned) == 4 && CHAR_BIT == 8, "expected 32 bit words");
enum { words = 128, capacity = 32768 };

static void require(int ok, const char* why) {
    if (!ok) {
        fprintf(stderr, "screen: %s\n", why);
        exit(EXIT_FAILURE);
    }
}

static double seconds(void) {
    struct timespec now;
    require(clock_gettime(CLOCK_MONOTONIC, &now) == 0, "clock");
    return (double)now.tv_sec + (double)now.tv_nsec / 1e9;
}

static void validate(const unsigned* p) {
    require(p[0] && p[0] <= 112 && p[1] <= 18 && p[2] <= 12, "invalid dimensions");
    for (unsigned i = 0; i <= p[2]; ++i)
        require(p[3 + i] < p[0], "invalid root");
    for (unsigned i = 0; i < p[0]; ++i) {
        const unsigned word = p[16 + i], op = word & 255u;
        const unsigned x = (word >> 8) & 255u, y = (word >> 16) & 255u, z = word >> 24;
        require(op <= 21, "invalid operation");
        if (!op)
            continue;
        if (op <= 3) {
            require(y && y <= 14 && x + y <= p[1], "invalid variable");
        } else {
            require(x < i && (op == 15 || op >= 20 || y < i), "invalid reference");
            require(op != 19 || z < i, "invalid branch");
        }
    }
}

#ifdef GPU
#define CL_TARGET_OPENCL_VERSION 120
#include <CL/cl.h>

static void check(cl_int status, const char* operation) {
    if (status != CL_SUCCESS) {
        fprintf(stderr, "OpenCL %s failed (%d)\n", operation, status);
        exit(EXIT_FAILURE);
    }
}

static void source(const char* file, char* dest, size_t size) {
    FILE* f = fopen(file, "rb");
    require(f != NULL, file);
    const size_t n = fread(dest, 1, size, f);
    require(n && n < size && feof(f) && !ferror(f), file);
    dest[n] = 0;
    require(fclose(f) == 0, file);
}

static void run(const unsigned* programs, unsigned* out, size_t count) {
    cl_platform_id platforms[16];
    cl_uint total = 0;
    check(clGetPlatformIDs(16, platforms, &total), "platform");
    cl_device_id device = NULL;
    for (cl_uint i = 0; i < total && i < 16; ++i) {
        cl_device_id candidate;
        if (clGetDeviceIDs(platforms[i], CL_DEVICE_TYPE_GPU, 1, &candidate, NULL) == CL_SUCCESS) {
            device = candidate;
            break;
        }
    }
    require(device != NULL, "no OpenCL GPU");
    char name[256] = {0};
    check(clGetDeviceInfo(device, CL_DEVICE_NAME, sizeof name, name, NULL), "name");
    fprintf(stderr, "GPU %.255s\n", name);
    cl_int status;
    cl_context context = clCreateContext(NULL, 1, &device, NULL, NULL, &status);
    check(status, "context");
    cl_command_queue queue = clCreateCommandQueue(context, device, 0, &status);
    check(status, "queue");
    char evaluator[16384], kernel[8192];
    source("evaluate.inc", evaluator, sizeof evaluator);
    source("search.cl", kernel, sizeof kernel);
    const char* parts[] = {"#define PROGRAM __global const uint *\n", evaluator, "\n", kernel};
    cl_program program = clCreateProgramWithSource(context, 4, parts, NULL, &status);
    check(status, "source");
    status = clBuildProgram(program, 1, &device, "-cl-std=CL1.2", NULL, NULL);
    if (status != CL_SUCCESS) {
        char log[16384] = {0};
        clGetProgramBuildInfo(program, device, CL_PROGRAM_BUILD_LOG, sizeof log, log, NULL);
        fprintf(stderr, "%.16383s\n", log);
        check(status, "build");
    }
    cl_kernel search = clCreateKernel(program, "search", &status);
    check(status, "kernel");
    const size_t in_bytes = count * words * sizeof(unsigned), out_bytes = count * 2 * sizeof(unsigned);
    cl_mem input = clCreateBuffer(context, CL_MEM_READ_ONLY, in_bytes, NULL, &status);
    check(status, "input");
    cl_mem result = clCreateBuffer(context, CL_MEM_READ_WRITE, out_bytes, NULL, &status);
    check(status, "output");
    check(clSetKernelArg(search, 0, sizeof input, &input), "input argument");
    check(clSetKernelArg(search, 1, sizeof result, &result), "output argument");
    const size_t global[] = {4096, count}, local[] = {64, 1};
    const double start = seconds();
    check(clEnqueueWriteBuffer(queue, input, CL_TRUE, 0, in_bytes, programs, 0, NULL, NULL), "upload");
    check(clEnqueueWriteBuffer(queue, result, CL_TRUE, 0, out_bytes, out, 0, NULL, NULL), "initialize");
    check(clEnqueueNDRangeKernel(queue, search, 2, NULL, global, local, 0, NULL, NULL), "launch");
    check(clEnqueueReadBuffer(queue, result, CL_TRUE, 0, out_bytes, out, 0, NULL, NULL), "download");
    fprintf(stderr, "search and transfers %.4f s\n", seconds() - start);
    check(clReleaseMemObject(input), "release input");
    check(clReleaseMemObject(result), "release output");
    check(clReleaseKernel(search), "release kernel");
    check(clReleaseProgram(program), "release program");
    check(clReleaseCommandQueue(queue), "release queue");
    check(clReleaseContext(context), "release context");
}
#else
static void run(const unsigned* programs, unsigned* out, size_t count) {
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic, 8)
#endif
    for (size_t id = 0; id < count; ++id) {
        const unsigned* p = programs + id * words;
        unsigned flags = 0, first = UINT_MAX;
        for (unsigned i = 0; i < (1u << p[1]); ++i) {
            const unsigned answer = evaluate(p, i);
            flags |= answer;
            if (answer == 2u && i < first)
                first = i;
        }
        out[id * 2] = flags;
        out[id * 2 + 1] = first;
    }
}
#endif

static void batch(const unsigned* programs, size_t count) {
    unsigned* out = calloc(2 * count, sizeof(unsigned));
    require(out != NULL, "output allocation");
    unsigned long long trials = 0;
    for (size_t i = 0; i < count; ++i) {
        const unsigned* p = programs + i * words;
        validate(p);
        trials += 1u << p[1];
        out[2 * i + 1] = UINT_MAX;
    }
    const double start = seconds();
    run(programs, out, count);
    fprintf(stderr, "%zu programs, %llu assignments, %.4f s\n", count, trials, seconds() - start);
    for (size_t i = 0; i < count; ++i)
        require(printf("%u\t%u\n", out[2 * i], out[2 * i + 1]) > 0, "output");
    require(fflush(stdout) == 0, "flush");
    free(out);
}

int main(void) {
    const unsigned endian = 1;
    require(*(const unsigned char*)&endian == 1, "expected little-endian host");
    const size_t max_bytes = capacity * words * sizeof(unsigned);
    unsigned* programs = malloc(max_bytes);
    require(programs != NULL, "program allocation");
    int any = 0;
    for (;;) {
        const size_t bytes = fread(programs, 1, max_bytes, stdin);
        require(!ferror(stdin) && bytes % (words * sizeof(unsigned)) == 0, "invalid program stream");
        if (!bytes)
            break;
        batch(programs, bytes / (words * sizeof(unsigned)));
        any = 1;
    }
    free(programs);
    require(any && feof(stdin), "empty or incomplete program stream");
}
