#include "gpu.hpp"

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include <array>
#include <cmath>
#include <iostream>
#include <memory>
#include <optional>
#include <span>
#include <stdexcept>
#include <string>

namespace gpu {
namespace {
constexpr char source[] =
#include "shader.inc"
;

void report(id<MTLDevice> device, NSUInteger i) {
    std::cout << "Metal device=" << i << " name=" << device.name.UTF8String
              << " unified=" << device.hasUnifiedMemory << " max_buffer=" << device.maxBufferLength
              << " recommended_working_set=" << device.recommendedMaxWorkingSetSize
              << " int64_family=" << [device supportsFamily:MTLGPUFamilyApple7] << '\n';
}

std::runtime_error failure(const char* operation, NSError* error) {
    const char* detail = error.localizedDescription.UTF8String;
    return std::runtime_error(std::string(operation) + " failed: " + (detail ? detail : "no Metal diagnostic"));
}

struct Batch {
    id<MTLBuffer> data = nil;
    id<MTLCommandBuffer> command = nil;
    std::span<Record> rows;
    Index count{};
};

// ARC retains the buffers, pipeline and queue. Submitted commands retain their
// resources through completion, including on an exception in the other slot.
class Metal final : public Device {
    id<MTLCommandQueue> queue = nil;
    id<MTLComputePipelineState> pipeline = nil;
    std::array<Batch,slots> batches{};
    Word bytes{};
    Index capacity;

  public:
    Metal(id<MTLDevice> device, Index batch, Word budget) : capacity(batch) {
        queue = [device newCommandQueue];
        if (!queue) throw Unsupported("no Metal compute queue");
        MTLCompileOptions* options = [MTLCompileOptions new];
        if (!options) throw Unsupported("Metal compile options unavailable");
        if (@available(macOS 15.0, *)) {
            options.mathMode = MTLMathModeSafe;
        } else {
            options.fastMathEnabled = NO;
        }
        NSError* error = nil;
        auto library = [device newLibraryWithSource:[NSString stringWithUTF8String:source] options:options error:&error];
        if (!library) throw failure("compile integer Metal model",error);
        auto function = [library newFunctionWithName:@"runCases"];
        if (!function) throw Unsupported("missing Metal function");
        pipeline = [device newComputePipelineStateWithFunction:function error:&error];
        if (!pipeline) throw failure("Metal pipeline",error);
        if (pipeline.maxTotalThreadsPerThreadgroup < group) throw Unsupported("Metal threadgroup too small");
        for (auto& b : batches) {
            b.data = [device newBufferWithLength:batch*sizeof(Record) options:MTLResourceStorageModeShared];
            if (!b.data || !b.data.contents || b.data.length < batch*sizeof(Record) || b.data.allocatedSize > budget-bytes)
                throw Unsupported("Metal shared buffer unavailable within budget");
            bytes += b.data.allocatedSize;
            b.rows = records(b.data.contents,b.data.length,batch);
        }
    }
    Word allocated() const override { return bytes; }
    std::span<Record> mapped(Index slot) override {
        auto& b = batches.at(slot);
        if (b.count) throw std::logic_error("buffer in use");
        return b.rows;
    }

    void submit(Index slot, Params params, std::span<const Record> data) override {
        @autoreleasepool {
            auto& b = batches.at(slot);
            if (b.count || !params.count || params.count > capacity || params.count != data.size())
                throw std::logic_error("bad submission");
            b.command = [queue commandBuffer];
            auto encoder = [b.command computeCommandEncoder];
            if (!encoder) throw std::runtime_error("Metal command encoder unavailable");
            [encoder setComputePipelineState:pipeline];
            [encoder setBuffer:b.data offset:0 atIndex:0];
            [encoder setBytes:&params length:sizeof(params) atIndex:1];
            [encoder dispatchThreadgroups:MTLSizeMake((params.count+group-1)/group,1,1)
                      threadsPerThreadgroup:MTLSizeMake(group,1,1)];
            [encoder endEncoding];
            [b.command commit];
            b.count = params.count;
        }
    }

    double finish(Index slot, std::span<Record> data) override {
        @autoreleasepool {
            auto& b = batches.at(slot);
            if (!b.count || b.count != data.size()) throw std::logic_error("bad readback");
            [b.command waitUntilCompleted];
            if (b.command.status != MTLCommandBufferStatusCompleted) throw failure("Metal dispatch",b.command.error);
            double ms = (b.command.GPUEndTime-b.command.GPUStartTime)*1000.0;
            if (!std::isfinite(ms) || ms < 0) throw std::runtime_error("invalid Metal timestamps");
            b.count = 0;
            b.command = nil;
            return ms;
        }
    }
};
} // namespace

void devices() {
    @autoreleasepool {
        auto list = MTLCopyAllDevices();
        if (!list.count) throw Unsupported("no Metal devices");
        for (NSUInteger i = 0; i < list.count; ++i) report(list[i],i);
    }
}

std::unique_ptr<Device> open(std::optional<Index> index, Index batch, Word budget) {
    @autoreleasepool {
        auto list = MTLCopyAllDevices();
        for (NSUInteger i = 0; i < list.count; ++i) {
            if (index && *index != i) continue;
            auto device = list[i];
            if (![device supportsFamily:MTLGPUFamilyApple7] || !device.hasUnifiedMemory ||
                batch*sizeof(Record) > device.maxBufferLength) continue;
            report(device,i);
            return std::make_unique<Metal>(device,batch,budget);
        }
        throw Unsupported("no matching Apple Silicon Metal device");
    }
}
} // namespace gpu
