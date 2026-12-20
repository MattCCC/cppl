#include "gpu.hpp"

#include <array>
#include <chrono>
#include <cmath>
#include <cstddef>
#include <cstring>
#include <iostream>
#include <memory>
#include <optional>
#include <ratio>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>
#include <vulkan/vulkan_core.h>

namespace gpu {
namespace {
#include "shader.inc"

void check(VkResult result, const char* operation) {
    if (result != VK_SUCCESS)
        throw std::runtime_error(std::string(operation) + " failed, VkResult=" + std::to_string(result));
}

struct Adapter {
    VkPhysicalDevice handle{};
    VkPhysicalDeviceProperties info{};
    std::optional<Index> family;
    Index bits{};
    bool int64{};

    explicit Adapter(VkPhysicalDevice physical) : handle(physical) {
        vkGetPhysicalDeviceProperties(handle, &info);
        VkPhysicalDeviceFeatures features{};
        vkGetPhysicalDeviceFeatures(handle, &features);
        int64 = features.shaderInt64 != 0;
        Index count = 0;
        vkGetPhysicalDeviceQueueFamilyProperties(handle, &count, nullptr);
        if (count > 1024)
            throw Unsupported("too many queue families");
        std::vector<VkQueueFamilyProperties> families(count);
        vkGetPhysicalDeviceQueueFamilyProperties(handle, &count, families.data());
        for (Index i = 0; i < count; ++i) {
            const auto& q = families.at(i);
            if ((q.queueFlags & VK_QUEUE_COMPUTE_BIT) && q.queueCount && q.timestampValidBits >= 36 &&
                q.timestampValidBits <= 64) {
                family = i;
                bits = q.timestampValidBits;
                break;
            }
        }
    }
    bool supports(Index batch) const {
        const auto& l = info.limits;
        return family && int64 && l.maxComputeWorkGroupInvocations >= group && l.maxComputeWorkGroupSize[0] >= group &&
               l.maxComputeWorkGroupCount[0] >= (batch + group - 1) / group &&
               l.maxStorageBufferRange >= batch * sizeof(Record) && std::isfinite(l.timestampPeriod) &&
               l.timestampPeriod > 0;
    }
    void report(std::size_t i) const {
        const auto name = std::span{info.deviceName};
        const std::string_view text{name.data(), name.size()};
        std::cout << "Vulkan device=" << i << " name=" << text.substr(0, text.find('\0')) << " type=" << info.deviceType
                  << " vendor=" << info.vendorID << " int64=" << int64 << " compute_timestamp_bits=" << bits
                  << " max_buffer=" << info.limits.maxStorageBufferRange
                  << " software=" << (info.deviceType == VK_PHYSICAL_DEVICE_TYPE_CPU) << '\n';
    }
};

struct Batch {
    VkBuffer buffer{};
    VkDeviceMemory memory{};
    void* mapping{};
    std::span<Record> rows;
    VkDescriptorSet set{};
    VkCommandBuffer cmd{};
    VkFence fence{};
    VkQueryPool queries{};
    Index count{};
};

class Vulkan final : public Device {
    VkInstance instance{};
    VkDevice device{};
    VkQueue queue{};
    VkDescriptorSetLayout layout{};
    VkPipelineLayout pipeline_layout{};
    VkShaderModule shader{};
    VkPipeline pipeline{};
    VkCommandPool commands{};
    VkDescriptorPool descriptors{};
    std::array<Batch, slots> batches{};
    double period{};
    Word mask{};
    Word bytes{};
    Index capacity{};

    void allocate(Batch& b, const Adapter& gpu, Word budget) {
        VkBufferCreateInfo buffer{.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO};
        buffer.size = capacity * sizeof(Record);
        buffer.usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;
        check(vkCreateBuffer(device, &buffer, nullptr, &b.buffer), "create buffer");
        VkMemoryRequirements req{};
        vkGetBufferMemoryRequirements(device, b.buffer, &req);
        VkPhysicalDeviceMemoryProperties props{};
        vkGetPhysicalDeviceMemoryProperties(gpu.handle, &props);
        constexpr VkMemoryPropertyFlags required =
            VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
        std::optional<Index> type;
        for (Index i = 0; i < props.memoryTypeCount && i < VK_MAX_MEMORY_TYPES; ++i) {
            const auto flags = props.memoryTypes[i].propertyFlags;
            if ((req.memoryTypeBits & (1u << i)) && (flags & required) == required) {
                type = i;
                if (flags & VK_MEMORY_PROPERTY_HOST_CACHED_BIT)
                    break;
            }
        }
        if (!type || req.size > budget - bytes)
            throw Unsupported("no coherent buffer within memory budget");
        VkMemoryAllocateInfo alloc{.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO};
        alloc.allocationSize = req.size;
        alloc.memoryTypeIndex = *type;
        check(vkAllocateMemory(device, &alloc, nullptr, &b.memory), "allocate buffer");
        bytes += req.size;
        check(vkBindBufferMemory(device, b.buffer, b.memory, 0), "bind buffer");
        check(vkMapMemory(device, b.memory, 0, req.size, 0, &b.mapping), "map buffer");
        if (!b.mapping)
            throw std::runtime_error("null mapping");
        if (props.memoryTypes[*type].propertyFlags & VK_MEMORY_PROPERTY_HOST_CACHED_BIT)
            b.rows = records(b.mapping, buffer.size, capacity);
        VkDescriptorSetAllocateInfo sets{.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO};
        sets.descriptorPool = descriptors;
        sets.descriptorSetCount = 1;
        sets.pSetLayouts = &layout;
        check(vkAllocateDescriptorSets(device, &sets, &b.set), "allocate descriptor");
        VkDescriptorBufferInfo range{b.buffer, 0, buffer.size};
        VkWriteDescriptorSet write{.sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET};
        write.dstSet = b.set;
        write.descriptorCount = 1;
        write.descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
        write.pBufferInfo = &range;
        vkUpdateDescriptorSets(device, 1, &write, 0, nullptr);
        VkCommandBufferAllocateInfo cmd{.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO};
        cmd.commandPool = commands;
        cmd.commandBufferCount = 1;
        check(vkAllocateCommandBuffers(device, &cmd, &b.cmd), "allocate command");
        VkFenceCreateInfo fence{.sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO};
        check(vkCreateFence(device, &fence, nullptr, &b.fence), "create fence");
        VkQueryPoolCreateInfo query{.sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO};
        query.queryType = VK_QUERY_TYPE_TIMESTAMP;
        query.queryCount = 2;
        check(vkCreateQueryPool(device, &query, nullptr, &b.queries), "create timestamps");
    }

    void setup(const Adapter& gpu, Word budget) {
        period = gpu.info.limits.timestampPeriod;
        mask = ~Word{0} >> (64 - gpu.bits);
        const float priority = 1;
        VkDeviceQueueCreateInfo q{.sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO};
        if (!gpu.family)
            throw Unsupported("no timestamped compute queue");
        q.queueFamilyIndex = *gpu.family;
        q.queueCount = 1;
        q.pQueuePriorities = &priority;
        VkPhysicalDeviceFeatures features{};
        features.shaderInt64 = VK_TRUE;
        VkDeviceCreateInfo create{.sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO};
        create.queueCreateInfoCount = 1;
        create.pQueueCreateInfos = &q;
        create.pEnabledFeatures = &features;
        check(vkCreateDevice(gpu.handle, &create, nullptr, &device), "create device");
        vkGetDeviceQueue(device, q.queueFamilyIndex, 0, &queue);
        VkDescriptorSetLayoutBinding binding{0, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT,
                                             nullptr};
        VkDescriptorSetLayoutCreateInfo desc{.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO};
        desc.bindingCount = 1;
        desc.pBindings = &binding;
        check(vkCreateDescriptorSetLayout(device, &desc, nullptr, &layout), "create descriptor layout");
        VkPushConstantRange params{VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(Params)};
        VkPipelineLayoutCreateInfo pl{.sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO};
        pl.setLayoutCount = 1;
        pl.pSetLayouts = &layout;
        pl.pushConstantRangeCount = 1;
        pl.pPushConstantRanges = &params;
        check(vkCreatePipelineLayout(device, &pl, nullptr, &pipeline_layout), "create pipeline layout");
        VkShaderModuleCreateInfo module{.sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO};
        module.codeSize = sizeof(cpplShader);
        module.pCode = std::span{cpplShader}.data();
        check(vkCreateShaderModule(device, &module, nullptr, &shader), "create shader");
        VkComputePipelineCreateInfo compute{.sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
                                            .stage = {.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
                                                      .stage = VK_SHADER_STAGE_COMPUTE_BIT}};
        compute.stage.module = shader;
        compute.stage.pName = "main";
        compute.layout = pipeline_layout;
        check(vkCreateComputePipelines(device, VK_NULL_HANDLE, 1, &compute, nullptr, &pipeline), "create pipeline");
        VkCommandPoolCreateInfo pool{.sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO};
        pool.flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT;
        pool.queueFamilyIndex = q.queueFamilyIndex;
        check(vkCreateCommandPool(device, &pool, nullptr, &commands), "create command pool");
        VkDescriptorPoolSize size{VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, slots};
        VkDescriptorPoolCreateInfo dp{.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO};
        dp.maxSets = slots;
        dp.poolSizeCount = 1;
        dp.pPoolSizes = &size;
        check(vkCreateDescriptorPool(device, &dp, nullptr, &descriptors), "create descriptor pool");
        for (auto& b : batches)
            allocate(b, gpu, budget);
    }

  public:
    Vulkan() = default;
    Vulkan(const Vulkan&) = delete;
    Vulkan& operator=(const Vulkan&) = delete;
    ~Vulkan() override {
        if (device) {
            // Also drain the other slot when validation or submission throws.
            for (const auto& b : batches) {
                if (b.count) {
                    if (vkDeviceWaitIdle(device) != VK_SUCCESS)
                        std::cerr << "Vulkan drain failed\n";
                    break;
                }
            }
            for (auto& b : batches) {
                if (b.mapping)
                    vkUnmapMemory(device, b.memory);
                vkDestroyQueryPool(device, b.queries, nullptr);
                vkDestroyFence(device, b.fence, nullptr);
                vkDestroyBuffer(device, b.buffer, nullptr);
                vkFreeMemory(device, b.memory, nullptr);
            }
            vkDestroyCommandPool(device, commands, nullptr);
            vkDestroyDescriptorPool(device, descriptors, nullptr);
            vkDestroyPipeline(device, pipeline, nullptr);
            vkDestroyShaderModule(device, shader, nullptr);
            vkDestroyPipelineLayout(device, pipeline_layout, nullptr);
            vkDestroyDescriptorSetLayout(device, layout, nullptr);
            vkDestroyDevice(device, nullptr);
        }
        if (instance)
            vkDestroyInstance(instance, nullptr);
    }
    void init(std::optional<Index> selected, Index batch, Word budget) {
        capacity = batch;
        VkInstanceCreateInfo create{.sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO};
        check(vkCreateInstance(&create, nullptr, &instance), "create instance");
        Index count = 0;
        check(vkEnumeratePhysicalDevices(instance, &count, nullptr), "count devices");
        if (!count || count > 256)
            throw Unsupported("no Vulkan devices or excessive device count");
        std::vector<VkPhysicalDevice> handles(count);
        check(vkEnumeratePhysicalDevices(instance, &count, handles.data()), "list devices");
        std::optional<Adapter> best;
        Index chosen = 0;
        for (Index i = 0; i < count; ++i) {
            Adapter adapter(handles.at(i));
            const auto type = adapter.info.deviceType;
            if (!batch)
                adapter.report(i);
            if (!adapter.supports(batch))
                continue;
            if (selected ? i == *selected
                         : (type != VK_PHYSICAL_DEVICE_TYPE_CPU &&
                            (!best || type == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU))) {
                best = adapter;
                chosen = i;
            }
        }
        if (!batch)
            return;
        if (!best)
            throw Unsupported("no matching GPU with shaderInt64, timestamps and requested batch capacity");
        best->report(chosen);
        setup(*best, budget);
    }
    Word allocated() const override {
        return bytes;
    }

    std::span<Record> mapped(Index slot) override {
        auto& b = batches.at(slot);
        if (b.count)
            throw std::logic_error("buffer in use");
        return b.rows;
    }
    void submit(Index slot, Params p, std::span<const Record> data) override {
        auto& b = batches.at(slot);
        if (b.count || !p.count || p.count > capacity || p.count != data.size())
            throw std::logic_error("bad submission");
        if (b.rows.empty()) {
            const auto start = std::chrono::steady_clock::now();
            std::memcpy(b.mapping, data.data(), data.size_bytes());
            copy_ms += std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start).count();
        }
        check(vkResetFences(device, 1, &b.fence), "reset fence");
        check(vkResetCommandBuffer(b.cmd, 0), "reset command");
        VkCommandBufferBeginInfo begin{.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
        check(vkBeginCommandBuffer(b.cmd, &begin), "begin command");
        vkCmdResetQueryPool(b.cmd, b.queries, 0, 2);
        vkCmdBindPipeline(b.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pipeline);
        vkCmdBindDescriptorSets(b.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pipeline_layout, 0, 1, &b.set, 0, nullptr);
        vkCmdPushConstants(b.cmd, pipeline_layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(p), &p);
        vkCmdWriteTimestamp(b.cmd, VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT, b.queries, 0);
        vkCmdDispatch(b.cmd, (p.count + group - 1) / group, 1, 1);
        vkCmdWriteTimestamp(b.cmd, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, b.queries, 1);
        VkMemoryBarrier visible{.sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER};
        visible.srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT;
        visible.dstAccessMask = VK_ACCESS_HOST_READ_BIT;
        vkCmdPipelineBarrier(b.cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_HOST_BIT, 0, 1, &visible, 0,
                             nullptr, 0, nullptr);
        check(vkEndCommandBuffer(b.cmd), "end command");
        VkSubmitInfo send{.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO};
        send.commandBufferCount = 1;
        send.pCommandBuffers = &b.cmd;
        check(vkQueueSubmit(queue, 1, &send, b.fence), "queue submit");
        b.count = p.count;
    }
    double finish(Index slot, std::span<Record> data) override {
        auto& b = batches.at(slot);
        if (!b.count || b.count != data.size())
            throw std::logic_error("bad readback");
        check(vkWaitForFences(device, 1, &b.fence, VK_TRUE, 30000000000ULL), "wait fence");
        std::array<Word, 2> ticks{};
        check(vkGetQueryPoolResults(device, b.queries, 0, 2, sizeof(ticks), ticks.data(), sizeof(Word),
                                    VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WAIT_BIT),
              "read timestamps");
        if (b.rows.empty()) {
            const auto start = std::chrono::steady_clock::now();
            std::memcpy(data.data(), b.mapping, data.size_bytes());
            copy_ms += std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start).count();
        }
        b.count = 0;
        return static_cast<double>((ticks[1] - ticks[0]) & mask) * period / 1e6;
    }
};
} // namespace
void devices() {
    Vulkan{}.init({}, 0, 0);
}
std::unique_ptr<Device> open(std::optional<Index> index, Index batch, Word budget) {
    auto result = std::make_unique<Vulkan>();
    result->init(index, batch, budget);
    return result;
}
} // namespace gpu
