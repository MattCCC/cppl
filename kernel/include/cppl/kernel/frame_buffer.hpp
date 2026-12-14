#pragma once

#include <cstddef>
#include <limits>
#include <memory>
#include <new>
#include <span>
#include <type_traits>
#include <utility>

namespace cppl::kernel {

// Internal checker storage. Unlike std::vector, growth is exactly the
// requested capacity, and every lifetime transition is visible here.
// T's relocation and destruction cannot throw; new entries may throw.
struct InvalidFrameAccess {};

template <class T> class FrameBuffer {
    static_assert(std::is_nothrow_move_constructible_v<T>);
    static_assert(std::is_nothrow_destructible_v<T>);

  public:
    FrameBuffer() noexcept = default;
    FrameBuffer(const FrameBuffer&) = delete;
    FrameBuffer& operator=(const FrameBuffer&) = delete;
    FrameBuffer(FrameBuffer&&) = delete;
    FrameBuffer& operator=(FrameBuffer&&) = delete;
    ~FrameBuffer() noexcept {
        clear();
        if (data_ != nullptr)
            allocator_.deallocate(data_, capacity_);
    }

    [[nodiscard]] std::size_t size() const noexcept {
        return size_;
    }
    [[nodiscard]] std::size_t capacity() const noexcept {
        return capacity_;
    }
    [[nodiscard]] const T* data() const noexcept {
        return data_;
    }
    [[nodiscard]] operator std::span<const T>() const noexcept {
        return {data_, size_};
    }

    [[nodiscard]] const T& operator[](std::size_t index) const {
        if (index >= size_)
            throw InvalidFrameAccess{};
        return data_[index];
    }

    [[nodiscard]] static constexpr std::size_t max_size() noexcept {
        constexpr auto bytes = std::numeric_limits<std::size_t>::max() / sizeof(T);
        constexpr auto distance = std::numeric_limits<std::ptrdiff_t>::max();
        return std::cmp_less(distance, bytes) ? static_cast<std::size_t>(distance) : bytes;
    }

    void reserve(std::size_t requested) {
        if (requested <= capacity_)
            return;
        T* fresh = allocate(requested);
        relocate(fresh, requested);
    }

    void push_back(const T& value) {
        append(value);
    }
    void push_back(T&& value) {
        append(std::move(value));
    }

    void pop_back() {
        if (size_ == 0)
            throw InvalidFrameAccess{};
        --size_;
        std::destroy_at(data_ + size_);
    }

    void clear() noexcept {
        while (size_ != 0) {
            --size_;
            std::destroy_at(data_ + size_);
        }
    }

  private:
    [[nodiscard]] T* allocate(std::size_t count) {
        if (count > max_size())
            throw std::bad_array_new_length{};
        return allocator_.allocate(count);
    }

    // The fresh buffer has no live prefix yet. It may already contain the
    // appended element at size_. Moving the old prefix is nonthrowing.
    void relocate(T* fresh, std::size_t requested) noexcept {
        for (std::size_t i = 0; i < size_; ++i)
            std::construct_at(fresh + i, std::move(data_[i]));
        for (std::size_t i = size_; i != 0; --i)
            std::destroy_at(data_ + (i - 1));
        if (data_ != nullptr)
            allocator_.deallocate(data_, capacity_);
        data_ = fresh;
        capacity_ = requested;
    }

    template <class U> void append(U&& value) {
        if (size_ < capacity_) {
            std::construct_at(data_ + size_, std::forward<U>(value));
            ++size_;
            return;
        }
        if (size_ == max_size())
            throw std::bad_array_new_length{};
        const std::size_t requested = size_ + 1;
        T* fresh = allocate(requested);
        // Construct before relocating: a failed copy cannot change the old
        // buffer, and a const-reference argument may name an old element.
        try {
            std::construct_at(fresh + size_, std::forward<U>(value));
        } catch (...) {
            allocator_.deallocate(fresh, requested);
            throw;
        }
        relocate(fresh, requested);
        ++size_;
    }

    std::allocator<T> allocator_;
    T* data_ = nullptr;
    std::size_t size_ = 0;
    std::size_t capacity_ = 0;
};

} // namespace cppl::kernel
