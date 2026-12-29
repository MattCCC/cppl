#pragma once

// A thread that compiles.
//
// The compiler reads a body with recursion as deep as the body is long, and
// its limits on a body are those the stack of a process's first thread
// carries. A platform may give a later thread a sixteenth of that stack, so
// a thread of the language server that compiles is started with the stack
// the compiler was given (ARCH-LSP-011).

#include <cstddef>
#include <functional>
#include <memory>
#include <thread>

namespace cppl::lsp {

// The stack of a thread that compiles: what the first thread of a process has
// by default where a later thread would have less.
inline constexpr std::size_t kCompileStack = std::size_t{8} * 1024 * 1024;

// Runs one function on a thread of its own, and is joined before it is
// destroyed, as `std::thread` is.
class CompileThread {
  public:
    CompileThread() = default;
    explicit CompileThread(std::function<void()> body);
    CompileThread(const CompileThread&) = delete;
    CompileThread& operator=(const CompileThread&) = delete;
    CompileThread(CompileThread&& other) noexcept;
    CompileThread& operator=(CompileThread&& other) noexcept;
    ~CompileThread();

    [[nodiscard]] bool joinable() const {
        return running_;
    }
    void join();

  private:
    // Kept where it is while the thread runs it, wherever this object moves.
    std::unique_ptr<std::function<void()>> body_;
#if defined(__unix__) || defined(__APPLE__)
    // The POSIX thread it is: one made with a stack size, which `std::thread`
    // has no way to ask for.
    std::thread::native_handle_type thread_{};
#else
    std::thread thread_;
#endif
    bool running_ = false;
};

} // namespace cppl::lsp
