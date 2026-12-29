#include "cppl/lsp/compile_thread.hpp"

#include <exception>
#include <functional>
#include <memory>
#include <utility>

#if defined(__unix__) || defined(__APPLE__)
#include <pthread.h>
#include <system_error>
#else
#include <thread>
#endif

namespace cppl::lsp {

#if defined(__unix__) || defined(__APPLE__)

namespace {

// What the new thread runs: the function its `CompileThread` keeps. An
// exception that leaves the function ends the process, as it does on a
// `std::thread`.
void* run(void* handed) {
    try {
        (*static_cast<const std::function<void()>*>(handed))();
    } catch (...) {
        std::terminate();
    }
    return nullptr;
}

void refuse(int error, const char* what) {
    if (error != 0) {
        throw std::system_error(error, std::generic_category(), what);
    }
}

} // namespace

CompileThread::CompileThread(std::function<void()> body)
    : body_(std::make_unique<std::function<void()>>(std::move(body))) {
    pthread_attr_t attributes;
    refuse(pthread_attr_init(&attributes), "pthread_attr_init");
    int error = pthread_attr_setstacksize(&attributes, kCompileStack);
    if (error == 0) {
        error = pthread_create(&thread_, &attributes, run, body_.get());
    }
    static_cast<void>(pthread_attr_destroy(&attributes));
    refuse(error, "a thread that compiles cannot be started");
    running_ = true;
}

void CompileThread::join() {
    refuse(pthread_join(thread_, nullptr), "pthread_join");
    running_ = false;
}

#else

CompileThread::CompileThread(std::function<void()> body)
    : body_(std::make_unique<std::function<void()>>(std::move(body))),
      thread_(std::cref(*body_)),
      running_(true) {}

void CompileThread::join() {
    thread_.join();
    running_ = false;
}

#endif

CompileThread::CompileThread(CompileThread&& other) noexcept
    : body_(std::move(other.body_)),
      thread_(std::exchange(other.thread_, {})),
      running_(std::exchange(other.running_, false)) {}

CompileThread& CompileThread::operator=(CompileThread&& other) noexcept {
    if (this != &other) {
        if (running_) {
            std::terminate();
        }
        body_ = std::move(other.body_);
        thread_ = std::exchange(other.thread_, {});
        running_ = std::exchange(other.running_, false);
    }
    return *this;
}

CompileThread::~CompileThread() {
    if (running_) {
        std::terminate();
    }
}

} // namespace cppl::lsp
