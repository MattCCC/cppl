#include "commands.hpp"
#include "io.hpp"
#include "law.hpp"

#include <exception>
#include <iostream>
#include <stdexcept>
#include <string>
namespace math {
void dispatch(const Path& home, const string& task, const Strings& args) {
    if (task == "build")
        return build(args);
    if (task == "details")
        return details(home, args);
    if (task == "take")
        return take(home, args);
    if (task == "proof-pages")
        return proof_pages(args);
    if (task == "proof-ledger")
        return proof_ledger(args);
    if (task == "typed-review")
        return typed_review(args);
    if (task == "correspond")
        return correspond(args);
    if (task == "general-results")
        return general_results(args);
    if (task == "general")
        return general_scan(home, args);
    if (task == "release-units")
        return release_units(args);
    if (task == "check-models")
        return check_models(args);
    if (task == "check")
        return test(args);
    if (task == "profile")
        return profile(args);
    if (task == "terms")
        return terms(args);
    if (task == "scan")
        return scan(home, args);
    if (task == "retry-history")
        return retry_history(args);
    if (task == "retry-index")
        return retry_index(args);
    if (task == "retry-report")
        return retry_report(args);
    if (task == "handoff")
        return handoff(args);
    if (task == "batch-keys")
        return batch_keys(args);
    if (task == "curate")
        return curate(args);
    if (task == "shortlist")
        return shortlist(args);
    if (task == "review-tests")
        return review_tests(args);
    if (task == "word-tests")
        return word_tests(args);
    if (task == "screen-compile")
        return screen_compile(args);
    if (task == "screen-report")
        return screen_report(args);
    if (task == "screen-rank")
        return screen_rank(args);
    throw std::runtime_error("unknown math subcommand " + task);
}
} // namespace math
int main(int argc, char** argv) {
    try {
        math::check(argc >= 3, "expected math root and command");
        math::dispatch(argv[1], argv[2], math::Strings(argv + 3, argv + argc));
        std::cout.flush();
        return std::cout ? 0 : 1;
    } catch (const std::exception& e) {
        std::cerr << "math import: " << e.what() << '\n';
        return 1;
    }
}
