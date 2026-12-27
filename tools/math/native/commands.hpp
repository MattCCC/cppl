#pragma once
#include "io.hpp"

namespace math {
void proof_ledger(const Strings& args);
void retry_history(const Strings& args);
void retry_index(const Strings& args);
void retry_report(const Strings& args);
void handoff(const Strings& args);
void check_models(const Strings& args);
void release_units(const Strings& args);
void general_scan(const Path& home, const Strings& args);
void general_results(const Strings& args);
void correspond(const Strings& args);
void typed_review(const Strings& args);
void proof_pages(const Strings& args);
void batch_keys(const Strings& args);
void curate(const Strings& args);
void shortlist(const Strings& args);
void review_tests(const Strings& args);
void word_tests(const Strings& args);
void screen_compile(const Strings& args);
void screen_report(const Strings& args);
void screen_rank(const Strings& args);
} // namespace math
