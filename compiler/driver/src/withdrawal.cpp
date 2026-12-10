#include "withdrawal.hpp"

#include "cppl/driver/options.hpp"
#include "cppl/driver/trust_report.hpp"
#include "evidence_io.hpp"
#include "interface_io.hpp"

namespace cppl::driver::detail {

void withdraw_artifacts(const Options& options) {
    if (!options.emit_interface.empty()) {
        withdraw_interface(options.emit_interface);
    }
    if (!options.emit_trust_report.empty()) {
        withdraw_trust_report(options.emit_trust_report);
    }
    if (!options.emit_evidence.empty()) {
        withdraw_evidence(options.emit_evidence);
    }
}

} // namespace cppl::driver::detail
