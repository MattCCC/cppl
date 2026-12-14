#pragma once

namespace cppl::replay {
// Describes the binding of one compiled unit using the existing canonical
// evidence/interface readers. No logical acceptance is decided here.
int describe_build_unit(int argc, char** argv);
} // namespace cppl::replay
