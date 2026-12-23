#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "resource_lowering.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <variant>
#include <vector>

// The contents of a version (SPEC.md MEM-062). Where a scalar automatic
// object is initialized or assigned a value the lowering computes, the
// version its contents get is named by a variable, which an `Assign` gives
// the value just before the `Write` or `Begin` stores it; a parameter's
// object is begun from its argument, which its variable stands for. A read of
// the object at that version then yields the variable (the checker derives
// it), so two reads of one unchanged object are equal and a value written is
// the value read. A compound assignment, an increment and a decrement store a
// value the lowering computes too (MEM-063). A scalar member of an automatic
// class object is named likewise where one of these assignments stores in it
// (resource_arrays.cpp, MEM-066), and nowhere else: not where the object is
// initialized or copied. A join's and a loop head's version of a scalar
// object are named where every route's is (resource_meets.cpp, MEM-061);
// every other version -- an array element's, a member's where routes meet, a
// call's -- stays unknown.
namespace cppl::clangbridge::detail {

void ResourceLowering::name_contents(resource::Version version, const kernel::IntType& type,
                                     const std::optional<Value>& value, CXCursor at) {
    if (value.has_value() && !(value->type == type)) {
        return;
    }
    Named named{version, type, std::nullopt};
    if (value.has_value()) {
        record_value(version, value->term); // MEM-061
        // Its variables are numbered by `settle_contents`.
        named.assign = emit(resource::Assign{resource::LogicalVar{}, value->term, resource::LogicalVar{}}, at);
    }
    named_.push_back(named);
}

// Each named version gets its variable, after every other variable of the
// function. A call given a pointer may change what it designates, and its
// summary instantiates the versions the caller holds, so every version an
// object live at such a call holds, each member's of a class object among
// them, is named by none (MEM-062): conservative, and the checker's rule for
// calls stays simple. Its `Assign` still assigns a variable, which then names
// nothing.
void ResourceLowering::settle_contents() {
    std::vector<resource::Version> passed;
    for (std::size_t node = 0; node < program_.nodes.size() && node < live_.size(); ++node) {
        const auto* call = std::get_if<resource::Call>(&program_.nodes[node].operation);
        if (call == nullptr || call->pointers.empty()) {
            continue;
        }
        for (const LiveObject& object : live_[node]) {
            passed.push_back(object.version);
            // A class object's members hold versions of their own (MEM-066).
            for (const LiveRun& run : object.runs) {
                passed.push_back(run.version);
            }
        }
    }
    for (const Named& named : named_) {
        const resource::LogicalVar value = fresh_logical(named.type);
        if (named.assign.has_value()) {
            auto& assign = std::get<resource::Assign>(program_.nodes[*named.assign].operation);
            assign.target = value;
            assign.saved = fresh_logical(named.type);
        }
        if (std::ranges::find(passed, named.version) == passed.end()) {
            program_.contents.push_back(resource::Contents{named.version, value});
        }
    }
    named_.clear();
    settle_joins(passed); // MEM-061
}

} // namespace cppl::clangbridge::detail
