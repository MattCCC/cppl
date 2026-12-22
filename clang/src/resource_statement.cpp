#include "resource_statement.hpp"

#include "cppl/clang/ast.hpp"
#include "cppl/clang/resource_program.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"

#include <clang-c/Index.h>
#include <string_view>
#include <utility>
#include <vector>

// What a verified definition's contract states of resources, recorded beside
// its modeled program (SPEC.md MEM-059). Nothing here is a summary: the driver
// derives one from this statement, compares it with what the verification
// read of the same contract, and gives it to the lowering of the erased
// runtime definition the statement is tied to; the resource checker alone
// decides whether the body and each call meet it.
namespace cppl::clangbridge::detail {

void lower_stated_resources(Function& function, CXCursor definition, std::string_view prefix,
                            const std::vector<StatedCapability>* stated) {
    auto modeled = lower_resource_program(definition, function.usr, prefix);
    if (modeled) {
        function.resource_program = std::move(*modeled);
    } else {
        function.resource_refusal = std::move(modeled.error());
    }
    // Only a free function's parameters are its contract's in order; a
    // member's clauses name its implicit object's leaves first, and the
    // resource program models no member function (MEM-052).
    if (clang_getCursorKind(definition) != CXCursor_FunctionDecl) {
        return;
    }
    StatedResourceContract contract;
    contract.definition = bridge::presumed_location(clang_getCursorLocation(definition));
    const int count = clang_Cursor_getNumArguments(definition);
    for (int index = 0; index < count; ++index) {
        const CXCursor parameter = clang_Cursor_getArgument(definition, static_cast<unsigned>(index));
        const CXType type = clang_getCanonicalType(clang_getCursorType(parameter));
        StatedResourceContract::Parameter shape;
        shape.pointer = type.kind == CXType_Pointer;
        if (shape.pointer) {
            if (const auto pointee = resource_scalar(clang_getPointeeType(type))) {
                shape.pointee = *pointee;
            }
        }
        contract.parameters.push_back(shape);
    }
    const CXType returned = clang_getCanonicalType(clang_getCursorResultType(definition));
    contract.returns = returned.kind != CXType_Void;
    if (contract.returns) {
        if (const auto scalar = resource_scalar(returned)) {
            contract.result = *scalar;
        }
    }
    if (stated != nullptr) {
        for (const StatedCapability& capability : *stated) {
            contract.clauses.push_back(StatedResourceClause{capability.parameter,
                                                            capability.kind == Capability::Kind::Writable,
                                                            !capability.extent.empty(), capability.nullable});
        }
    }
    function.resource_contract = std::move(contract);
}

} // namespace cppl::clangbridge::detail
