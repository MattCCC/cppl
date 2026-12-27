#include "resource_statement.hpp"

#include "cppl/clang/ast.hpp"
#include "cppl/clang/resource_program.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"
#include "resource_member_summaries.hpp"

#include <clang-c/Index.h>
#include <string>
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
    // Every record carries where the definition its body was read from names
    // the function: a forward declaration's record stands elsewhere, and the
    // runtime definition is tied to the definition's place (SPEC.md Annex D.1,
    // MEM-059, MEM-060). The clauses are recorded of a free function only.
    function.resource_contract.emplace();
    StatedResourceContract& contract = *function.resource_contract;
    contract.definition = bridge::presumed_location(clang_getCursorLocation(definition));
    // A verified constructor, destructor or non-static member function has no
    // program of the verified slice: no contract form states a capability of
    // its implicit object, so its program could rest only on the summary the
    // compile derives of the erased runtime definition (MEM-065, MEM-067).
    if (resource_implicit_summary(definition) != ImplicitSummary::None) {
        function.resource_refusal =
            resource_refusal(definition, "MEM-052",
                             "a " + resource_kind_name(definition) +
                                 " is not modeled by the verified slice's resource program: only a function that is "
                                 "not a member or a static member function; the compile lowers the erased runtime "
                                 "definition of a member function under MEM-065");
        return;
    }
    // Nor has a function with an lvalue reference parameter: no contract form
    // states a capability of a reference, so its summary is the one the
    // compile derives of the erased runtime definition (MEM-069).
    if (!resource_implicit_references(definition).empty()) {
        function.resource_refusal =
            resource_refusal(definition, "MEM-069",
                             "a function with a reference parameter is not modeled by the verified slice's resource "
                             "program; the compile lowers its erased runtime definition under MEM-069");
        return;
    }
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
            if (capability.kind == Capability::Kind::ValidRange) {
                function.resource_program.reset();
                function.resource_refusal = resource_refusal(definition, "VERIFIED-049",
                                                             "the pointer resource model cannot express a view range");
                return;
            }
            contract.clauses.push_back(StatedResourceClause{capability.parameter,
                                                            capability.kind == Capability::Kind::Writable,
                                                            !capability.extent.empty(), capability.nullable});
        }
    }
}

} // namespace cppl::clangbridge::detail
