// The summaries a compile derives from the resource contracts the verified
// declarations of a unit state (SPEC.md MEM-059), where a function is declared
// verified more than once.
//
// Each verified declaration of a function has a record of the unit, and each
// carries the body of the one definition it resolves to. A forward declaration
// and its definition that state the same capabilities have one summary, tied
// to the definition's place and the one its definition alone would state,
// whichever record is read first and in whatever order each states its
// clauses. Declarations that state different capabilities, and records whose
// bodies stand at two places, have none: a summary is never one of two
// statements, picked. And a summary is derived only where the verification of
// the unit reads the same capabilities of the contract, which it reads of the
// first declaration.
//
// SPEC: MEM-059, TU-003, CONTRACT-005

#include "cppl/clang/ast.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/source/location.hpp"
#include "cppl/testing/test.hpp"
#include "cppl/vir/capability.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "resource_contracts.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace {

using namespace cppl;
using clangbridge::StatedResourceClause;
using driver::detail::DerivedResourceContracts;

const std::string kSymbol = "c:@F@set#*I#*I#";
const kernel::IntType kInt{32, kernel::Signedness::Signed};

source::SourceLocation at(std::uint32_t line) {
    return source::SourceLocation{"f.cpp", line, 6};
}

// The forward declaration stands at line 1 and the definition at line 9.
const std::uint32_t kDeclared = 1;
const std::uint32_t kDefined = 9;

// `writable(p)` of parameter 0 and `readable(q)` of parameter 1, as one
// declaration states them.
std::vector<StatedResourceClause> both() {
    return {StatedResourceClause{0, true, false, false}, StatedResourceClause{1, false, false, false}};
}

// The record of one verified declaration of `void set(int* p, int* q)` standing
// at line `declared`, whose body is the definition at line `defined`.
clangbridge::Function record(std::uint32_t declared, std::uint32_t defined, std::vector<StatedResourceClause> clauses) {
    clangbridge::Function made;
    made.usr = kSymbol;
    made.qualified_name = "set";
    made.has_body = true;
    made.location = at(declared);
    clangbridge::StatedResourceContract stated;
    stated.definition = at(defined);
    stated.parameters.push_back({true, kInt});
    stated.parameters.push_back({true, kInt});
    stated.clauses = std::move(clauses);
    made.resource_contract = std::move(stated);
    return made;
}

// The contract `record` gave `made`.
clangbridge::StatedResourceContract& contract_of(clangbridge::Function& made) {
    CPPL_CHECK(made.resource_contract.has_value());
    return *made.resource_contract;
}

vir::Capability capability(std::uint32_t parameter, vir::CapabilityKind kind) {
    vir::Capability made;
    made.kind = kind;
    made.origin = vir::CapabilityOrigin::Contract;
    made.place.root.kind = vir::PlaceRoot::Kind::Parameter;
    made.place.root.id = parameter;
    return made;
}

// What the verification reads of the function's contract, which is its first
// declaration's: `writable(p)` and `readable(q)`.
vir::Module verified() {
    vir::Function function;
    function.id = vir::FunctionId{0};
    function.symbol = vir::SymbolId{kSymbol};
    function.qualified_name = "set";
    function.contract.emplace();
    function.contract->capabilities.push_back(capability(0, vir::CapabilityKind::Writable));
    function.contract->capabilities.push_back(capability(1, vir::CapabilityKind::Readable));
    vir::Module module;
    module.functions.push_back(std::move(function));
    return module;
}

DerivedResourceContracts derived(std::vector<clangbridge::Function> records) {
    clangbridge::TranslationUnit unit;
    unit.functions = std::move(records);
    return driver::detail::derive_resource_contracts(unit, verified());
}

// Why no summary was derived of the function, or nothing where one was.
std::string refusal(const DerivedResourceContracts& contracts) {
    const auto found = contracts.find(kSymbol);
    CPPL_CHECK(found != contracts.end());
    if (found == contracts.end() || found->second.summary.has_value()) {
        return {};
    }
    return found->second.summary.error();
}

bool contains(const std::string& text, const std::string& part) {
    return text.find(part) != std::string::npos;
}

} // namespace

// SPEC: MEM-059. The definition alone: its summary, tied to where it stands.
CPPL_TEST(a_definition_states_its_summary) {
    const DerivedResourceContracts alone = derived({record(kDefined, kDefined, both())});
    CPPL_CHECK_EQ(alone.size(), std::size_t{1});
    const auto& contract = alone.at(kSymbol);
    CPPL_CHECK(contract.summary.has_value());
    CPPL_CHECK(contract.definition == at(kDefined));
    CPPL_CHECK(contract.name == "set");
    if (contract.summary.has_value()) {
        CPPL_CHECK(contract.summary->symbol == kSymbol);
        CPPL_CHECK_EQ(contract.summary->pointer_parameters, std::uint32_t{2});
    }
}

// SPEC: MEM-059, TU-003, CONTRACT-005. A forward declaration alone is verified
// and its definition repeats nothing: one record, standing at the declaration,
// and the summary is tied to the definition its body was read from.
CPPL_TEST(a_forward_declaration_states_the_summary_of_its_definition) {
    const DerivedResourceContracts alone = derived({record(kDefined, kDefined, both())});
    const DerivedResourceContracts forward = derived({record(kDeclared, kDefined, both())});
    CPPL_CHECK_EQ(forward.size(), std::size_t{1});
    const auto& contract = forward.at(kSymbol);
    CPPL_CHECK(contract.summary.has_value());
    CPPL_CHECK(contract.definition == at(kDefined));
    CPPL_CHECK(contract.summary == alone.at(kSymbol).summary);
}

// SPEC: MEM-059, TU-003. The declaration and the definition are both verified
// and state the same capabilities: one summary, the one the definition alone
// states, whichever record comes first and whatever the order of the clauses.
CPPL_TEST(a_declaration_and_its_definition_stating_one_contract_have_one_summary) {
    const DerivedResourceContracts alone = derived({record(kDefined, kDefined, both())});
    std::vector<StatedResourceClause> reordered = both();
    std::ranges::reverse(reordered);
    const std::vector<std::vector<clangbridge::Function>> units{
        {record(kDeclared, kDefined, both()), record(kDefined, kDefined, both())},
        {record(kDefined, kDefined, both()), record(kDeclared, kDefined, both())},
        {record(kDeclared, kDefined, both()), record(kDefined, kDefined, reordered)},
        {record(kDeclared, kDefined, both()), record(5, kDefined, both()), record(kDefined, kDefined, both())},
    };
    for (const std::vector<clangbridge::Function>& unit : units) {
        const DerivedResourceContracts restated = derived(unit);
        CPPL_CHECK_EQ(restated.size(), std::size_t{1});
        CPPL_CHECK(refusal(restated).empty());
        const auto& contract = restated.at(kSymbol);
        CPPL_CHECK(contract.definition == at(kDefined));
        CPPL_CHECK(contract.summary.has_value());
        CPPL_CHECK(contract.summary == alone.at(kSymbol).summary);
    }
}

// SPEC: MEM-059, TU-003. Declarations of one function that state different
// capabilities have no summary, whichever is read first: a clause the other
// omits, a clause of another kind, a clause of another parameter, a guard the
// other does not state, and a declaration that states none.
CPPL_TEST(declarations_stating_different_capabilities_have_no_summary) {
    const std::vector<std::vector<StatedResourceClause>> others{
        {StatedResourceClause{0, true, false, false}},
        {StatedResourceClause{0, true, false, false}, StatedResourceClause{1, true, false, false}},
        {StatedResourceClause{0, true, false, false}, StatedResourceClause{0, false, false, false}},
        {StatedResourceClause{0, true, false, false}, StatedResourceClause{1, false, false, true}},
        {StatedResourceClause{0, true, false, false}, StatedResourceClause{1, false, true, false}},
        {},
    };
    for (const std::vector<StatedResourceClause>& other : others) {
        const DerivedResourceContracts later =
            derived({record(kDeclared, kDefined, both()), record(kDefined, kDefined, other)});
        CPPL_CHECK_EQ(later.size(), std::size_t{1});
        CPPL_CHECK(contains(refusal(later), "state different capabilities"));
        const DerivedResourceContracts earlier =
            derived({record(kDeclared, kDefined, other), record(kDefined, kDefined, both())});
        CPPL_CHECK_EQ(earlier.size(), std::size_t{1});
        CPPL_CHECK(!earlier.at(kSymbol).summary.has_value());
    }
    // A third declaration that agrees with the first does not restore it.
    const DerivedResourceContracts restored =
        derived({record(kDeclared, kDefined, both()), record(5, kDefined, {}), record(kDefined, kDefined, both())});
    CPPL_CHECK(contains(refusal(restored), "state different capabilities"));
}

// SPEC: MEM-059. Records whose bodies stand at two places are two definitions
// with one identity, and records that read other parameters or another result
// of the definition are not declarations of one function: no summary.
CPPL_TEST(records_of_two_definitions_have_no_summary) {
    const DerivedResourceContracts apart = derived({record(kDefined, kDefined, both()), record(30, 30, both())});
    CPPL_CHECK_EQ(apart.size(), std::size_t{1});
    CPPL_CHECK(contains(refusal(apart), "two verified definitions of the unit have its identity"));

    clangbridge::Function returning = record(kDefined, kDefined, both());
    contract_of(returning).returns = true;
    contract_of(returning).result = kInt;
    CPPL_CHECK(contains(refusal(derived({record(kDeclared, kDefined, both()), returning})),
                        "two verified definitions of the unit have its identity"));

    clangbridge::Function shaped = record(kDefined, kDefined, both());
    contract_of(shaped).parameters.back().pointee.reset();
    CPPL_CHECK(contains(refusal(derived({record(kDeclared, kDefined, both()), shaped})),
                        "two verified definitions of the unit have its identity"));
}

// SPEC: MEM-059. The verification reads the contract of the first declaration.
// Declarations that agree with each other and not with it have no summary: a
// contract is never given a meaning one layer does not give it.
CPPL_TEST(declarations_the_verification_reads_otherwise_have_no_summary) {
    const std::vector<StatedResourceClause> one{StatedResourceClause{0, true, false, false}};
    const DerivedResourceContracts agreed =
        derived({record(kDeclared, kDefined, one), record(kDefined, kDefined, one)});
    CPPL_CHECK(contains(refusal(agreed), "are not the ones its verification reads"));
}

// SPEC: MEM-059. A function with no pointer parameter and no clause states no
// resource contract, however many declarations of it are verified, and a
// record with no identity names no function.
CPPL_TEST(a_function_stating_no_resource_contract_has_no_entry) {
    clangbridge::Function plain = record(kDefined, kDefined, {});
    contract_of(plain).parameters.clear();
    clangbridge::Function declared = plain;
    declared.location = at(kDeclared);
    CPPL_CHECK(derived({declared, plain}).empty());

    clangbridge::Function unnamed = record(kDefined, kDefined, both());
    unnamed.usr.clear();
    CPPL_CHECK(derived({unnamed}).empty());

    clangbridge::Function unstated = record(kDefined, kDefined, both());
    unstated.resource_contract.reset();
    CPPL_CHECK(derived({unstated}).empty());
}
