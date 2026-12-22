#pragma once

#include "cppl/artifact/interface.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/erasure/erase.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/refinement_index.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/capability.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"

#include <algorithm>
#include <array>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <expected>
#include <ios>
#include <locale>
#include <map>
#include <optional>
#include <ostream>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::driver::detail::refinement_snapshot {

inline constexpr std::uint32_t kWireVersion = 5;

// Read-only capture of the actual objects traversed by the production
// pipeline. The emitted wire data is not a certificate and is never read back
// to decide a verdict. The usual evidence gate remains the sole authority.
struct AbiPair {
    std::string symbol;
    std::string analysis_linkage;
    std::string runtime_linkage;
    std::vector<std::string> analysis;
    std::vector<std::string> runtime;
};

// Preserve the inputs to the byte validator, including independently
// recomputed canonical lowerings and the original, unmerged intervals.
struct ErasurePlan {
    std::vector<source::ByteSpan> erased;
    std::vector<source::ByteSpan> directives;
    std::vector<frontend::RuntimeLowering> lowerings;
};

inline ErasurePlan erasure_plan(const frontend::TokenStream& stream, const frontend::Syntax& syntax) {
    ErasurePlan result;
    result.erased = erasure::proof_only_spans(syntax);
    for (const auto& directive : stream.directives()) {
        result.directives.push_back(directive.span);
    }
    for (const auto& item : syntax.refinement_types) {
        result.lowerings.push_back({item.range.span, frontend::canonical_lowering(stream, item)});
    }
    for (const auto& item : syntax.validations) {
        result.lowerings.push_back({item.callee, frontend::lowered_validation(stream, syntax, item)});
    }
    for (const auto& function : syntax.verified_functions) {
        if (auto result_lowering = frontend::canonical_dependent_result(stream, syntax, function)) {
            result.lowerings.push_back(std::move(*result_lowering));
        }
        for (auto& parameter : frontend::canonical_dependent_parameters(stream, syntax, function)) {
            result.lowerings.push_back(std::move(parameter));
        }
    }
    for (const auto& item : syntax.path_splits) {
        result.lowerings.push_back({item.span, frontend::erased_split(stream, item)});
    }
    std::ranges::sort(result.lowerings, [](const auto& a, const auto& b) { return a.span.offset < b.span.offset; });
    return result;
}

struct ErasureRecipe;
struct SourceConstruct;

class Writer {
  public:
    explicit Writer(std::ostream& out) : out_(out) {}

    template <class... Fields> void record(std::string_view tag, const Fields&... fields) {
        Scope scope(*this);
        if (!scope)
            return;
        if (tag.empty() || tag.size() > 96U || !std::ranges::all_of(tag, [](char c) {
                return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_';
            })) {
            out_.setstate(std::ios::failbit);
            return;
        }
        out_ << "(R " << tag;
        if constexpr (sizeof...(Fields) != 0) {
            const auto emit = [&](const auto& value) {
                if (!out_)
                    return;
                out_ << ' ';
                write(value);
            };
            (emit(fields), ...);
        }
        out_ << ')';
        check_size();
    }

    template <class Range> void sequence(const Range& xs) {
        Scope scope(*this);
        if (!scope)
            return;
        out_ << "(L";
        for (const auto& x : xs) {
            if (!out_)
                return;
            out_ << ' ';
            write(x);
        }
        out_ << ')';
        check_size();
    }

    void write(std::string_view bytes) {
        Scope scope(*this);
        if (!scope)
            return;
        // Hex keeps arbitrary source, identifiers and line directives inert.
        // No text from an observed program is interpreted as source code.
        if (bytes.size() > kMaximumFieldBytes || !room(bytes.size() * 2U + 5U)) {
            out_.setstate(std::ios::failbit);
            return;
        }
        static constexpr char digits[] = "0123456789abcdef";
        out_ << "(B x";
        for (const char c : bytes) {
            const auto byte = static_cast<unsigned char>(c);
            out_.put(digits[byte >> 4U]);
            out_.put(digits[byte & 15U]);
        }
        out_ << ')';
        check_size();
    }
    void write(const std::string& value) {
        write(std::string_view(value));
    }
    void write(bool value) {
        Scope scope(*this);
        if (!scope)
            return;
        out_ << (value ? "true" : "false");
        check_size();
    }
    template <std::unsigned_integral T>
        requires(!std::same_as<T, bool>)
    void write(T value) {
        Scope scope(*this);
        if (!scope)
            return;
        out_ << "(N " << static_cast<std::uint64_t>(value) << ')';
        check_size();
    }
    template <std::signed_integral T> void write(T value) {
        Scope scope(*this);
        if (!scope)
            return;
        out_ << "(I " << static_cast<std::int64_t>(value) << ')';
        check_size();
    }
    template <class T>
        requires std::is_enum_v<T>
    void write(T value) {
        write(static_cast<std::uint64_t>(value));
    }
    void write(kernel::Wide value) {
        signed_decimal(kernel::describe(value));
    }
    void write(const source::BoundIndex& x);
    void write(const source::RefinementIndex& value) {
        signed_decimal(value.text());
    }
    void write(const source::Digest& value) {
        write(value.to_hex());
    }
    void write(vir::FunctionId value) {
        write(value.value);
    }
    void write(vir::ProofId value) {
        write(value.value);
    }
    void write(vir::LawId value) {
        write(value.value);
    }
    void write(const vir::SymbolId& value) {
        write(value.usr);
    }

    template <class T> void write(const std::optional<T>& x) {
        Scope scope(*this);
        if (!scope)
            return;
        if (x) {
            out_ << "(S ";
            write(*x);
            out_ << ')';
        } else
            out_ << "none";
        check_size();
    }
    template <class T> void write(const std::vector<T>& xs) {
        sequence(xs);
    }
    template <class T> void write(const std::set<T>& xs) {
        sequence(xs);
    }
    template <class K, class V> void write(const std::map<K, V>& xs) {
        sequence(xs);
    }
    template <class... T> void write(const std::variant<T...>& x) {
        std::visit([&](const auto& node) { write(node); }, x);
    }
    template <class K, class V>
        requires(std::same_as<K, std::uint32_t> && (std::same_as<V, kernel::Wide> || std::same_as<V, std::int64_t>))
    void write(const std::pair<K, V>& x) {
        record("Coefficient", x.first, x.second);
    }
    void write(const std::pair<const std::string, std::string>& x) {
        record("StringPair", x.first, x.second);
    }

    void write(const source::SourceLocation& x);
    void write(const source::ByteSpan& x);
    void write(const source::SourceRange& x);
    void write(const source::Component& x);
    void write(const source::LibraryCall& x);
    void write(const clangbridge::Refinement& x);
    void write(const clangbridge::Enumerator& x);
    void write(const clangbridge::Representation& x);
    void write(const clangbridge::Type& x);
    void write(const clangbridge::ParameterRef& x);
    void write(const clangbridge::IntLiteral& x);
    void write(const clangbridge::CallEffect& x);
    void write(const clangbridge::Call& x);
    void write(const clangbridge::Binary& x);
    void write(const clangbridge::Negation& x);
    void write(const clangbridge::Minus& x);
    void write(const clangbridge::Conversion& x);
    void write(const clangbridge::Projection& x);
    void write(const clangbridge::Element& x);
    void write(const clangbridge::Aggregate& x);
    void write(const clangbridge::FormalEquality& x);
    void write(const clangbridge::Universal& x);
    void write(const clangbridge::Existential& x);
    void write(const clangbridge::Implication& x);
    void write(const clangbridge::Connective& x);
    void write(const clangbridge::Conditional& x);
    void write(const clangbridge::PlaceStep& x);
    void write(const clangbridge::PlaceRoot& x);
    void write(const clangbridge::Place& x);
    void write(const clangbridge::ElementBound& x);
    void write(const clangbridge::Capability& x);
    void write(const clangbridge::PlaceVersion& x);
    void write(const clangbridge::PlaceRef& x);
    void write(const clangbridge::Loop& x);
    void write(const clangbridge::Iterate& x);
    void write(const clangbridge::PathContradiction& x);
    void write(const clangbridge::CaseSplit& x);
    void write(const clangbridge::UnsafeRegion& x);
    void write(const clangbridge::CaseBinder& x);
    void write(const clangbridge::ReturnState& x);
    void write(const clangbridge::UnknownVersion& x);
    void write(const clangbridge::ExceptionalExit& x);
    void write(const clangbridge::ThrowingSite& x);
    void write(const clangbridge::ExceptionalEdge& x);
    void write(const clangbridge::Unsupported& x);
    void write(const clangbridge::Floating& x);
    void write(const clangbridge::InitializedRead& x);
    void write(const clangbridge::EntryValue& x);
    void write(const clangbridge::Expr& x);
    void write(const clangbridge::Parameter& x);
    void write(const clangbridge::TemplateArgument& x);
    void write(const clangbridge::Diagnostic& x);
    void write(const clangbridge::Override& x);
    void write(const clangbridge::TranslationUnit& x);
    void write(const clangbridge::CaseSplit::Arm& x);
    void write(const clangbridge::Function::Dispatch& x);
    void write(const clangbridge::Function::ExposedCall& x);
    void write(const clangbridge::Function::SplitSubject& x);
    void write(const clangbridge::Function::GhostError& x);
    void write(const clangbridge::Function::GhostCall& x);
    void write(const clangbridge::Function& x);
    void write(const vir::IntType& x);
    void write(const vir::BoolType&);
    void write(const vir::PropositionType&);
    void write(const vir::VoidType&);
    void write(const vir::FloatType& x);
    void write(const vir::ValueType& x);
    void write(const vir::Refinement& x);
    void write(const vir::Enumerator& x);
    void write(const vir::Representation& x);
    void write(const vir::Type& x);
    void write(const vir::PlaceRoot& x);
    void write(const vir::PlaceStep& x);
    void write(const vir::Place& x);
    void write(const vir::Parameter& x);
    void write(const vir::ParameterRef& x);
    void write(const vir::IntLiteral& x);
    void write(const vir::CallEffect& x);
    void write(const vir::Call& x);
    void write(const vir::Binary& x);
    void write(const vir::Negation& x);
    void write(const vir::Conditional& x);
    void write(const vir::PlaceVersion& x);
    void write(const vir::PlaceRef& x);
    void write(const vir::Loop& x);
    void write(const vir::Iterate& x);
    void write(const vir::Projection& x);
    void write(const vir::Element& x);
    void write(const vir::FormalEquality& x);
    void write(const vir::Universal& x);
    void write(const vir::Implication& x);
    void write(const vir::Connective& x);
    void write(const vir::ReturnState& x);
    void write(const vir::UnknownVersion& x);
    void write(const vir::ElementBound& x);
    void write(const vir::PathContradiction& x);
    void write(const vir::CaseSplit::Arm& x);
    void write(const vir::CaseSplit& x);
    void write(const vir::UnsafeRegion& x);
    void write(const vir::Minus& x);
    void write(const vir::Conversion& x);
    void write(const vir::Aggregate& x);
    void write(const vir::ExceptionalExit& x);
    void write(const vir::ExceptionalEdge& x);
    void write(const vir::Existential& x);
    void write(const vir::InitializedRead& x);
    void write(const vir::EntryValue& x);
    void write(const vir::Floating& x);
    void write(const vir::Expr& x);
    void write(const vir::Capability& x);
    void write(const vir::Contract& x);
    void write(const vir::Function::Dispatch& x);
    void write(const vir::Function& x);
    void write(const vir::Law& x);
    void write(const vir::MemoryAssumption& x);
    void write(const vir::ProofRef& x);
    void write(const vir::HypothesisRef& x);
    void write(const vir::TrustedLawRef& x);
    void write(const vir::LawRef& x);
    void write(const vir::Reference& x);
    void write(const vir::ReflexivityStep&);
    void write(const vir::ExactStep& x);
    void write(const vir::ApplyStep& x);
    void write(const vir::AssumeStep& x);
    void write(const vir::RewriteStep& x);
    void write(const vir::ContradictionStep& x);
    void write(const vir::CaseArm& x);
    void write(const vir::CasesStep& x);
    void write(const vir::ProductStep& x);
    void write(const vir::InductionStep& x);
    void write(const vir::LetStep& x);
    void write(const vir::ProofStep& x);
    void write(const vir::Proof& x);
    void write(const vir::RefinementDeclaration& x);
    void write(const vir::Module& x);
    void write(const kernel::IntType& x);
    void write(const kernel::ValueType& x);
    void write(const kernel::IndexedType& x);
    void write(const kernel::FloatType& x);
    void write(const kernel::Type& x);
    void write(const kernel::Var& x);
    void write(const kernel::Literal& x);
    void write(const kernel::Call& x);
    void write(const kernel::Prim& x);
    void write(const kernel::Projection& x);
    void write(const kernel::Element& x);
    void write(const kernel::FloatLiteral& x);
    void write(const kernel::FloatPrim& x);
    void write(const kernel::Term& x);
    void write(const kernel::Eq& x);
    void write(const kernel::Forall& x);
    void write(const kernel::Implies& x);
    void write(const kernel::And& x);
    void write(const kernel::Or& x);
    void write(const kernel::Falsity&);
    void write(const kernel::Exists& x);
    void write(const kernel::Proposition& x);
    void write(const kernel::FarkasSum& x);
    void write(const kernel::IntegerSplit& x);
    void write(const kernel::DisjunctionCases& x);
    void write(const kernel::ArithmeticCertificate& x);
    void write(const kernel::Reflexivity&);
    void write(const kernel::ForallIntroduction& x);
    void write(const kernel::ForallElimination& x);
    void write(const kernel::Hypothesis& x);
    void write(const kernel::ImplicationIntroduction& x);
    void write(const kernel::ImplicationElimination& x);
    void write(const kernel::EqualityElimination& x);
    void write(const kernel::ConditionalElimination& x);
    void write(const kernel::ArithmeticFact& x);
    void write(const kernel::LinearArithmetic& x);
    void write(const kernel::ConjunctionIntroduction& x);
    void write(const kernel::ConjunctionElimination& x);
    void write(const kernel::DisjunctionIntroduction& x);
    void write(const kernel::DisjunctionElimination& x);
    void write(const kernel::FalsityElimination& x);
    void write(const kernel::UnsignedInduction& x);
    void write(const kernel::ExistentialIntroduction& x);
    void write(const kernel::ExistentialElimination& x);
    void write(const kernel::FloatFact& x);
    void write(const kernel::IntFact& x);
    void write(const kernel::ProofTerm& x);
    void write(const kernel::Definition& x);
    void write(const obligations::TrustedPremise& x);
    void write(const obligations::ProofUse& x);
    void write(const obligations::Obligation& x);
    void write(const obligations::PathClaim& x);
    void write(const obligations::WrittenProof& x);
    void write(const obligations::RecordedLaw& x);
    void write(const obligations::RefinementPredicate& x);
    void write(const obligations::TrustedMemoryAssumption& x);
    void write(const obligations::GuardedDefinition& x);
    void write(const obligations::Characterization& x);
    void write(const obligations::Program::ObservedWrittenCheck& x);
    void write(const obligations::Program::ObservedAuxiliaryCheck& x);
    void write(const obligations::ValidationSite& x);
    void write(const obligations::CallPrecondition& x);
    void write(const obligations::CallVerification& x);
    void write(const obligations::PathCondition& x);
    void write(const obligations::ReturnPath& x);
    void write(const obligations::VerificationCondition& x);
    void write(const obligations::LibrarySummary& x);
    void write(const obligations::Application& x);
    void write(const obligations::Applications& x);
    void write(const artifact::Premise& x);
    void write(const artifact::Model& x);
    void write(const artifact::UnsafeBlock& x);
    void write(const artifact::RuntimeCheck& x);
    void write(const artifact::Dependency& x);
    void write(const artifact::Entry& x);
    void write(const obligations::ImportedContract& x);
    void write(const obligations::ContractVerification& x);
    void write(const obligations::Program& x);
    void write(const obligations::Verdict& x);
    void write(const obligations::ObligationResult& x);
    void write(const obligations::UnsafeDependency& x);
    void write(const obligations::RuntimeCheck& x);
    void write(const obligations::ImportedDependency& x);
    void write(const obligations::LibraryDependency& x);
    void write(const obligations::ClaimUse& x);
    void write(const obligations::ClaimClosure& x);
    void write(const obligations::TrustClosure& x);
    void write(const erasure::Report& x);
    void write(const frontend::RuntimeLowering& x);
    void write(const ErasurePlan& x);
    void write(const ErasureRecipe& x);
    void write(const SourceConstruct& x);
    void write(const AbiPair& x);

  private:
    static constexpr std::size_t kMaximumDepth = 1024;
    static constexpr std::size_t kMaximumBytes = std::size_t{128} << 20U;
    static constexpr std::size_t kMaximumFieldBytes = std::size_t{16} << 20U;
    static constexpr std::size_t kMaximumNodes = std::size_t{16} << 20U;
    bool room(std::size_t count) {
        const auto position = out_.tellp();
        return position >= std::streampos{0} && position <= static_cast<std::streamoff>(kMaximumBytes) &&
               count <= kMaximumBytes - static_cast<std::size_t>(position);
    }
    void signed_decimal(std::string_view value) {
        Scope scope(*this);
        if (!scope)
            return;
        const std::size_t start = !value.empty() && value.front() == '-' ? 1U : 0U;
        if (value.size() <= start || value.size() - start > 39U ||
            (value[start] == '0' && (value.size() != 1U || start != 0U)) ||
            !std::ranges::all_of(value.substr(start), [](char c) { return c >= '0' && c <= '9'; })) {
            out_.setstate(std::ios::failbit);
            return;
        }
        out_ << "(I " << value << ')';
        check_size();
    }
    class Scope {
      public:
        explicit Scope(Writer& writer)
            : writer_(writer),
              entered_(++writer_.depth_ <= kMaximumDepth && ++writer_.nodes_ <= kMaximumNodes) {
            if (!entered_)
                writer_.out_.setstate(std::ios::failbit);
        }
        ~Scope() {
            --writer_.depth_;
        }
        explicit operator bool() const noexcept {
            return entered_ && static_cast<bool>(writer_.out_);
        }
        Scope(const Scope&) = delete;
        Scope& operator=(const Scope&) = delete;

      private:
        Writer& writer_;
        bool entered_;
    };
    void check_size() {
        const auto position = out_.tellp();
        if (position < std::streampos{0} || position > static_cast<std::streamoff>(kMaximumBytes)) {
            out_.setstate(std::ios::failbit);
        }
    }
    std::ostream& out_;
    std::size_t depth_ = 0;
    std::size_t nodes_ = 0;
};

// The protocol's numeric semantic tags are not inferred from declaration
// order in the consumer. A reordering of an admitted producer enumeration
// must fail compilation until the versioned decoder is reviewed.
template <class E, std::size_t N> consteval bool wire_codes_match(const std::array<E, N>& codes) {
    for (std::size_t i = 0; i < N; ++i) {
        if (static_cast<std::uint64_t>(codes[i]) != i)
            return false;
    }
    return true;
}

static_assert(wire_codes_match(std::array{kernel::Signedness::Signed, kernel::Signedness::Unsigned}));
static_assert(wire_codes_match(std::array{kernel::FloatFormat::Binary32, kernel::FloatFormat::Binary64}));
static_assert(wire_codes_match(std::array{kernel::PrimOp::AddWrap, kernel::PrimOp::Equal, kernel::PrimOp::NotEqual,
                                          kernel::PrimOp::Less, kernel::PrimOp::LessEqual, kernel::PrimOp::Greater,
                                          kernel::PrimOp::GreaterEqual, kernel::PrimOp::Not, kernel::PrimOp::Select,
                                          kernel::PrimOp::SubWrap, kernel::PrimOp::MulWrap, kernel::PrimOp::AddFits,
                                          kernel::PrimOp::SubFits, kernel::PrimOp::MulFits, kernel::PrimOp::Quotient,
                                          kernel::PrimOp::Remainder, kernel::PrimOp::Convert}));
static_assert(wire_codes_match(std::array{
    kernel::FloatOp::FAdd, kernel::FloatOp::FSub, kernel::FloatOp::FMul, kernel::FloatOp::FDiv, kernel::FloatOp::FNeg,
    kernel::FloatOp::FEq, kernel::FloatOp::FLt, kernel::FloatOp::FLe, kernel::FloatOp::FUnord, kernel::FloatOp::IsNan,
    kernel::FloatOp::IsInf, kernel::FloatOp::IsFinite, kernel::FloatOp::Signbit, kernel::FloatOp::FOfInt,
    kernel::FloatOp::FTrunc, kernel::FloatOp::FConvert}));
static_assert(wire_codes_match(std::array{clangbridge::TypeKind::Int, clangbridge::TypeKind::Bool,
                                          clangbridge::TypeKind::Proposition, clangbridge::TypeKind::Value,
                                          clangbridge::TypeKind::Void, clangbridge::TypeKind::Float,
                                          clangbridge::TypeKind::Unsupported}));
static_assert(wire_codes_match(std::array{
    clangbridge::BinaryOp::Add,          clangbridge::BinaryOp::Sub,          clangbridge::BinaryOp::Mul,
    clangbridge::BinaryOp::Div,          clangbridge::BinaryOp::Rem,          clangbridge::BinaryOp::Equal,
    clangbridge::BinaryOp::NotEqual,     clangbridge::BinaryOp::Less,         clangbridge::BinaryOp::LessEqual,
    clangbridge::BinaryOp::Greater,      clangbridge::BinaryOp::GreaterEqual, clangbridge::BinaryOp::And,
    clangbridge::BinaryOp::Or,           clangbridge::BinaryOp::ShiftLeft,    clangbridge::BinaryOp::ShiftRight,
    clangbridge::BinaryOp::BitAnd,       clangbridge::BinaryOp::BitOr,        clangbridge::BinaryOp::BitXor,
    clangbridge::BinaryOp::AddWrapping,  clangbridge::BinaryOp::SubWrapping,  clangbridge::BinaryOp::MulWrapping,
    clangbridge::BinaryOp::AddOverflows, clangbridge::BinaryOp::SubOverflows, clangbridge::BinaryOp::MulOverflows,
    clangbridge::BinaryOp::Unsupported}));
static_assert(wire_codes_match(std::array{
    vir::BinaryOp::Add,          vir::BinaryOp::Sub,          vir::BinaryOp::Mul,
    vir::BinaryOp::Equal,        vir::BinaryOp::NotEqual,     vir::BinaryOp::Less,
    vir::BinaryOp::LessEqual,    vir::BinaryOp::Greater,      vir::BinaryOp::GreaterEqual,
    vir::BinaryOp::And,          vir::BinaryOp::Or,           vir::BinaryOp::Div,
    vir::BinaryOp::Rem,          vir::BinaryOp::ShiftLeft,    vir::BinaryOp::ShiftRight,
    vir::BinaryOp::BitAnd,       vir::BinaryOp::BitOr,        vir::BinaryOp::BitXor,
    vir::BinaryOp::AddWrapping,  vir::BinaryOp::SubWrapping,  vir::BinaryOp::MulWrapping,
    vir::BinaryOp::AddOverflows, vir::BinaryOp::SubOverflows, vir::BinaryOp::MulOverflows}));
static_assert(wire_codes_match(std::array{obligations::Status::Proven, obligations::Status::Trusted,
                                          obligations::Status::RuntimeChecked, obligations::Status::Unsafe,
                                          obligations::Status::Unverified, obligations::Status::Unresolved}));
static_assert(wire_codes_match(std::array{
    obligations::Origin::LawProposition, obligations::Origin::ProofProposition, obligations::Origin::FunctionContract,
    obligations::Origin::CallPrecondition, obligations::Origin::ReturnPath, obligations::Origin::LoopEntry,
    obligations::Origin::LoopPreservation, obligations::Origin::LoopDescent, obligations::Origin::CallDescent,
    obligations::Origin::RefinementIntroduction, obligations::Origin::ElementBounds, obligations::Origin::OmittedCase,
    obligations::Origin::ImpossiblePath, obligations::Origin::DefinedBehavior,
    obligations::Origin::OverridePrecondition, obligations::Origin::OverridePostcondition}));

static_assert(std::variant_size_v<decltype(clangbridge::Expr::node)> == 33);
static_assert(std::variant_size_v<decltype(vir::Expr::node)> == 31);
static_assert(std::variant_size_v<decltype(vir::Type::node)> == 6);
static_assert(std::variant_size_v<decltype(vir::ProofStep::node)> == 10);
static_assert(std::variant_size_v<decltype(kernel::Type::node)> == 4);
static_assert(std::variant_size_v<decltype(kernel::Term::node)> == 8);
static_assert(std::variant_size_v<decltype(kernel::Proposition::node)> == 7);
static_assert(std::variant_size_v<decltype(kernel::ProofTerm::node)> == 19);
static_assert(std::variant_size_v<decltype(kernel::ArithmeticCertificate::node)> == 3);

[[nodiscard]] inline bool requested() noexcept {
    // NOLINTNEXTLINE(concurrency-mt-unsafe): the compiler never modifies its environment.
    const char* value = std::getenv("CPPL_CAPTURE_REFINEMENT");
    return value != nullptr && std::string_view(value) == "1";
}

// Observation of source-to-probe selection, not an authority for proof. Resolve
// an ordinary source declaration by its physical offset in the analysis buffer.
// A clause is identified by its generated projection identity, then by the
// exact resolved Clang USR. Do not recover a missing probe from VIR or spelling
// of the user function. Unsupported or ambiguous associations are omitted;
// the strict scalar checker must then refuse that contract.
inline const clangbridge::Function* resolved_clause(const frontend::Projection& projection,
                                                    const clangbridge::TranslationUnit& unit,
                                                    std::string_view generated, const source::SourceLocation& written) {
    std::string_view name = generated;
    const source::SourceLocation* location = &written;
    bool redirected = false;
    for (const auto& probe : projection.proposition_probes) {
        if (probe.owner != generated || probe.location.file != written.file || probe.location.line != written.line)
            continue;
        if (redirected)
            return nullptr;
        redirected = true;
        name = probe.name;
        location = &probe.location;
    }
    const clangbridge::Function* found = nullptr;
    for (const auto& function : unit.functions) {
        if (function.name != name || function.location.file != location->file ||
            function.location.line != location->line || !function.template_arguments.empty())
            continue;
        if (found != nullptr)
            return nullptr;
        found = &function;
    }
    if (found == nullptr || !found->has_body || !found->returned_value || found->usr.empty())
        return nullptr;
    return found;
}

// Each row is [source USR, postcondition probe USRs..., precondition probe USRs...]
// in the source order. The independent consumer checks the probe bodies and
// their argument types against the VIR clauses. The source-to-probe mapping
// itself remains an observation of the projector, not a proof of Clang.
inline std::vector<std::vector<std::string>> contract_probe_rows(const frontend::Syntax& syntax,
                                                                 const frontend::Projection& projection,
                                                                 const clangbridge::TranslationUnit& unit) {
    std::vector<std::vector<std::string>> rows;
    for (const auto& projected : projection.contract_functions) {
        if (projected.function_index >= syntax.verified_functions.size())
            continue;
        const auto& declaration = syntax.verified_functions[projected.function_index];
        if (declaration.member || declaration.constructor || declaration.destructor || declaration.templated() ||
            !projected.dependent_result.name.empty() || !projected.dependent_parameters.empty() ||
            !projected.measure_names.empty())
            continue;
        const auto* post = declaration.postcondition();
        if (post == nullptr)
            continue;
        const auto offset = projection.declaration_offset(declaration.function_offset);
        const auto* function = offset ? unit.find_at_offset(*offset) : nullptr;
        if (function == nullptr || function->usr.empty() || !function->has_body)
            continue;
        const auto* post_probe = resolved_clause(projection, unit, projected.postcondition_name, post->location);
        if (post_probe == nullptr || post_probe->usr == function->usr)
            continue;
        std::vector<std::string> row{function->usr, post_probe->usr};
        // One probe per further `ensures` clause, in source order: the replay
        // splits the VIR's conjunction of them the same way (SPEC.md CONTRACT-024).
        std::size_t further = 0;
        bool stated = true;
        for (const frontend::Clause& clause : declaration.clauses) {
            if (clause.kind != frontend::ClauseKind::Ensures || &clause == post)
                continue;
            const auto* probe =
                further < projected.further_postcondition_names.size()
                    ? resolved_clause(projection, unit, projected.further_postcondition_names[further], clause.location)
                    : nullptr;
            ++further;
            if (probe == nullptr || probe->usr == function->usr || std::ranges::find(row, probe->usr) != row.end()) {
                stated = false;
                break;
            }
            row.push_back(probe->usr);
        }
        if (!stated || further != projected.further_postcondition_names.size())
            continue;
        const auto pre = declaration.preconditions();
        // This replay format names a single exit probe. An invariant also
        // contributes to the exit predicate and cannot be replayed as entry only.
        if (std::ranges::any_of(pre,
                                [](const auto* clause) { return clause->kind == frontend::ClauseKind::Invariant; }))
            continue;
        if (pre.size() != projected.precondition_names.size())
            continue;
        bool complete = true;
        for (std::size_t i = 0; i < pre.size(); ++i) {
            const auto* probe = resolved_clause(projection, unit, projected.precondition_names[i], pre[i]->location);
            if (probe == nullptr || std::ranges::find(row, probe->usr) != row.end()) {
                complete = false;
                break;
            }
            row.push_back(probe->usr);
        }
        if (complete)
            rows.push_back(std::move(row));
    }
    return rows;
}

// The specification function Clang resolved for a Law: the declaration its name
// denotes, and the one its proposition is read from.
inline const clangbridge::Function* resolved_proposition(const frontend::Projection& projection,
                                                         const clangbridge::TranslationUnit& unit,
                                                         const clangbridge::Function* named, std::string_view probe,
                                                         const source::SourceLocation& written) {
    if (!probe.empty())
        return resolved_clause(projection, unit, probe, written);
    return named != nullptr && named->has_body && named->returned_value ? named : nullptr;
}

// Each row is [Law name, USR of the function its name denotes, proposition
// probe USR, premise probe USRs...]. A Law with symbolic refinement indices has
// no row, and the strict checker refuses a Law without exactly one.
inline std::vector<std::vector<std::string>> law_probe_rows(const frontend::Syntax& syntax,
                                                            const frontend::Projection& projection,
                                                            const clangbridge::TranslationUnit& unit) {
    std::vector<std::vector<std::string>> rows;
    for (const auto& projected : projection.specification_functions) {
        if (projected.law_index >= syntax.laws.size() || !projected.dependent_parameters.empty())
            continue;
        const auto& declaration = syntax.laws[projected.law_index];
        const auto* named = unit.find_at_offset(projected.analysis_offset);
        const auto* proposition =
            resolved_proposition(projection, unit, named, projected.proposition_probe, declaration.keyword_location);
        if (named == nullptr || named->usr.empty() || proposition == nullptr)
            continue;
        std::vector<std::string> row{declaration.name, named->usr, proposition->usr};
        // One probe per `expects` clause, in source order (SPEC.md CONTRACT-024).
        std::size_t written = 0;
        bool stated = true;
        for (const frontend::Clause& clause : declaration.clauses) {
            if (clause.kind != frontend::ClauseKind::Expects)
                continue;
            if (written > projected.further_premise_names.size()) {
                stated = false;
                break;
            }
            const std::string& name =
                written == 0 ? projected.premise_name : projected.further_premise_names[written - 1];
            ++written;
            const auto* probe = resolved_clause(projection, unit, name, clause.location);
            if (probe == nullptr) {
                stated = false;
                break;
            }
            row.push_back(probe->usr);
        }
        const std::size_t expected = declaration.premise() == nullptr ? 0 : projected.further_premise_names.size() + 1;
        if (stated && written == expected)
            rows.push_back(std::move(row));
    }
    return rows;
}

// Each row is [proof name, proposition probe USR].
inline std::vector<std::vector<std::string>> proof_probe_rows(const frontend::Syntax& syntax,
                                                              const frontend::Projection& projection,
                                                              const clangbridge::TranslationUnit& unit) {
    std::vector<std::vector<std::string>> rows;
    for (const auto& projected : projection.proof_functions) {
        if (projected.proof_index >= syntax.proofs.size() || !projected.dependent_parameters.empty())
            continue;
        const auto& declaration = syntax.proofs[projected.proof_index];
        const auto* probe = resolved_clause(projection, unit, projected.name, declaration.keyword_location);
        if (probe != nullptr)
            rows.push_back({declaration.name, probe->usr});
    }
    return rows;
}

[[nodiscard]] inline std::expected<std::string, std::string> capture(
    std::string_view source_path, std::string_view target, const std::vector<std::string>& arguments,
    std::string_view source, std::string_view analysis, std::string_view runtime, const vir::Module& module,
    const obligations::Program& program, const std::vector<obligations::ObligationResult>& results,
    const std::vector<std::optional<kernel::ProofTerm>>& accepted, const obligations::TrustClosure& closure,
    const std::vector<artifact::Entry>& exports, const std::vector<AbiPair>& abi, const erasure::Report& erasure,
    std::string_view clang, const std::vector<std::string>& analysis_arguments, std::uint32_t language,
    std::uint32_t profile, const ErasurePlan& plan, const clangbridge::TranslationUnit& resolved,
    const frontend::Syntax& syntax, const frontend::Projection& projection) {
    // Wire v5 records ordinary kernel goals and declared memory rules. A
    // reduced goal alone loses its typed statement. A declaration alone
    // cannot identify the applications on which a claim depends.
    for (const auto& obligation : program.obligations) {
        if (!obligation.schema.empty() || obligation.local_schema || !obligation.schema_origin.empty())
            return std::unexpected("refinement capture cannot represent typed Law " + obligation.subject);
    }
    const auto uses_memory = [](const auto& row) {
        return !row.memory_uses.empty();
    };
    if (std::ranges::any_of(module.functions, uses_memory) || std::ranges::any_of(program.contracts, uses_memory) ||
        std::ranges::any_of(closure.claims, uses_memory) ||
        std::ranges::any_of(program.memory_assumptions, &obligations::TrustedMemoryAssumption::used) ||
        std::ranges::any_of(closure.memory_assumptions, &obligations::TrustedMemoryAssumption::used))
        return std::unexpected("refinement capture cannot represent trusted memory applications");
    std::ostringstream stream;
    stream.imbue(std::locale::classic());
    Writer writer(stream);
    writer.record("Compilation", kWireVersion, source_path, target, arguments, source, analysis, runtime, module,
                  program, results, accepted, closure, exports, abi, erasure, std::string_view{}, std::string_view{},
                  kernel::kKernelVersion, kernel::kFormalCoreVersion, clang, analysis_arguments, language, profile,
                  plan, resolved, contract_probe_rows(syntax, projection, resolved),
                  law_probe_rows(syntax, projection, resolved), proof_probe_rows(syntax, projection, resolved));
    stream << '\n';
    if (!stream)
        return std::unexpected("refinement capture exceeded its representation limits");
    return std::move(stream).str();
}

} // namespace cppl::driver::detail::refinement_snapshot
